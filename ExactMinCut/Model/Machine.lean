import Mathlib

/-!
# The computational model (trusted core)

Paper reference: Section 4, paragraph "Computational model".

This file is the *only* part of the computational development that a reader must trust in order
to understand what a running-time statement means. Its design is adapted from
`WordRAM/Model.lean` of <https://github.com/mahdi-jfri/WordRam> (Apache 2.0, revision
`dad802a07add6ec78cf79f1a4991f567af99d5ab`), with the following changes required by Section 4 of
the paper (see `DESIGN.md`, §"Computational model"):

* **Opaque real registers.** Besides word registers and word memory, a running procedure has real
  registers and the machine has a real memory `ℕ → ℝ`. The *only* operations on reals are: the
  constant `0`, copying (register/memory transfer), addition, subtraction, and comparison
  (`rlt`, `rle`, producing a word `0`/`1`). There is no real multiplication, division, logarithm,
  exponential, floor, or conversion from a real to a word. Hence a program cannot inspect the
  representation of a capacity. Integer scaling must be written with additions/doublings and is
  charged accordingly.
* **Individually charged fair bits.** `flip r` puts *one* fresh fair bit into word register `r`
  at unit cost (WordRAM's `rand` draws a whole word at unit cost; the paper charges every bit).
* **Word length.** A run has word size `w`; every word value must be `< 2 ^ w`, otherwise the
  run stops with no answer. Statements fix `w = c * (log₂ (n + m + 2) + 1)` for the *original*
  input sizes.
* **Space.** `State.touched` records an upper bound on the highest word or real memory address
  written, so `space` statements are about the actual machine.

Unit cost: every statement costs `1` plus the sizes of the expressions it evaluates, plus the
cost of the statements it runs.
-/

namespace ExactMinCut.Model

noncomputable section

/-- Binary operations on words (the ordinary word operations of the word RAM). Comparisons give
`1` for true and `0` for false; subtraction truncates at `0`; division/remainder by `0` give `0`. -/
inductive BinOp
  | add | sub | mul | div | mod | lt | eq | and | or | xor | shiftLeft | shiftRight
  deriving DecidableEq, Repr

/-- The value of a word operation, before the check that it fits in a word. -/
def BinOp.eval : BinOp → ℕ → ℕ → ℕ
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .div, a, b => a / b
  | .mod, a, b => a % b
  | .lt, a, b => if a < b then 1 else 0
  | .eq, a, b => if a = b then 1 else 0
  | .and, a, b => a &&& b
  | .or, a, b => a ||| b
  | .xor, a, b => a ^^^ b
  | .shiftLeft, a, b => a <<< b
  | .shiftRight, a, b => a >>> b

mutual
/-- Word expressions. `rlt a b` and `rle a b` compare two *real* expressions and give a word. -/
inductive Expr
  | const (k : ℕ)
  | reg (r : ℕ)
  | load (addr : Expr)
  | bin (op : BinOp) (a b : Expr)
  | rlt (a b : RExpr)
  | rle (a b : RExpr)

/-- Real (opaque-register) expressions: zero, registers, memory loads, addition, subtraction.
Nothing else exists, so no program can multiply, divide, or inspect a real. -/
inductive RExpr
  | zero
  | reg (r : ℕ)
  | load (addr : Expr)
  | add (a b : RExpr)
  | sub (a b : RExpr)
end

mutual
/-- The number of operations in a word expression. Evaluating it costs this much. -/
def Expr.size : Expr → ℕ
  | .const _ => 1
  | .reg _ => 1
  | .load a => a.size + 1
  | .bin _ a b => a.size + b.size + 1
  | .rlt a b => a.size + b.size + 1
  | .rle a b => a.size + b.size + 1

/-- The number of operations in a real expression. -/
def RExpr.size : RExpr → ℕ
  | .zero => 1
  | .reg _ => 1
  | .load a => a.size + 1
  | .add a b => a.size + b.size + 1
  | .sub a b => a.size + b.size + 1
end

/-- Machine state: word memory, real memory, the word and real registers of the running
procedure, the position of the next random bit, and the space high-water mark (one more than the
largest memory address written so far, for either memory). -/
structure State where
  mem : ℕ → ℕ
  rmem : ℕ → ℝ
  regs : ℕ → ℕ
  rregs : ℕ → ℝ
  pos : ℕ
  touched : ℕ

mutual
/-- Value of a word expression at word size `w`, or `none` if a constant or a result does not fit
in a word. -/
def Expr.eval (w : ℕ) (st : State) : Expr → Option ℕ
  | .const k => if k < 2 ^ w then some k else none
  | .reg r => some (st.regs r)
  | .load a => (a.eval w st).map st.mem
  | .bin op a b =>
    match a.eval w st, b.eval w st with
    | some x, some y => if op.eval x y < 2 ^ w then some (op.eval x y) else none
    | _, _ => none
  | .rlt a b =>
    match a.eval w st, b.eval w st with
    | some x, some y => if 0 < w then some (if x < y then 1 else 0) else none
    | _, _ => none
  | .rle a b =>
    match a.eval w st, b.eval w st with
    | some x, some y => if 0 < w then some (if x ≤ y then 1 else 0) else none
    | _, _ => none

/-- Value of a real expression. Only addresses are words; the real values are never converted. -/
def RExpr.eval (w : ℕ) (st : State) : RExpr → Option ℝ
  | .zero => some 0
  | .reg r => some (st.rregs r)
  | .load a => (a.eval w st).map st.rmem
  | .add a b =>
    match a.eval w st, b.eval w st with
    | some x, some y => some (x + y)
    | _, _ => none
  | .sub a b =>
    match a.eval w st, b.eval w st with
    | some x, some y => some (x - y)
    | _, _ => none
end

/-- Values of a list of word expressions. -/
def evalArgs (w : ℕ) (st : State) : List Expr → Option (List ℕ)
  | [] => some []
  | e :: es =>
    match e.eval w st, evalArgs w st es with
    | some v, some vs => some (v :: vs)
    | _, _ => none

/-- Total size of a list of expressions. -/
def argsSize : List Expr → ℕ
  | [] => 0
  | e :: es => e.size + argsSize es

/-- Statements.
* `assign r e` / `rassign r e`: put the value of `e` in word / real register `r`.
* `store a e` / `rstore a e`: write a word / real to word / real memory at address `a`.
* `flip r`: put the next fair random bit (`0` or `1`) in word register `r`, at unit cost
  (requires `w ≥ 1`, so that the bit is a word).
* `seq`, `cond`, `loop`: control flow. `call r f args`: call procedure `f` with word arguments in
  registers `0, 1, …` (real registers start at `0`); its returned word goes to register `r`.
  Real data is passed through real memory.
* `ret e`: return the word value of `e`. -/
inductive Stmt
  | nop
  | assign (r : ℕ) (e : Expr)
  | rassign (r : ℕ) (e : RExpr)
  | store (addr val : Expr)
  | rstore (addr : Expr) (val : RExpr)
  | flip (r : ℕ)
  | seq (s t : Stmt)
  | cond (e : Expr) (s t : Stmt)
  | loop (e : Expr) (body : Stmt)
  | call (r : ℕ) (f : ℕ) (args : List Expr)
  | ret (e : Expr)

/-- A program is the list of its procedure bodies; procedure `0` is the entry point. -/
structure Program where
  procs : List Stmt

/-- How a statement ended. -/
inductive Outcome
  | normal
  | returned (v : ℕ)
  deriving DecidableEq

/-- Bump the space high-water mark after a write at address `a`. -/
def State.touch (st : State) (a : ℕ) : ℕ := max st.touched (a + 1)

/-- Big-step execution with fuel (fuel bounds only evaluation depth, not cost). Returns the outcome,
final state and cost, or `none` on word overflow, a missing procedure, or exhausted fuel. -/
def exec (w : ℕ) (p : Program) (ω : ℕ → Bool) : ℕ → Stmt → State → Option (Outcome × State × ℕ)
  | 0, _, _ => none
  | fuel + 1, s, st =>
    match s with
    | .nop => some (.normal, st, 1)
    | .assign r e =>
      match e.eval w st with
      | none => none
      | some v => some (.normal, { st with regs := Function.update st.regs r v }, e.size + 1)
    | .rassign r e =>
      match e.eval w st with
      | none => none
      | some v => some (.normal, { st with rregs := Function.update st.rregs r v }, e.size + 1)
    | .store a e =>
      match a.eval w st, e.eval w st with
      | some x, some v =>
        some (.normal, { st with mem := Function.update st.mem x v, touched := st.touch x },
          a.size + e.size + 1)
      | _, _ => none
    | .rstore a e =>
      match a.eval w st, e.eval w st with
      | some x, some v =>
        some (.normal, { st with rmem := Function.update st.rmem x v, touched := st.touch x },
          a.size + e.size + 1)
      | _, _ => none
    | .flip r =>
      if 0 < w then
        some (.normal,
          { st with regs := Function.update st.regs r (if ω st.pos then 1 else 0),
                    pos := st.pos + 1 }, 1)
      else none
    | .seq s t =>
      match exec w p ω fuel s st with
      | none => none
      | some (.returned v, st', c) => some (.returned v, st', c + 1)
      | some (.normal, st', c) =>
        match exec w p ω fuel t st' with
        | none => none
        | some (o, st'', c') => some (o, st'', c + c' + 1)
    | .cond e s t =>
      match e.eval w st with
      | none => none
      | some v =>
        match exec w p ω fuel (if v = 0 then t else s) st with
        | none => none
        | some (o, st', c) => some (o, st', e.size + c + 1)
    | .loop e body =>
      match e.eval w st with
      | none => none
      | some v =>
        if v = 0 then some (.normal, st, e.size + 1) else
        match exec w p ω fuel body st with
        | none => none
        | some (.returned u, st', c) => some (.returned u, st', e.size + c + 1)
        | some (.normal, st', c) =>
          match exec w p ω fuel (.loop e body) st' with
          | none => none
          | some (o, st'', c') => some (o, st'', e.size + c + c' + 1)
    | .call r f args =>
      match evalArgs w st args, p.procs[f]? with
      | some vs, some body =>
        match exec w p ω fuel body
            { st with regs := fun i => vs.getD i 0, rregs := fun _ => 0 } with
        | none => none
        | some (o, st', c) =>
          let u := match o with
            | .returned u => u
            | .normal => 0
          some (.normal,
            { st' with regs := Function.update st.regs r u, rregs := st.rregs },
            argsSize args + c + 1)
      | _, _ => none
    | .ret e =>
      match e.eval w st with
      | none => none
      | some v => some (.returned v, st, e.size + 1)

/-- Machine inputs: a list of words and a list of opaque reals (e.g. edge capacities). -/
structure Input where
  words : List ℕ
  reals : List ℝ

/-- Initial state: words at word addresses `0, …`, reals at real addresses `0, …`. The initial
space mark is the input length. -/
noncomputable def Input.init (I : Input) : State where
  mem a := I.words.getD a 0
  rmem a := I.reals.getD a 0
  regs _ := 0
  rregs _ := 0
  pos := 0
  touched := max I.words.length I.reals.length

/-- Machine output: if procedure 0 returns `ℓ`, the word output is memory `0, …, ℓ-1` and the
real output is real memory cell `0`. Also reports the cost (time) and the space mark. -/
structure Output where
  words : List ℕ
  real : ℝ
  cost : ℕ
  space : ℕ

/-- Run `p` at word size `w` on random bits `ω`. -/
noncomputable def run (w : ℕ) (p : Program) (ω : ℕ → Bool) (I : Input) (fuel : ℕ) :
    Option Output :=
  match exec w p ω fuel (.call 0 0 [.const I.words.length]) I.init with
  | none => none
  | some (_, st, c) =>
    some ⟨(List.range (st.regs 0)).map st.mem, st.rmem 0, c, st.touched⟩

/-- `RunsTo w p I ω out`: the program halts on `I` with random bits `ω`, giving `out`. -/
def RunsTo (w : ℕ) (p : Program) (I : Input) (ω : ℕ → Bool) (out : Output) : Prop :=
  ∃ fuel, run w p ω I fuel = some out

/-- The distribution of the random bits: independent fair bits. -/
noncomputable def coins : MeasureTheory.Measure (ℕ → Bool) :=
  MeasureTheory.Measure.infinitePi fun _ => (PMF.uniformOfFintype Bool).toMeasure

/-- Word size used for an input of `n` vertices and `m` edges: `c * (⌊log₂ (n + m + 2)⌋ + 1)`. -/
def wordSize (c n m : ℕ) : ℕ := c * (Nat.log 2 (n + m + 2) + 1)

end

end ExactMinCut.Model
