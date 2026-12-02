# Provenance of external results

| Result (paper reference) | Used in | Source |
| --- | --- | --- |
| Machine model design | `Model/Machine.lean` | WordRAM `Model.lean`, github.com/mahdi-jfri/WordRam @ `dad802a`, Apache 2.0 |
| Fair-bit cylinder measure | `Probability/Coins.lean` | WordRAM `Coins.lean` @ `dad802a` |
| Poisson superposition | Lemma 4.3 | Mathlib `ProbabilityTheory.poissonMeasure_conv_poissonMeasure` |
| Exponential power series | Lemmas 4.3, 8.2 | Mathlib `NormedSpace.expSeries_div_hasSum_exp` |
| `e > 2.7182818283` | numerics | Mathlib `Real.exp_one_gt_d9` |
| Taylor bound for `log(1-x)` | Lemma 9.3 | Mathlib `Real.abs_log_sub_add_sum_range_le` |
| Chernoff lower tail [10,9] | §6.2–6.3 | proved here from the binomial theorem |
| DFS, bucket sort, selection | §4 | standard |
| Static LCA [8] Harel–Tarjan | §5.1, Lemma 5.7 | SIAM J. Comput. 13(2), 1984 |
| Offline path extrema [3,2] | Lemma 7.2 | Dixon–Rauch–Tarjan 1992; Buchsbaum et al. 2008 |
| Expected-linear MST [11] | §4, Lemma 8.4 | Karger–Klein–Tarjan, JACM 42(2), 1995 |
| 2-edge-cut cactus [13] | §5.2 | Mehlhorn–Neumann–Schmidt, Algorithmica 77(2), 2017, Lemmas 11, 15 |
| Sparse certificates [14] | §6.1 | Nagamochi–Ibaraki, Algorithmica 7, 1992 |
| Weighted cut counting [10] | §6.2 | Karger, JACM 47(1), 2000 |
| Matula 3-approximation [9] | §6.2 | Karger's thesis §3.5 |

* [10] Karger's weighted cut-counting theorem: verified in `Graph/CutCounting.lean` (`cut_counting`), by a deterministic averaging version of the contraction argument.
