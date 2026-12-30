> Support independent formalization work (one-time or monthly): https://github.com/sponsors/staccDOTsol

# erdos-1033-sharp-lean

For every integer `t ≥ 1`, the blow-up of the 28-vertex graph below has **9358t vertices**, **21893045t² edges** and maximum triangle degree sum **13699t**. Thus `4|E| − n² = 16t² > 0`. [Erdos1033Sharp.blowup_spec](Erdos1033Sharp.lean) proves the counts, strict inequality, upper bound for every triangle and existence of an attaining triangle.

Two further standalone Lean files give smaller ratios for Erdős problem #1033.

- [Five parts](NEXT_STEP_RESULT.md) · `Erdos1033Next.sharp_multiples` gives a constant triangle sum at every positive scale. `exactly_one_over` gives exactly `⌊n²/4⌋ + 1` edges for every `n ≥ N·(7·10^42)`, with that file’s `N`.
- [Seven parts and a sharper five-part comparison](NEXT_STEP_RESULT_V2.md) · `Erdos1033NextV2.sharp_multiples` attains two distinct triangle sums in a four-clique. `below_cutoff` gives a strict ratio below `1463877226961325713927557956053212400040642 / 10^42` after trimming for `n ≥ (10^66 + 4)·(11·10^61)`. `Five.comparison` saves another 60,960 in maximum sum at scale one. The 60-place infimum interval concerns the unpadded five-part family. The unrestricted optimum remains open here.

## The 28-vertex construction

Each vertex `i` has `t·w(i)` independent copies. Copies of two vertices are adjacent exactly when the base vertices are adjacent. In the table, `D` is the sum of neighbor weights, so every copy has degree `t·D`.

| Group | Indices | Weight | D | Neighbors |
| --- | --- | ---: | ---: | --- |
| A | 0–6 | 571 | 4981 | Three in B, all of M and z |
| B | 7–13 | 95 | 4056 | Three in A and z |
| M | 14–26 | 181 | 4359 | All of A and the two cycle neighbors in M |
| z | 27 | 2343 | 4662 | All of A and B |

For `i ∈ A` and `j ∈ B`, adjacency means `(j − i) mod 7 < 3`. Within M the absolute index difference must be 1 or 12. No other edges occur. The weights sum to 9358 and the weighted degree sum is 43786090. Lean counts edges once in increasing base-index order, proves the handshaking identity and derives the scaled counts from the actual adjacency relation.

For `tri_le`, a triangle wholly in M contradicts the cycle lemma. Otherwise the three adjacency rules and exclusion of the all-M case imply the bound by a Boolean check over all 64 ordered group triples. This is an implication on group labels. The independent Python replay tests every unordered pair and triple of distinct base vertices. It finds 21 ABz and 91 AMM triangles, each summing to 13699 at scale one.

## Comparing the Sharp ratio

The gap is the threshold minus the ratio. The gap multiplier divides the Sharp gap by the prior gap. The replay brackets `√12` by adjacent multiples of `10⁻³⁰` using integer squares, then uses exact fractions and rounds lower endpoints down and upper endpoints up to 12 places.

| Quantity | Exact expression | Outward enclosure |
| --- | --- | --- |
| Threshold | `2(√3 − 1)` | `[1.464101615137, 1.464101615138]` |
| Sharp ratio | `13699 / 9358` | `[1.463881171190, 1.463881171191]` |
| Prior ratio | `1827 / 1248` | `[1.463942307692, 1.463942307693]` |
| Sharp gap | Threshold − Sharp ratio | `[0.000220443947, 0.000220443948]` |
| Prior gap | Threshold − prior ratio | `[0.000159307445, 0.000159307446]` |
| Gap multiplier | Sharp gap / prior gap | `[1.383764247244, 1.383764247245]` |

The comparison uses the ratio from the 17-vertex [Zenodo Z25701942 construction](https://zenodo.org/api/records/25701943/files/Disproof.lean/content) by ShaoweiWangGZHU / Boundless Research Team. The local gate does not download or build that project.

## Verification

Run at the repository root with Python 3, Lean 4.37.1 and either `sha256sum` or `shasum` on PATH.

```sh
python3 -I -B ci/verify.py
```

The gate checks the complete manifest before and after execution, runs [the replay](ci/replay.py) in isolated Python and checks both streams, the output digest and counts. For the five- and seven-part witnesses it verifies positive widths and whole periods before counting residues, then checks every distinct part triple. One global index per part realizes all supported pairs simultaneously. There is no approximate acceptance filter or fallback. The replay covers explicit scale-one witnesses only. Lean proves the quantified results.

The three proof files have no explicit imports. [The statement checks](ci/Statements.lean) import all three from a fresh build. All compile with `-DautoImplicit=false -DwarningAsError=true`. The gate inspects every compiled theorem, including private and generated declarations, against [the contract](ci/contract.json). Its allowed axioms are `propext`, `Classical.choice` and `Quot.sound`, with an exact set per theorem.

| File | Explicit theorems | Compiled theorem records |
| --- | ---: | ---: |
| [Erdos1033Sharp.lean](Erdos1033Sharp.lean) | 28 | 65 |
| [Erdos1033Next.lean](Erdos1033Next.lean) | 70 | 376 |
| [Erdos1033NextV2.lean](Erdos1033NextV2.lean) | 110 | 743 |
| [ci/Statements.lean](ci/Statements.lean) | 19 | 19 |

Review changes to the source pins, signatures, theorem inventory and output contract independently before updating `SHA256SUMS.txt`. The gate never regenerates its own expectations.

Author of the original Sharp construction · `@staccoverflow` · MIT
