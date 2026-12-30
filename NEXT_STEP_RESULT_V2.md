# Erdős #1033 · Seven parts below the cutoff

The seven-part ratio is strictly below `C/10^42`. The exact difference is `(CN − 10^42 T)/(10^42 N)`. Its maximum triangle degree sum divided by its order lies in

```text
[1.463877226961325713927557956053212400040641326645711606424713950004144491, 1.463877226961325713927557956053212400040641326645711606424713950004144492]
```

**With all seven parts and widths positive, this template cannot beat the five-part infimum.** The old interval still had room below the cutoff. At the same order a refined five-part witness saves a further 60,960 in maximum triangle sum. There is also an exact transformation from every positive instance of this seven-part template to a five-part graph with the same order, the same number of edges and no larger maximum.

[Standalone Lean proof](Erdos1033NextV2.lean) · [Previous result](NEXT_STEP_RESULT.md)

## Exact certificate

The theorem names below are in the namespace `Erdos1033NextV2`.

For a simple graph on `n` vertices, the objective is the largest value of `(deg i + deg j + deg k)/n` over triangles, subject to `4|E| > n²`. Put `C = 1463877226961325713927557956053212400040642`. The requested cutoff is exactly `C/10^42`.

```text
N = 1000000000000000000000000000000000000000000000000000000000000000004
T = 1463877226961325713927557956053212400040641326645711606424713950010
F = 1396845253631090271707540512274858315754856561511337255819952255560
E = 250000000000000000000000000000000000000000000000000000000000007049279646993403384306419105024993400210329183751732160006987897204360

4E − N²      = 28189118587973613537225676420099973600841316735006928640027951588817424
CN − 10^42 T = 673354288393575286049995855508907845302855710231824212849600162568
```

Both differences are positive. The check uses the full integers. No decision depends on a rounded decimal.

* `sharp_multiples` gives a graph on `Fin (N*t)` for every positive integer `t`. Its excess `4|E| − (Nt)²` is the displayed excess times `t²`. Every triangle sum is at most `T*t`. Two faces of a four-clique attain `T*t` and `F*t`, with `F < T`.
* `below_cutoff` gives a graph on `Fin n` with exactly `⌊n²/4⌋ + 1` edges, at least one triangle and `10^42 S < Cn` for **every** triangle sum `S`, whenever `n ≥ N·(11·10^61)`. The proof pads with isolated vertices, trims excess edges and applies Mantel's theorem. The bound on `n` is sufficient. The four-clique assertion concerns the untrimmed construction.

## Why seven parts work

At scale one the consecutive parts are `L,R,U,V,A,B,Z`. The first four form the middle `M`. Sizes are `4h,5h,6h,3h,ka,kb,z`. All seven parts are independent. Join `A` completely to `M` and `Z`, and `B` completely to `Z`. For the five remaining pairs below, vertices of global indices `i,j` meet when `(i+j) mod period < width`. There are no other edges.

| Pair | Period | Width |
| --- | ---: | ---: |
| AB | k | p |
| LR | h | 18q |
| LU | h | 5q |
| RU | h | 8q |
| UV | h | 20q |

```text
k = 1000000000000000000000000000000000
p = 435120572190101348140711114673179
a = 427278434635551752776307481893318
b = 70943471327836171985770701584754
h = 14149303770873254565978162581072942364392400830613962707948837827
q = 319472082567875037162827962763623099319046004198159043944311821
z = 247090626160893493050314890062615037440936785048948671256920919118
m = 1
```

The four unequal blocks have a common internal degree `120q`. In units of `q`, the four row counts are `5·18 + 6·5`, `4·18 + 6·8`, `4·5 + 5·8 + 3·20` and `6·20`. Thus

```text
D_A = 18h + pb + z       D_B = pa + z
D_M = ka + 120q          D_Z = ka + kb
N   = 18h + ka + kb + z
E   = ka(18h + z) + kb·z + p·a·kb + 9h·120q
```

The possible triangles are `ABZ`, four types with `A` and a middle edge, and `LRU`. Their sums are `D_A + D_B + D_Z = D_A + 2D_M = T` and `3D_M = F`. The first vertices of `L,R,U` have indices divisible by `h`, so their three edges coexist. Together with the first vertex of `A` they form a four-clique. The old five-part support has no four-clique.

### Locating the witness

The previous proof leaves a quartic in the normalized cross density ρ and a degree-sum target 1+γ. I solved the equations `D = ∂D/∂ρ = 0` at high precision to locate the relevant minimum, with

```text
D(ρ,γ) = −4(2−ρ)²γ² + (16−24ρ−16ρ²)γ − 4 + 8ρ + 7ρ² + 2ρ³ − ρ⁴.
```

The search placed ρ near 0.43512057219010134814. I rounded ρ and the two normalized masses of A and B on a grid of step `10⁻³³`. The integer constraint `z = ka − (k−p)b + 240q − p(a+b)` then equalizes the two larger sums. Choosing `h` by rounding the remaining mass to a multiple of 18 gives `N = 10^66 + 4`. The numerical stationary point only guides the search. The proofs of the upper and lower endpoints do not assume it is optimal.

## What the comparison proves

**An exact reduction.** In `Seven.Params.no_gain`, replace the middle by two independent blocks of size `9hm` each. Use period `9h` and width `120q` between them. This is feasible because `20q ≤ h`. Here `m` is the general middle multiplicity, equal to one in `best`. All middle degrees stay fixed. Every triangle sum of the resulting five-part graph occurs in the original seven-part graph. The theorem requires positive A, B and Z sizes, positive middle multiplicity and positive widths.

**A strictly better five-part comparison.** From the scale-one replacement, increase each middle half by 30,480, reduce its cross width by 30,480 and reduce `Z` by 60,960. The order stays fixed and both triangle sums drop by 60,960. For this graph

```text
4E₅ − N² = 38518854491275533765868535130751435518193811411585716372706767843664
(T − 60960)/N ∈ [1.463877226961325713927557956053212400040641326645711606424713889044, 1.463877226961325713927557956053212400040641326645711606424713889045]
```

**A 60-place interval.** Let `μ₅` denote the infimum over the unpadded five-part patterns above the edge threshold. Theorems `Five.family_floor`, `Five.comparison` and `arithmetic` give

```text
1.463877226961325713927557956053212400040641326645711606424713
    ≤ μ₅ ≤ (T − 60960)/N < T/N <
1.463877226961325713927557956053212400040641326645711606424714
    < 1.463877226961325713927557956053212400040642
```

The two 60-place endpoints differ by `10⁻⁶⁰`. For each qualifying pattern, even with empty parts, an actual triangle strictly exceeds the lower endpoint. An infimum need only satisfy the weak inequality. The lower proof uses a new rational certificate for the quartic in `determinant_nonneg` and the small-density argument from the preceding proof.

## How far the lower bound extends

Write `1+c` for the 60-place lower endpoint. The following results use exact rational weights of total mass one. Both apply to finite graphs satisfying their structural hypotheses by assigning each vertex its own type of mass `1/n` and using zero-one adjacency entries.

**Arbitrary middle edges and unequal blocks.** Keep the complete joins A–M, A–Z and B–Z. Allow any number of weighted types in A, B and M, an arbitrary A–B density matrix and an arbitrary symmetric matrix inside M. The other pairs remain empty. With positive weights for every type, positive masses for A, B, M, Z, entries in [0,1] for A–B and nonnegative symmetric entries inside M, `Averaging.rich_floor` forces a sum above `1+c` on ABZ or AMM if the normalized edge count exceeds 1/4. It does not require M to be triangle-free. It does not need the cap on triangles wholly in M.

The key calculation is `Averaging.averaged`. For a weighted bipartite array with side masses `a,b`, edge mass `W > 0` and row and column degrees `Rᵢ,Cⱼ`, an upper bound `Rᵢ + Cⱼ ≤ K` on every positive entry gives

```text
W(a+b) ≤ Kab.
```

Multiply the local bounds by edge weight and sum. The left side before simplification is the sum of two weighted second moments. Each is bounded below by its squared first moment divided by side mass. Applying this calculation to A–B and again to M–M gives the two scalar caps of the five-part proof. If the mean internal degree of M is at most half its mass, those averages can be realized by two equal halves with the same total edge mass. This covers arbitrary triangle-free middles by Mantel's bound. For rational masses and densities, taking a common scale with full window periods realizes the averages exactly.

**Extra edges outside a uniform independent class.** A different argument allows arbitrary edges outside A when the normalized edge count exceeds 1/4. Suppose A is independent of mass `a`, all its vertices have normalized degree `s ≥ 1/2`, and each outside edge has a common neighbor in A. Then the same lower endpoint holds. The formal statement `outside_edge` finds an outside edge whose endpoint sum exceeds `1+c−s`. The common neighbor supplies the third vertex. Without the common-neighbor condition the edge conclusion alone does not give a triangle.

For outside type `i`, let `xᵢ` be its missing mass into A, `tᵢ` its outside degree and `wᵢ` its weight. Set `r = (1+c−s)/2−a` and `uᵢ = tᵢ−xᵢ−r`. A cap would give `uᵢ+uⱼ ≤ 0` along each outside edge. The total missing mass is `X = a(1−a−s)`. For positive `r` and positive maximum `U` of the offsets, `Charge.Kernel.charge` proves

```text
Σ wᵢ uᵢ ≤ X U/(r+U) − 2U².
```

The proof clips `(r+U)uᵢ` to the interval `[−rU,rU]`, sums over edges and uses the neighbors of a maximizing vertex for the negative correction. The nonpositive cases are handled separately. Substituting `b = r+U` and `p = 1−(1−a−s)/b` reduces the remaining inequality to the certified quadratic gap when `p ≥ 0`. For negative `p`, a separate product-of-nonnegative-terms bound suffices.

## Historical numerical search and limitations

The earlier exploratory search varied masses and pair densities with a floating-point target of `1.4638772269613257`. Its log-barrier Newton sweep used a mass floor of `10⁻⁴` and seed 734. A separate local replay reproduced the saved output. The search script is outside this repository and is not a proof or a CI dependency.

- At orders six and seven, the search generated 112 and 853 connected unlabeled supports. It ran four starts on each of the 93 and 794 supports containing a triangle. The logged best normalized edge counts were `0.24999999999999237` and `0.24999999999999106`. These are floating-point observations with no certified error bound.
- With one or more regular triangle-free internal blocks, the counts were 8, 44, 333 and 3,771 at orders three through six, totaling 4,156. The search used three starts through order five and one at order six. Each internal block had density at most 1/2 and added the constraint `2Dᵢ+Dⱼ ≤ cap` for each external neighbor.
- These counts cover support types only. Individual local searches could stop early based on score or numerical convergence. They do not decide the strict comparison, exclude other optima or certify the full parameter spaces. The exact witnesses and lower bounds above are independent of this search. The unrestricted optimum remains open here.

## Verification

The standalone file uses zero imports and no custom axiom declarations. Lean 4.37.1 on arm64 macOS, commit `6be762c4573d467cf3159beda61a8e74cc269a36`, returned **exit 0** without warnings. There are no occurrences of `sorry`, `admit` or `native_decide` in the Lean source. Each explicit theorem, including private lemmas, has a corresponding `#print axioms` command.

```sh
lean --version
lean -j4 -DautoImplicit=false -DwarningAsError=true Erdos1033NextV2.lean
shasum -a 256 Erdos1033NextV2.lean
```

Source SHA-256 is `edc1ec69fe10ce8d3d33980c09851c5295e498d8cd57841e97f984069885debb`.

| Kernel dependencies | Explicit theorems |
| --- | ---: |
| None | 2 |
| `Quot.sound` | 1 |
| `propext` | 2 |
| `propext, Classical.choice` | 1 |
| `propext, Classical.choice, Quot.sound` | 104 |
| **Total** | **110** |

The command `python3 -I -B ci/verify.py` checks this transcript and the full compiled theorem inventory. Its independent integer replay uses the seven block sizes and edge windows to check row degrees, unordered edge count, six triangle patterns, both cutoff comparisons and the five-part surplus.

<details>
<summary>Complete audit from the successful Lean run</summary>

```text
'Erdos1033NextV2.total_empty' does not depend on any axioms
'Erdos1033NextV2.total_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033NextV2.total_const' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033NextV2.total_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033NextV2.total_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033NextV2.Graph.handshake' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033NextV2.block_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033NextV2.block_congr' depends on axioms: [Quot.sound]
'Erdos1033NextV2.block_const' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033NextV2.window_period' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033NextV2.window_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033NextV2.Seven.Params.blocks' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033NextV2.Seven.Params.degree' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033NextV2.Seven.Params.edge_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033NextV2.Seven.Params.triangle_types' depends on axioms: [propext, Classical.choice]
'Erdos1033NextV2.Seven.Params.triangle' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033NextV2.Seven.Params.clique' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033NextV2.Seven.Params.scale_order' depends on axioms: [propext]
'Erdos1033NextV2.Seven.Params.scale_degree' depends on axioms: [propext]
'Erdos1033NextV2.Seven.Params.scale_volume' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033NextV2.realization' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Erdos1033NextV2.0.Erdos1033NextV2.quota' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Erdos1033NextV2.0.Erdos1033NextV2.total_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033NextV2.trim' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Erdos1033NextV2.0.Erdos1033NextV2.max_on_fin' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Erdos1033NextV2.0.Erdos1033NextV2.total_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Erdos1033NextV2.0.Erdos1033NextV2.mantel_quad' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033NextV2.has_triangle' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033NextV2.arithmetic' does not depend on any axioms
'Erdos1033NextV2.padded' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033NextV2.sharp_multiples' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033NextV2.padding_margin' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033NextV2.all_large' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033NextV2.exactly_one_over' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033NextV2.below_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Erdos1033NextV2.0.Erdos1033NextV2.square_nn' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033NextV2.determinant_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Erdos1033NextV2.0.Erdos1033NextV2.small_cancel' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Erdos1033NextV2.0.Erdos1033NextV2.small_square' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Erdos1033NextV2.0.Erdos1033NextV2.small_c_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Erdos1033NextV2.0.Erdos1033NextV2.small_H_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Erdos1033NextV2.0.Erdos1033NextV2.small_U_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Erdos1033NextV2.0.Erdos1033NextV2.small_interval' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Erdos1033NextV2.0.Erdos1033NextV2.small_interp' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Erdos1033NextV2.0.Erdos1033NextV2.small_side' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033NextV2.small_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033NextV2.large_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Erdos1033NextV2.0.Erdos1033NextV2.quad_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033NextV2.boundary_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Erdos1033NextV2.0.Erdos1033NextV2.cap_empty_z' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033NextV2.gap_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033NextV2.family_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Erdos1033NextV2.0.Erdos1033NextV2.no_abz' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Erdos1033NextV2.0.Erdos1033NextV2.no_alr' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Erdos1033NextV2.0.Erdos1033NextV2.realized_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033NextV2.Charge.sum_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033NextV2.Charge.sum_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033NextV2.Charge.sum_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033NextV2.Charge.sum_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033NextV2.Charge.sum_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033NextV2.Charge.sum_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033NextV2.Charge.sum_mul_right' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033NextV2.Charge.sum_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033NextV2.Charge.Kernel.t_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033NextV2.Charge.Kernel.dissipate' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033NextV2.Charge.Kernel.nonpos' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033NextV2.Charge.Kernel.clip_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033NextV2.Charge.Kernel.point' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033NextV2.Charge.Kernel.deficit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033NextV2.Charge.Kernel.charge' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033NextV2.Charge.Kernel.max_or_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033NextV2.Charge.Kernel.decompose' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033NextV2.Charge.Kernel.reduce' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Erdos1033NextV2.0.Erdos1033NextV2.charged_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033NextV2.outside_edge' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033NextV2.Averaging.sum_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033NextV2.Averaging.sum_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033NextV2.Averaging.mul_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033NextV2.Averaging.sum_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033NextV2.Averaging.sum_product' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Erdos1033NextV2.0.Erdos1033NextV2.Averaging.product_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Erdos1033NextV2.Averaging.weighted_square' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033NextV2.Averaging.mass_col' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033NextV2.Averaging.mass_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033NextV2.Averaging.mass_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033NextV2.Averaging.weighted_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033NextV2.Averaging.averaged' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033NextV2.Averaging.row_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033NextV2.Averaging.reduction' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033NextV2.Averaging.rich_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033NextV2.Five.Pattern.blocks' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033NextV2.Five.Pattern.degree' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033NextV2.Five.Pattern.edge_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033NextV2.Five.Pattern.triangle_types' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033NextV2.Five.Pattern.triangle' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033NextV2.Five.Pattern.attain_abz' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033NextV2.Five.Pattern.attain_alr' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Erdos1033NextV2.0.Erdos1033NextV2.Five.mul_difference' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Erdos1033NextV2.0.Erdos1033NextV2.Five.trans_lt_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Erdos1033NextV2.0.Erdos1033NextV2.Five.unscale' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Erdos1033NextV2.0.Erdos1033NextV2.Five.clear_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Erdos1033NextV2.0.Erdos1033NextV2.Five.positive_x' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Erdos1033NextV2.0.Erdos1033NextV2.Five.integer_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Erdos1033NextV2.Five.pattern_attained' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033NextV2.Five.pattern_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033NextV2.Five.family_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033NextV2.Five.comparison' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033NextV2.Seven.Params.collapse_counts' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033NextV2.Seven.Params.attain_abz' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033NextV2.Seven.Params.no_gain' depends on axioms: [propext, Classical.choice, Quot.sound]
```

</details>
