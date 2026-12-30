# Erdős #1033 · verified next step

The five-part triangle degree-sum ratio `T/N` lies in `[1.46387722696132571392755795605321240004064236, 1.46387722696132571392755795605321240004064237]`. The previous local bound was `13699/9358`. The new proof also bounds the infimum for the five-part construction within **10⁻⁴¹**. The lower bound is specific to this family. The proof leaves the optimum among arbitrary graphs undetermined.

[Standalone Lean source](Erdos1033Next.lean) · Lean 4.37.1 · zero imports · 70 explicit theorem audits · local only

## Exact result

`Erdos1033Next.sharp_multiples` constructs a simple graph on `Fin (N*t)` for each positive integer `t`. Its edge count satisfies `4|E(G)| = (N*t)² + Δ*t²`. At least one triangle exists and **every** triangle has degree sum exactly `T*t`.

```text
N = 9999999999999999999999999999738195172919
T = 14638772269613257139275579560148873876134
E = 24999999999999999999999999998690975864595011880238700224433928804466675831083752
Δ = 47520954800897667173450383791013354447
```

Here `E` counts unordered edges at scale one and `Δ = 4E − N² > 0`. The exact improvement is `13699N − 9358T = 369100959139690659126472540373940955409 > 0`. The improvement in the ratio lies in `[0.0000039442290995, 0.0000039442290996]`.

**Every sufficiently large order.** For each `n ≥ N · (7 · 10^42)`, `exactly_one_over` gives a graph on `Fin n` with exactly `⌊n²/4⌋ + 1` edges and at least one triangle. For every triangle with degree sum `S`, Lean proves `N·S ≤ T·n`. The threshold is sufficient. Its minimality is not claimed.

`below_threshold` verifies the strict margin `S/n < 2(√3 − 1) − 224388/10⁹` by proving the integer inequality `(10⁹(S + 2n) + 224388n)² < 12(10⁹n)²`.

### Small witnesses

Both graphs have exactly one edge above the threshold. Every triangle attains the listed sum, and each ratio strictly improves on `13699/9358`.

| Theorem | Vertices | Edges | Sum | Ratio enclosure |
| --- | ---: | ---: | ---: | ---: |
| `compact` | 2,824 | 1,993,745 | 4,134 | `[1.463881019830028, 1.463881019830029]` |
| `one_extra_edge` | 3,682 | 3,389,282 | 5,390 | `[1.463878326996197, 1.463878326996198]` |

## What changed mathematically

At baseline `83e37d74f`, the two input copies of `Erdos1033Sharp.lean` were identical. They established the 28-vertex weighted degree table, two triangle types, the scaled arithmetic bound and its improvement over `1827/1248`. The sibling `z25701942_Disproof.lean` uses Mathlib and Boundless to realize the earlier 17-vertex construction. I inspected that reference as source. The new proof runs independently of those libraries.

The new graph has parts `A, B, L, R, Z` of sizes `k·a, k·b, h·m, h·m, z`. Join `A` completely to `L, R, Z`, and `B` completely to `Z`. For `A–B` require `(i+j) mod k < p`. For `L–R` require `(i+j) mod h < q`. There are no other edges. Each cyclic window has a fixed count on every full period. Splitting the old middle part into two independent halves frees its degree from the cycle restriction.

The degree formulas in this order are `p·b + 2h·m + z`, `p·a + z`, `k·a + q·m`, `k·a + q·m` and `k·a + k·b`. The only possible triangles are `ABZ` and `ALR`. The witness `best` equalizes their sums. Lean sums Boolean adjacency over `Fin n`, counts individual edges in the strict upper triangle and proves the handshaking identity. Padding supplies arbitrary large orders, `trim` removes excess edges without increasing degrees, and `has_triangle` proves Mantel’s bound to certify nonemptiness after trimming.

### Sharpness within this family

Let `μ` be the infimum of the maximum triangle degree sum divided by the order over unpadded `Pattern` graphs with `4|E| > n²`. The integer inequalities of `family_interval` give

```text
1.46387722696132571392755795605321240004064 ≤ μ ≤ T/N < 1.46387722696132571392755795605321240004065.
```

More precisely, `family_floor` proves a strict lower inequality for an actual triangle of every eligible pattern, including empty-part cases. The infimum need only satisfy the weak lower inequality. The upper endpoint follows from `best` itself. Padding and arbitrary edge deletions are outside the lower-bound quantifier.

The lower proof normalizes the four masses and assumes both sums are capped. It eliminates the internal degree and then bounds the edge count as a linear function of the last mass. Completing squares leaves a quartic in the cross density. Above density `108/1000`, `determinant_nonneg` uses a square and a quadratic bounded below by its chord. At smaller densities, `small_gap` uses the feasible interval and its boundary. Separate arguments cover missing triangle types. The decimal bracket uses only integer and rational arithmetic in Lean.

## Verification

The original baseline was `83e37d74f083a80c0f892a590ecc2881e4f21655`. The local P1 gate now includes this source and compares its explicit axiom transcript below byte for byte. The compiled inventory includes additional generated theorems.

```sh
python3 -I -B ci/verify.py
```

Lean 4.37.1, commit `6be762c4573d467cf3159beda61a8e74cc269a36`, arm64 macOS. The new file passed with exit code 0 and no warnings. SHA-256 is `4bc6c70567a11457b5f679b25eea686beb63840a4d070fa067db6a8bc349509e`. The source has zero occurrences of `sorry`, `admit` or `native_decide`, and no custom axiom declarations. Every explicit theorem, including private helpers, has its own `#print axioms` check.

| Theorems | Kernel dependencies |
| ---: | --- |
| 2 | `[]` |
| 1 | `[Quot.sound]` |
| 3 | `[propext]` |
| 64 | `[propext, Classical.choice, Quot.sound]` |

<details>
<summary>Complete Lean output for all 70 explicit theorems</summary>

```text
'Erdos1033Next.total_empty' does not depend on any axioms
'Erdos1033Next.total_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033Next.total_const' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033Next.total_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033Next.total_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033Next.Graph.handshake' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033Next.block_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033Next.block_congr' depends on axioms: [Quot.sound]
'Erdos1033Next.block_const' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033Next.window_period' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033Next.window_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033Next.Pattern.blocks' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033Next.Pattern.degree' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033Next.Pattern.edge_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033Next.Pattern.triangle_types' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033Next.Pattern.triangle' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033Next.Pattern.attain_abz' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033Next.Pattern.attain_alr' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033Next.Pattern.scale_order' depends on axioms: [propext]
'Erdos1033Next.Pattern.scale_volume' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033Next.Pattern.scale_abz' depends on axioms: [propext]
'Erdos1033Next.Pattern.scale_alr' depends on axioms: [propext]
'Erdos1033Next.realization' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033Next.one_extra_edge' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033Next.compact' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Erdos1033Next.0.Erdos1033Next.quota' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Erdos1033Next.0.Erdos1033Next.total_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033Next.trim' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Erdos1033Next.0.Erdos1033Next.max_on_fin' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Erdos1033Next.0.Erdos1033Next.total_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Erdos1033Next.0.Erdos1033Next.mantel_quad' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033Next.has_triangle' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033Next.arithmetic' does not depend on any axioms
'Erdos1033Next.padded' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033Next.sharp_multiples' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033Next.padding_margin' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033Next.all_large' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033Next.exactly_one_over' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033Next.below_threshold' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Erdos1033Next.0.Erdos1033Next.square_nn' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033Next.determinant_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Erdos1033Next.0.Erdos1033Next.small_cancel' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Erdos1033Next.0.Erdos1033Next.small_square' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Erdos1033Next.0.Erdos1033Next.small_c_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Erdos1033Next.0.Erdos1033Next.small_H_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Erdos1033Next.0.Erdos1033Next.small_U_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Erdos1033Next.0.Erdos1033Next.small_interval' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Erdos1033Next.0.Erdos1033Next.small_interp' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Erdos1033Next.0.Erdos1033Next.small_side' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033Next.small_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033Next.large_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Erdos1033Next.0.Erdos1033Next.quad_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033Next.boundary_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Erdos1033Next.0.Erdos1033Next.cap_empty_z' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033Next.gap_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033Next.family_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Erdos1033Next.0.Erdos1033Next.no_abz' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Erdos1033Next.0.Erdos1033Next.no_alr' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Erdos1033Next.0.Erdos1033Next.realized_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Erdos1033Next.0.Erdos1033Next.mul_difference' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Erdos1033Next.0.Erdos1033Next.trans_lt_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Erdos1033Next.0.Erdos1033Next.unscale' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Erdos1033Next.0.Erdos1033Next.clear_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Erdos1033Next.0.Erdos1033Next.positive_x' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Erdos1033Next.0.Erdos1033Next.integer_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033Next.pattern_attained' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033Next.pattern_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033Next.family_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Erdos1033Next.0.Erdos1033Next.upper_certificate' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1033Next.family_interval' depends on axioms: [propext, Classical.choice, Quot.sound]
```

</details>

## Original five-part implementation diff

This historical patch records the addition of the standalone five-part file to the baseline. The later V2 and CI changes are separate.

<details>
<summary>Unified diff for Erdos1033Next.lean</summary>

```diff
diff --git a/Erdos1033Next.lean b/Erdos1033Next.lean
new file mode 100644
index 0000000000000000000000000000000000000000..f0b00223bdecd53a8b7baf3afa5d695ff46596fb
--- /dev/null
+++ b/Erdos1033Next.lean
@@ -0,0 +1,1279 @@
+/-
+Erdős #1033. Standalone Lean 4.37.1.
+
+Main results in Erdos1033Next
+  one_extra_edge      3682 vertices, exactly one extra edge, sum 5390
+  sharp_multiples     all triangles attain T*t on N*t vertices
+  exactly_one_over    n²/4 rounded down plus one edge for every large n
+  below_threshold     explicit margin from 2*(sqrt 3 - 1)
+  family_floor        matching lower bound for unpadded patterns
+  family_interval     interval of width 10^(-41) for that family
+
+The graph is on Fin n. Edge counts use the strict upper triangle of
+its adjacency matrix. No expanded adjacency matrix needs to be evaluated.
+-/
+
+set_option autoImplicit false
+
+namespace Erdos1033Next
+
+/- Finite sums and the handshaking identity. -/
+
+def total {n : Nat} (f : Fin n → Nat) : Nat := (List.ofFn f).sum
+
+theorem total_empty (f : Fin 0 → Nat) : total f = 0 := rfl
+
+theorem total_step {n : Nat} (f : Fin (n+1) → Nat) :
+    total f = f 0 + total (fun i : Fin n => f i.succ) := by
+  simp [total, List.ofFn_succ]
+
+theorem total_const (n c : Nat) : total (fun _ : Fin n => c) = n * c := by
+  induction n with
+  | zero => simp [total]
+  | succ n ih => rw [total_step, ih, Nat.succ_mul, Nat.add_comm]
+
+theorem total_add {n : Nat} (f g : Fin n → Nat) :
+    total (fun i => f i + g i) = total f + total g := by
+  induction n with
+  | zero => simp [total]
+  | succ n ih =>
+    rw [total_step, total_step f, total_step g, ih (fun i => f i.succ) (fun i => g i.succ)]
+    omega
+
+theorem total_swap {n m : Nat} (f : Fin n → Fin m → Nat) :
+    total (fun i => total (f i)) = total (fun j => total (fun i => f i j)) := by
+  induction n with
+  | zero => simp only [total_empty, total_const, Nat.mul_zero]
+  | succ n ih =>
+    rw [total_step, ih (fun i => f i.succ)]
+    simp only [total_step (n := n), total_add]
+
+structure Graph (n : Nat) where
+  adj : Fin n → Fin n → Bool
+  symm : ∀ i j, adj i j = adj j i
+  loopless : ∀ i, adj i i = false
+
+namespace Graph
+variable {n : Nat} (G : Graph n)
+
+def degree (i : Fin n) : Nat := total fun j => (G.adj i j).toNat
+
+def upper (i j : Fin n) : Nat := if i < j then (G.adj i j).toNat else 0
+
+def edges : Nat := total fun i => total (G.upper i)
+
+def Triangle (i j l : Fin n) : Prop :=
+  G.adj i j = true ∧ G.adj j l = true ∧ G.adj i l = true
+
+theorem handshake : total G.degree = 2 * G.edges := by
+  have splitEntry (i j : Fin n) :
+      (G.adj i j).toNat = G.upper i j + G.upper j i := by
+    unfold upper
+    rcases Nat.lt_trichotomy i.val j.val with h | h | h
+    · rw [ite_eq_left (show i < j from h), ite_eq_right (show ¬ j < i by omega), Nat.add_zero]
+    · rw [Fin.ext h, G.loopless]; simp
+    · rw [ite_eq_right (show ¬ i < j by omega), ite_eq_left (show j < i from h), Nat.zero_add, G.symm]
+  unfold degree edges
+  simp only [splitEntry, total_add]
+  rw [← total_swap G.upper, Nat.two_mul]
+
+end Graph
+
+/- A cyclic window of width p in each k consecutive columns.
+   Its row sum is independent of both the row and the column offset. -/
+
+def block (len : Nat) (f : Nat → Nat) : Nat := total fun j : Fin len => f j.val
+
+theorem block_add (a b : Nat) (f : Nat → Nat) :
+    block (a + b) f = block a f + block b (fun j => f (a + j)) := by
+  unfold block total
+  rw [List.ofFn_add, List.sum_append]
+  rfl
+
+theorem block_congr {n : Nat} {f g : Nat → Nat} (h : ∀ j, j < n → f j = g j) :
+    block n f = block n g := by
+  exact congrArg total (funext fun j : Fin n => h j.val j.isLt)
+
+theorem block_const (n c : Nat) : block n (fun _ => c) = n * c := total_const n c
+
+def window (k p i : Nat) : Bool := decide (i % k < p)
+
+theorem window_period (k p s : Nat) (hp : p ≤ k) :
+    block k (fun j => (window k p (s+j)).toNat) = p := by
+  induction s with
+  | zero =>
+    simp only [Nat.zero_add]
+    have cut : k = p + (k-p) := by omega
+    conv => lhs; arg 1; rw [cut]
+    rw [block_add]
+    have L : block p (fun j => (window k p j).toNat) = block p (fun _ => 1) := by
+      apply block_congr
+      intro j hj
+      simp [window, Nat.mod_eq_of_lt (show j < k by omega), hj]
+    have R : block (k-p) (fun j => (window k p (p+j)).toNat) =
+        block (k-p) (fun _ => 0) := by
+      apply block_congr
+      intro j hj
+      simp [window, Nat.mod_eq_of_lt (show p+j < k by omega)]
+    rw [L, R, block_const, block_const]; simp
+  | succ s ih =>
+    let f := fun i => (window k p (s+i)).toNat
+    have h := congrArg (fun n => block n f) (Nat.add_comm k 1)
+    change block (k+1) f = block (1+k) f at h
+    rw [block_add, block_add 1] at h
+    have one (g : Nat → Nat) : block 1 g = g 0 := by simp [block, total, List.ofFn_succ]
+    rw [one, one] at h
+    simp only [f, Nat.add_zero, ih] at h
+    have per : window k p (s+k) = window k p s := by simp [window, Nat.add_mod_right]
+    simp only [per, ← Nat.add_assoc] at h
+    omega
+
+theorem window_count (k p a s : Nat) (hp : p ≤ k) :
+    block (k*a) (fun j => (window k p (s+j)).toNat) = p*a := by
+  induction a with
+  | zero => simp [block, total]
+  | succ a ih =>
+    rw [Nat.mul_succ, block_add, ih, Nat.mul_succ]
+    simp only [← Nat.add_assoc]
+    rw [window_period _ _ _ hp]
+
+/- Parts A and B meet with density p/k. The middle part splits into
+   two equal halves L and R with cross density q/h. Z meets A and B.
+   I consists of optional isolated vertices for unrestricted orders. -/
+
+inductive Part where
+  | A | B | L | R | Z | I
+
+structure Pattern where
+  k : Nat
+  p : Nat
+  h : Nat
+  q : Nat
+  a : Nat
+  b : Nat
+  m : Nat
+  z : Nat
+  pk : p ≤ k
+  qh : q ≤ h
+
+namespace Pattern
+open Part
+variable (P : Pattern)
+
+def x := P.k * P.a
+def y := P.k * P.b
+def w := P.h * P.m
+def order := P.x + P.y + P.w + P.w + P.z
+
+def part (i : Nat) : Part :=
+  if i < P.x then A
+  else if i < P.x + P.y then B
+  else if i < P.x + P.y + P.w then L
+  else if i < P.x + P.y + P.w + P.w then R
+  else if i < P.order then Z
+  else I
+
+def link (s : Nat) : Part → Part → Bool
+  | A, B | B, A => window P.k P.p s
+  | L, R | R, L => window P.h P.q s
+  | A, L | A, R | A, Z | B, Z | L, A | R, A | Z, A | Z, B => true
+  | _, _ => false
+
+def graph (r : Nat) : Graph (P.order + r) where
+  adj i j := P.link (i.val + j.val) (P.part i.val) (P.part j.val)
+  symm i j := by
+    rw [Nat.add_comm i.val j.val]
+    cases P.part i.val <;> cases P.part j.val <;> rfl
+  loopless i := by cases P.part i.val <;> rfl
+
+def deg : Part → Nat
+  | A => P.p * P.b + P.w + P.w + P.z
+  | B => P.p * P.a + P.z
+  | L | R => P.x + P.q * P.m
+  | Z => P.x + P.y
+  | I => 0
+
+theorem blocks (r : Nat) (f : Nat → Part → Nat) :
+    (total fun j : Fin (P.order + r) => f j.val (P.part j.val)) =
+      block P.x (fun j => f j A) +
+      block P.y (fun j => f (P.x+j) B) +
+      block P.w (fun j => f (P.x+P.y+j) L) +
+      block P.w (fun j => f (P.x+P.y+P.w+j) R) +
+      block P.z (fun j => f (P.x+P.y+P.w+P.w+j) Z) +
+      block r (fun j => f (P.order+j) I) := by
+  change block (P.order+r) (fun i => f i (P.part i)) = _
+  unfold order
+  rw [block_add, block_add, block_add, block_add, block_add]
+  have add {a b c d : Nat} (h : a = c) (g : b = d) : a+b = c+d := by rw [h, g]
+  repeat' apply add
+  all_goals apply block_congr; intro j hj
+  all_goals
+    unfold part order
+    repeat' split
+    all_goals first | rfl | omega
+
+theorem degree (r : Nat) (i : Fin (P.order+r)) :
+    (P.graph r).degree i = P.deg (P.part i.val) := by
+  change (total fun j : Fin (P.order+r) =>
+    (P.link (i.val+j.val) (P.part i.val) (P.part j.val)).toNat) = _
+  rw [P.blocks r (fun j t => (P.link (i.val+j) (P.part i.val) t).toNat)]
+  cases P.part i.val <;>
+    simp only [link, deg, Bool.toNat_true, Bool.toNat_false, block_const,
+      ← Nat.add_assoc, Nat.mul_zero, Nat.mul_one, Nat.zero_add, Nat.add_zero] <;>
+    simp only [x, y, w, window_count _ _ _ _ P.pk, window_count _ _ _ _ P.qh] <;> omega
+
+def volume :=
+  P.x * P.deg A + P.y * P.deg B + P.w * P.deg L + P.w * P.deg R + P.z * P.deg Z
+
+theorem edge_count (r : Nat) : 2 * (P.graph r).edges = P.volume := by
+  rw [← Graph.handshake]
+  have hd : (P.graph r).degree = fun i => P.deg (P.part i.val) := funext (P.degree r)
+  rw [hd, P.blocks r (fun _ t => P.deg t)]
+  simp only [block_const, volume, deg, Nat.mul_zero, Nat.add_zero]
+
+def abz := P.deg A + P.deg B + P.deg Z
+def alr := P.deg A + P.deg L + P.deg R
+
+theorem triangle_types (u v w : Part) (s t l : Nat)
+    (huv : P.link s u v = true) (hvw : P.link t v w = true) (huw : P.link l u w = true) :
+    P.deg u + P.deg v + P.deg w = P.abz ∨ P.deg u + P.deg v + P.deg w = P.alr := by
+  unfold abz alr
+  cases u <;> cases v <;> simp only [link, Bool.false_eq_true] at huv <;> try contradiction
+  all_goals
+    cases w <;> simp only [link, Bool.false_eq_true] at hvw huw <;> try contradiction
+    all_goals omega
+
+theorem triangle (r : Nat) (i j l : Fin (P.order+r)) (h : (P.graph r).Triangle i j l) :
+    let G := P.graph r
+    G.degree i + G.degree j + G.degree l = P.abz ∨
+    G.degree i + G.degree j + G.degree l = P.alr := by
+  dsimp only
+  rw [P.degree, P.degree, P.degree]
+  exact P.triangle_types _ _ _ (i.val+j.val) (j.val+l.val) (i.val+l.val) h.1 h.2.1 h.2.2
+
+theorem attain_abz (r : Nat) (hx : 0 < P.x) (hy : 0 < P.y) (hz : 0 < P.z)
+    (hp : 0 < P.p) :
+    ∃ i j l, (P.graph r).Triangle i j l ∧
+      (P.graph r).degree i + (P.graph r).degree j + (P.graph r).degree l = P.abz := by
+  let z₀ := P.x + P.y + P.w + P.w
+  have ha : P.part 0 = A := by simp [part, hx]
+  have hb : P.part P.x = B := by simp [part, Nat.lt_add_of_pos_right hy]
+  have hc : P.part z₀ = Z := by
+    unfold part order z₀
+    repeat' split
+    all_goals first | rfl | omega
+  refine ⟨⟨0, by unfold order; omega⟩, ⟨P.x, by unfold order; omega⟩,
+    ⟨z₀, by unfold order z₀; omega⟩, ?_⟩
+  constructor
+  · simp only [Graph.Triangle, graph, ha, hb, hc, link, window, Nat.zero_add]
+    simp [x, Nat.mul_mod_right, hp]
+  · simp only [degree, ha, hb, hc, abz]
+
+theorem attain_alr (r : Nat) (hx : 0 < P.x) (hw : 0 < P.w) (hq : 0 < P.q) :
+    ∃ i j l, (P.graph r).Triangle i j l ∧
+      (P.graph r).degree i + (P.graph r).degree j + (P.graph r).degree l = P.alr := by
+  let l₀ := P.x + P.y
+  let r₀ := l₀ + P.w
+  have hpos := Nat.lt_of_lt_of_le hq P.qh
+  have hm : 0 < P.m := Nat.pos_of_mul_pos_left hw
+  have hh : P.h ≤ P.w := Nat.le_mul_of_pos_right P.h hm
+  obtain ⟨d, hd, he⟩ : ∃ d : Nat, d < P.w ∧ (l₀ + r₀ + d) % P.h = 0 := by
+    by_cases h : (l₀+r₀) % P.h = 0
+    · exact ⟨0, hw, h⟩
+    · have hlt := Nat.mod_lt (l₀+r₀) hpos
+      refine ⟨P.h - (l₀+r₀) % P.h, by omega, ?_⟩
+      have id : l₀ + r₀ + (P.h - (l₀+r₀) % P.h) =
+          P.h * ((l₀+r₀) / P.h + 1) := by
+        rw [Nat.mul_succ]
+        have := Nat.div_add_mod (l₀+r₀) P.h
+        omega
+      rw [id, Nat.mul_mod_right]
+  have ha : P.part 0 = A := by simp [part, hx]
+  have hl : P.part l₀ = L := by
+    unfold part order l₀
+    repeat' split
+    all_goals first | rfl | omega
+  have hr : P.part (r₀+d) = R := by
+    unfold part order r₀ l₀
+    repeat' split
+    all_goals first | rfl | omega
+  refine ⟨⟨0, by unfold order; omega⟩, ⟨l₀, by unfold order l₀; omega⟩,
+    ⟨r₀+d, by unfold order r₀ l₀; omega⟩, ?_, ?_⟩
+  · simp only [Graph.Triangle, graph, ha, hl, hr, link, window, ← Nat.add_assoc, he]
+    simp [hq]
+  · simp only [degree, ha, hl, hr, alr]
+
+def scale (t : Nat) : Pattern :=
+  { P with a := P.a*t, b := P.b*t, m := P.m*t, z := P.z*t }
+
+theorem scale_order (t : Nat) : (P.scale t).order = P.order * t := by
+  unfold order x y w scale
+  simp only [Nat.add_mul, Nat.mul_assoc]
+
+theorem scale_volume (t : Nat) : (P.scale t).volume = P.volume * t^2 := by
+  simp only [volume, deg, x, y, w, scale]
+  grind
+
+theorem scale_abz (t : Nat) : (P.scale t).abz = P.abz * t := by
+  simp only [abz, deg, x, y, w, scale, Nat.add_mul, Nat.mul_assoc]
+
+theorem scale_alr (t : Nat) : (P.scale t).alr = P.alr * t := by
+  simp only [alr, deg, x, w, scale, Nat.add_mul, Nat.mul_assoc]
+
+end Pattern
+
+/-- Every positive scale has the stated counts, with an attained,
+    constant triangle degree sum. The extra r vertices are isolated. -/
+theorem realization (P : Pattern) (n e s : Nat)
+    (hn : P.order = n) (he : P.volume = 2*e)
+    (h₁ : P.abz = s) (h₂ : P.alr = s)
+    (hx : 0 < P.x) (hy : 0 < P.y) (hz : 0 < P.z) (hp : 0 < P.p)
+    (t r : Nat) (ht : 0 < t) :
+    ∃ G : Graph (n*t+r), G.edges = e*t^2 ∧ (∃ i j l, G.Triangle i j l) ∧
+      ∀ i j l, G.Triangle i j l → G.degree i + G.degree j + G.degree l = s*t := by
+  rw [← hn, ← P.scale_order]
+  have hxt : 0 < (P.scale t).x := by
+    change 0 < P.k * (P.a*t)
+    rw [← Nat.mul_assoc]
+    exact Nat.mul_pos hx ht
+  have hyt : 0 < (P.scale t).y := by
+    change 0 < P.k * (P.b*t)
+    rw [← Nat.mul_assoc]
+    exact Nat.mul_pos hy ht
+  obtain ⟨i, j, l, h, _⟩ := (P.scale t).attain_abz r hxt hyt (Nat.mul_pos hz ht) hp
+  refine ⟨(P.scale t).graph r, ?_, ⟨i, j, l, h⟩, ?_⟩
+  · have H := (P.scale t).edge_count r
+    rw [P.scale_volume, he, Nat.mul_assoc] at H
+    omega
+  · intro u v w huv
+    have H := (P.scale t).triangle r u v w huv
+    rw [P.scale_abz, P.scale_alr, h₁, h₂] at H
+    exact H.elim id id
+
+/-- A comparatively small certificate just one edge above the threshold. -/
+theorem one_extra_edge :
+    ∃ G : Graph 3682, 4*G.edges = 3682^2 + 4 ∧ (∃ i j l, G.Triangle i j l) ∧
+      (∀ i j l, G.Triangle i j l → G.degree i + G.degree j + G.degree l = 5390) ∧
+      5390 * 9358 < 13699 * 3682 := by
+  let P : Pattern := ⟨131,57,469,142,12,2,1,910,by decide,by decide⟩
+  obtain ⟨G, h, u, v⟩ := realization P 3682 (1841^2+1) 5390
+    (by decide +revert) (by decide +revert) (by decide +revert) (by decide +revert)
+    (by decide +revert) (by decide +revert) (by decide +revert) (by decide +revert)
+    1 0 (by decide)
+  exact ⟨G, by rw [h], u, v, by decide⟩
+
+/-- A second exact one-edge example with fewer than 3000 vertices. -/
+theorem compact :
+    ∃ G : Graph 2824, 4*G.edges = 2824^2 + 4 ∧ (∃ i j l, G.Triangle i j l) ∧
+      (∀ i j l, G.Triangle i j l → G.degree i + G.degree j + G.degree l = 4134) ∧
+      4134 * 9358 < 13699 * 2824 := by
+  let P : Pattern := ⟨9,4,367,107,134,22,1,686,by decide,by decide⟩
+  obtain ⟨G, h, u, v⟩ := realization P 2824 (1412^2+1) 4134
+    (by decide +revert) (by decide +revert) (by decide +revert) (by decide +revert)
+    (by decide +revert) (by decide +revert) (by decide +revert) (by decide +revert)
+    1 0 (by decide)
+  exact ⟨G, by rw [h], u, v, by decide⟩
+
+section EdgeTrimming
+
+private theorem quota {n : Nat} (f : Fin n → Nat) (e : Nat) (h : e ≤ total f) :
+    ∃ g : Fin n → Nat, total g = e ∧ ∀ i, g i ≤ f i := by
+  induction n generalizing e with
+  | zero =>
+    rw [total_empty] at h
+    exact ⟨f, by rw [total_empty]; omega, fun _ => Nat.le_refl _⟩
+  | succ n ih =>
+    rw [total_step] at h
+    let x := min e (f 0)
+    obtain ⟨g, hg, hl⟩ := ih (fun i => f i.succ) (e-x) (by unfold x; omega)
+    refine ⟨Fin.cases (motive := fun _ => Nat) x g, ?_, ?_⟩
+    · rw [total_step]
+      simp only [Fin.cases_zero, Fin.cases_succ, hg]
+      unfold x
+      omega
+    · intro i
+      cases i using Fin.cases
+      · exact Nat.min_le_right _ _
+      · exact hl _
+
+private theorem total_mono {n : Nat} {f g : Fin n → Nat}
+    (h : ∀ i, f i ≤ g i) : total f ≤ total g := by
+  induction n with
+  | zero => rw [total_empty, total_empty]; exact Nat.le_refl _
+  | succ n ih =>
+    rw [total_step, total_step g]
+    exact Nat.add_le_add (h 0) (ih (fun i => h i.succ))
+
+/-- Choose row counts first, then the entries within each row of the strict
+    upper triangle. Reflecting the retained entries gives a spanning subgraph. -/
+theorem trim {n : Nat} (G : Graph n) (e : Nat) (h : e ≤ G.edges) :
+    ∃ H : Graph n, H.edges = e ∧ (∀ i, H.degree i ≤ G.degree i) ∧
+      (∀ i j l, H.Triangle i j l → G.Triangle i j l) := by
+  obtain ⟨r, hr, hl⟩ := quota (fun i => total (G.upper i)) e h
+  obtain ⟨g, hg⟩ := Classical.axiomOfChoice (fun i => quota (G.upper i) (r i) (hl i))
+  let H : Graph n := {
+    adj := fun i j => G.adj i j && (g i j + g j i == 1)
+    symm := fun i j => by rw [G.symm i j, Nat.add_comm]
+    loopless := fun i => by simp [G.loopless]
+  }
+  have sub (i j : Fin n) : H.adj i j = true → G.adj i j = true :=
+    fun h => by simp [H] at h; exact h.1
+  refine ⟨H, ?_, ?_, ?_⟩
+  · have he : H.upper = g := by
+      funext i j
+      have hij := (hg i).2 j
+      have hji := (hg j).2 i
+      unfold Graph.upper at *
+      by_cases l : i < j
+      · simp only [l, ite_true, (show ¬ j < i by omega), ite_false, Nat.le_zero] at hij hji ⊢
+        simp only [H, hji, Nat.add_zero]
+        cases ha : G.adj i j
+        · simp [ha] at hij
+          simp [hij]
+        · simp [ha] at hij
+          rcases (show g i j = 0 ∨ g i j = 1 by omega) with hj | hj <;> simp [hj]
+      · simp [l] at hij ⊢
+        exact hij.symm
+    have eq : (fun i => total (g i)) = r := funext fun i => (hg i).1
+    unfold Graph.edges
+    rw [he, eq, hr]
+  · intro i
+    apply total_mono
+    intro j
+    cases h' : H.adj i j
+    · exact Nat.zero_le _
+    · rw [sub i j h']; exact Nat.le_refl _
+  · exact fun i j l t => ⟨sub i j t.1, sub j l t.2.1, sub i l t.2.2⟩
+
+end EdgeTrimming
+
+section Mantel
+
+private theorem max_on_fin {n : Nat} (f : Fin (n+1) → Nat) :
+    ∃ i, ∀ j, f j ≤ f i := by
+  induction n with
+  | zero =>
+    refine ⟨0, fun j => ?_⟩
+    rw [show j = 0 by omega]
+    exact Nat.le_refl _
+  | succ n ih =>
+    obtain ⟨i, hi⟩ := ih (fun j => f j.succ)
+    rcases Nat.le_total (f 0) (f i.succ) with le | le
+    · refine ⟨i.succ, fun j => ?_⟩
+      cases j using Fin.cases
+      · exact le
+      · exact hi _
+    · refine ⟨0, fun j => ?_⟩
+      cases j using Fin.cases
+      · exact Nat.le_refl _
+      · exact Nat.le_trans (hi _) le
+
+private theorem total_scale {n : Nat} (k : Nat) (f : Fin n → Nat) :
+    (total fun i => k * f i) = k * total f := by
+  induction n with
+  | zero => simp [total_empty]
+  | succ n ih =>
+    rw [total_step, total_step f, Nat.mul_add, ih (fun i => f i.succ)]
+
+private theorem mantel_quad (n d : Nat) : 4*(n*d) ≤ n^2 + 4*(d*d) := by
+  have aux (a b : Nat) (h : a ≤ b) : 2*a*b ≤ a^2+b^2 := by
+    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h
+    have eq : a^2+b^2 = 2*a*b+k^2 := by rw [hk]; grind
+    omega
+  rcases Nat.le_total n (2*d) with h | h
+  · have := aux n (2*d) h
+    grind
+  · have := aux (2*d) n h
+    grind
+
+/-- Mantel's bound. A vertex of maximum degree d has d neighbors of
+    degree at most n-d when no triangle exists. -/
+theorem has_triangle {n : Nat} (G : Graph n) (h : n^2 < 4*G.edges) :
+    ∃ i j l, G.Triangle i j l := by
+  cases n with
+  | zero => simp [Graph.edges, total_empty] at h
+  | succ m =>
+    apply Classical.byContradiction
+    intro ht
+    obtain ⟨i, hi⟩ := max_on_fin G.degree
+    let d := G.degree i
+    have pair (j : Fin (m+1)) (hij : G.adj i j = true) : d + G.degree j ≤ m+1 := by
+      have disj (l : Fin (m+1)) : (G.adj i l).toNat + (G.adj j l).toNat ≤ 1 := by
+        cases hil : G.adj i l <;> cases hjl : G.adj j l <;> try decide
+        exact False.elim (ht ⟨i, j, l, hij, hjl, hil⟩)
+      have t := total_mono disj
+      rw [total_add, total_const, Nat.mul_one] at t
+      exact t
+    have point (j : Fin (m+1)) :
+        G.degree j + 2*d*(G.adj i j).toNat ≤ d + (m+1)*(G.adj i j).toNat := by
+      cases hij : G.adj i j
+      · simpa using hi j
+      · have := pair j hij
+        simp
+        omega
+    have summed := total_mono point
+    rw [total_add, total_add, total_scale, total_scale, total_const, G.handshake] at summed
+    change 2*G.edges + 2*d*d ≤ (m+1)*d + (m+1)*d at summed
+    rw [Nat.mul_assoc] at summed
+    have := mantel_quad (m+1) d
+    omega
+
+end Mantel
+
+/- The high-precision construction. All counts are ordinary natural numbers. -/
+
+def best : Pattern where
+  k := 57353555829207787810128076871
+  p := 24955712029541815222593497207
+  h := 1273437339378592910938176490600415250092
+  q := 383366499081450044595251696955299996750
+  a := 74499031221
+  b := 12369498334
+  m := 1
+  z := 2470906261608934930503367444533589250330
+  pk := by decide
+  qh := by decide
+
+def N : Nat := 9999999999999999999999999999738195172919
+def T : Nat := 14638772269613257139275579560148873876134
+def E : Nat := 24999999999999999999999999998690975864595011880238700224433928804466675831083752
+def excess : Nat := 47520954800897667173450383791013354447
+
+theorem arithmetic :
+    4*E = N^2 + excess ∧ 0 < excess ∧
+    9358*T < 13699*N ∧
+    10^41*T < 146387722696132571392755795605321240004065*N ∧
+    (10^9*(T + 2*N) + 224388*N)^2 < 12*(10^9*N)^2 := by decide
+
+theorem padded (t r : Nat) (ht : 0 < t) :
+    ∃ G : Graph (N*t+r), G.edges = E*t^2 ∧ (∃ i j l, G.Triangle i j l) ∧
+      ∀ i j l, G.Triangle i j l → G.degree i + G.degree j + G.degree l = T*t :=
+  realization best N E T (by decide) (by decide) (by decide) (by decide)
+    (by decide) (by decide) (by decide) (by decide) t r ht
+
+/-- The cap is attained by every triangle, at every positive scale. -/
+theorem sharp_multiples (t : Nat) (ht : 0 < t) :
+    ∃ G : Graph (N*t), 4*G.edges = (N*t)^2 + excess*t^2 ∧
+      (N*t)^2 < 4*G.edges ∧ (∃ i j l, G.Triangle i j l) ∧
+      ∀ i j l, G.Triangle i j l → G.degree i + G.degree j + G.degree l = T*t := by
+  obtain ⟨G, h, tr, all⟩ := padded t 0 ht
+  have he : 4*G.edges = (N*t)^2 + excess*t^2 := by
+    rw [h, ← Nat.mul_assoc, arithmetic.1, Nat.mul_pow, Nat.add_mul]
+  refine ⟨G, he, ?_, tr, all⟩
+  rw [he]
+  exact Nat.lt_add_of_pos_right (Nat.mul_pos arithmetic.2.1 (Nat.pow_pos ht))
+
+/-- Scaling far enough pays for fewer than N isolated vertices. -/
+theorem padding_margin (t r : Nat) (ht : 7*10^42 ≤ t) (hr : r < N) :
+    (N*t+r)^2 < 4*(E*t^2) := by
+  have h1 : 1 ≤ t := Nat.le_trans (by decide) ht
+  have h2 : 3*N^2 ≤ excess*t :=
+    Nat.le_trans (by decide) (Nat.mul_le_mul_left excess ht)
+  have h3 := Nat.mul_le_mul_left (N^2) (show 2*t+1 ≤ 3*t by omega)
+  have h4 := Nat.mul_le_mul_right t h2
+  calc
+    (N*t+r)^2 < (N*t+N)^2 := by
+      have hh := Nat.add_lt_add_left hr (N*t)
+      rw [Nat.pow_two, Nat.pow_two]
+      exact Nat.mul_lt_mul_of_lt_of_lt hh hh
+    _ = N^2*t^2 + N^2*(2*t+1) := by grind
+    _ ≤ N^2*t^2 + excess*t^2 := by
+      apply Nat.add_le_add_left
+      exact Nat.le_trans h3 (by rw [Nat.mul_left_comm, Nat.pow_two t]; grind)
+    _ = 4*(E*t^2) := by rw [← Nat.add_mul, ← arithmetic.1, Nat.mul_assoc]
+
+/-- A graph of each sufficiently large order, with a nonempty set of triangles. -/
+theorem all_large (n : Nat) (hn : N*(7*10^42) ≤ n) :
+    ∃ G : Graph n, n^2 < 4*G.edges ∧ (∃ i j l, G.Triangle i j l) ∧
+      ∀ i j l, G.Triangle i j l → N*(G.degree i + G.degree j + G.degree l) ≤ T*n := by
+  have hN : 0 < N := by decide
+  have ht : 7*10^42 ≤ n/N := (Nat.le_div_iff_mul_le hN).mpr (by rw [Nat.mul_comm]; exact hn)
+  have hr := Nat.mod_lt n hN
+  generalize ht' : n/N = t at *
+  generalize hr' : n%N = r at *
+  have eq := Nat.div_add_mod n N
+  rw [ht', hr'] at eq
+  clear ht' hr' hn
+  subst n
+  obtain ⟨G, h, tr, all⟩ := padded t r (Nat.lt_of_lt_of_le (by decide) ht)
+  refine ⟨G, h ▸ ?_, tr, ?_⟩
+  · exact padding_margin t r ht hr
+  · intro i j l htri
+    rw [all i j l htri, Nat.mul_left_comm]
+    exact Nat.mul_le_mul_left T (Nat.le_add_right _ _)
+
+/-- Even requiring exactly floor(n²/4)+1 edges gives the same upper bound. -/
+theorem exactly_one_over (n : Nat) (hn : N*(7*10^42) ≤ n) :
+    ∃ G : Graph n, G.edges = n^2/4+1 ∧ n^2 < 4*G.edges ∧
+      (∃ i j l, G.Triangle i j l) ∧ ∀ i j l, G.Triangle i j l → N*(G.degree i + G.degree j + G.degree l) ≤ T*n := by
+  obtain ⟨G, he, _, hall⟩ := all_large n hn
+  obtain ⟨H, h, hd, hs⟩ := trim G (n^2/4+1) (by omega)
+  have hgt : n^2 < 4*H.edges := by omega
+  refine ⟨H, h, hgt, has_triangle H hgt, ?_⟩
+  intro i j l htri
+  exact Nat.le_trans (Nat.mul_le_mul_left N (Nat.add_le_add
+    (Nat.add_le_add (hd i) (hd j)) (hd l))) (hall i j l (hs i j l htri))
+
+/-- Square the positive quantities to express the margin 224388/10^9
+    below 2*(sqrt 3 - 1) using natural numbers only. -/
+theorem below_threshold (n : Nat) (hn : N*(7*10^42) ≤ n) :
+    ∃ G : Graph n, G.edges = n^2/4+1 ∧ n^2 < 4*G.edges ∧
+      (∃ i j l, G.Triangle i j l) ∧ ∀ i j l, G.Triangle i j l →
+        (10^9*(G.degree i + G.degree j + G.degree l + 2*n) + 224388*n)^2 <
+        12*(10^9*n)^2 := by
+  obtain ⟨G, e, gt, tr, h⟩ := exactly_one_over n hn
+  refine ⟨G, e, gt, tr, ?_⟩
+  intro i j l htri
+  let s := G.degree i + G.degree j + G.degree l
+  have h1 : N*(10^9*(s + 2*n) + 224388*n) ≤ (10^9*(T + 2*N) + 224388*N)*n := by
+    have hs : N*s ≤ T*n := h i j l htri
+    grind
+  have hn' : 0 < n := Nat.lt_of_lt_of_le (by decide) hn
+  apply Nat.lt_of_mul_lt_mul_left (a := N^2)
+  rw [← Nat.mul_pow]
+  apply Nat.lt_of_le_of_lt (Nat.pow_le_pow_left h1 2)
+  rw [Nat.mul_pow]
+  have h2 := Nat.mul_lt_mul_of_pos_right arithmetic.2.2.2.2 (Nat.pow_pos (n := 2) hn')
+  exact Nat.lt_of_lt_of_eq h2 (by grind)
+
+/- A matching lower certificate for the pattern, up to 10^(-41).
+   In this section p is the A–B density (not a window width), a, b,
+   m, z are normalized part sizes, and r is the normalized internal
+   degree of the middle part. The targets for ABZ and ALR, less 1,
+   are z+p(a+b) and a-(1-p)b+2r respectively. -/
+
+def c : Rat := 46387722696132571392755795605321240004064/100000000000000000000000000000000000000000
+def gap (p a b : Rat) : Rat :=
+  (3+p)*a^2 + (1+p)^2*b^2 + (4-p+p^2)*a*b - (3+p*c)*a -
+    (4*c+(1-p)*(1-2*c))*b + (1-c+c^2)
+
+private theorem square_nn (x : Rat) : 0 ≤ x^2 := by
+  rcases (Rat.le_total (a := 0) (b := x)) with h|h
+  · have hh := Rat.mul_nonneg h h
+    grind
+  · have hi : 0 ≤ -x := by grind
+    have hh := Rat.mul_nonneg hi hi
+    grind
+
+/-- The quartic is a positive quadratic times a square plus an affine remainder.
+The center is a rational approximation of the interior minimum. Both the
+quadratic and remainder have positive endpoint values, and the quadratic
+exceeds its chord by exactly (p - 108/1000) * (1 - p). -/
+theorem determinant_nonneg (p : Rat) (h : 108/1000 ≤ p) (h1 : p ≤ 1) :
+    0 ≤ -4*(2-p)^2*c^2+(16-24*p-16*p^2)*c-4+8*p+7*p^2+2*p^3-p^4 := by
+  let a : Rat := 870241144380202696281422229346357453211/2000000000000000000000000000000000000000
+  let A : Rat := 48718622991376314790663786703090455871576804917180785399085160620830109618757029/2230000000000000000000000000000000000000000000000000000000000000000000000000000000
+  let B : Rat := 196374959228327498235358145467576532106804917180785399085160620830109618757029/2230000000000000000000000000000000000000000000000000000000000000000000000000000000
+  let C : Rat := 86678638258422199899142068312026649726234345039963729231095418620374682113690638305941750414498816239826958580085497891/8920000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
+  let D : Rat := 87227934357983500281564471715615083668027472481238685619305966955989854511757923713941750414498816239826958580085497891/8920000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
+  have u : 0 ≤ p - 108/1000 := by grind
+  have v : 0 ≤ 1-p := by grind
+  have id : -4*(2-p)^2*c^2+(16-24*p-16*p^2)*c-4+8*p+7*p^2+2*p^3-p^4 =
+      (p-a)^2 * ((p-108/1000)*(1-p) + A*(p-108/1000) + B*(1-p)) +
+      C*(p-108/1000) + D*(1-p) := by
+    unfold a A B C D c
+    grind
+  rw [id]
+  exact Rat.add_nonneg (Rat.add_nonneg
+    (Rat.mul_nonneg (square_nn (p-a))
+      (Rat.add_nonneg (Rat.add_nonneg (Rat.mul_nonneg u v)
+        (Rat.mul_nonneg (by unfold A; grind) u))
+        (Rat.mul_nonneg (by unfold B; grind) v)))
+    (Rat.mul_nonneg (by unfold C; grind) u))
+    (Rat.mul_nonneg (by unfold D; grind) v)
+
+private theorem small_cancel {x y : Rat} (hx : 0 < x) (h : 0 ≤ x*y) : 0 ≤ y := by
+  apply Rat.le_of_mul_le_mul_left _ hx
+  simpa using h
+
+/- Completing the square in a leaves a quadratic in b with
+   coefficients U, V, H. These identities apply on both intervals. -/
+private def smallU (p : Rat) := 4*(3+p)*(1-c+c^2) - (3+p*c)^2
+private def smallV (p : Rat) := 2*(4-p+p^2)*(3+p*c) - 4*(3+p)*(4*c+(1-p)*(1-2*c))
+private def smallH (p : Rat) := -4+36*p+11*p^2+6*p^3-p^4
+private def smallQ (p b : Rat) := smallU p + smallV p*b + smallH p*b^2
+private def smallD (p a b : Rat) := 2*(3+p)*a+(4-p+p^2)*b-(3+p*c)
+
+private theorem small_square (p a b : Rat) :
+    4*(3+p)*gap p a b = (smallD p a b)^2 + smallQ p b := by
+  unfold gap smallD smallQ smallU smallV smallH
+  grind
+
+/- For p ≤ 0.108 the residual quadratic can have negative leading
+   coefficient. Restrict it to the feasible interval before bounding it. -/
+private theorem small_c_bounds : 46/100 ≤ c ∧ c ≤ 464/1000 := by
+  unfold c
+  grind
+
+private theorem small_H_upper (p : Rat) (hp : 0 ≤ p) (hp' : p ≤ 108/1000) :
+    smallH p ≤ 4/100 := by
+  have h := Rat.mul_le_mul_of_nonneg_left hp' hp
+  have h' := Rat.mul_le_mul_of_nonneg_left h hp
+  have h'' := Rat.mul_nonneg (Rat.mul_nonneg hp hp) (Rat.mul_nonneg hp hp)
+  unfold smallH
+  grind
+
+private theorem small_U_lower (p : Rat) (hp : 0 ≤ p) (hp' : p ≤ 108/1000) :
+    1/100 ≤ smallU p := by
+  have ⟨cl,cu⟩ := small_c_bounds
+  have c2 : 0 ≤ c := by grind
+  have h := Rat.mul_le_mul_of_nonneg_left cu c2
+  have h' := Rat.mul_le_mul_of_nonneg_left hp' (square_nn c)
+  have hl := square_nn (c - 46/100)
+  have hv : 0 ≤ 4-10*c+4*c^2-p*c^2 := by grind
+  have hvp := Rat.mul_nonneg hp hv
+  have hs := square_nn (464/1000-c)
+  have he : smallU p = 3*(1-2*c)^2+p*(4-10*c+4*c^2-p*c^2) := by
+    unfold smallU
+    grind
+  grind
+
+private theorem small_interval (p S : Rat) (hp : 0 ≤ p) (hp' : p ≤ 108/1000)
+    (hS : (1-p)*S = 1-c) :
+    0 < 2*(3+p)*S-(3+p*c) ∧
+    2*(2*(3+p)*S-(3+p*c)) ≤ 2*(3+p)-(4-p+p^2) := by
+  have ⟨cl,cu⟩ := small_c_bounds
+  have hpos : 0 < 1-p := by grind
+  have hs : 53/100 ≤ S := by
+    apply Rat.le_of_mul_le_mul_left _ hpos
+    grind
+  have ht : S ≤ 61/100 := by
+    apply Rat.le_of_mul_le_mul_left _ hpos
+    grind
+  have h1 := Rat.mul_le_mul_of_nonneg_left ht hp
+  have h2 := Rat.mul_le_mul_of_nonneg_left hs hp
+  have h3 := Rat.mul_le_mul_of_nonneg_left cu hp
+  have h4 := Rat.mul_le_mul_of_nonneg_left cl hp
+  have h5 := Rat.mul_le_mul_of_nonneg_left hp' hp
+  grind
+
+/-- Interpolate the residual quadratic from its value on the line of saturation. -/
+private theorem small_interp (p B b : Rat) (hp : 0 ≤ p) (hp' : p ≤ 108/1000)
+    (hB : 0 < B) (hB' : B ≤ 1/2) (hb : 0 ≤ b) (hb' : b ≤ B)
+    (hq : 0 ≤ smallQ p B) : 0 ≤ smallQ p b := by
+  have hbb := Rat.mul_le_mul_of_nonneg_left hB' hb
+  have h1 := Rat.mul_le_mul_of_nonneg_right (small_H_upper p hp hp')
+      (Rat.mul_nonneg hb (Rat.le_of_lt hB))
+  have h2 := small_U_lower p hp hp'
+  have ht : 0 ≤ smallU p - smallH p*(b*B) := by grind
+  have h3 := Rat.mul_nonneg (show 0 ≤ B-b by grind) ht
+  have h4 := Rat.mul_nonneg hb hq
+  apply small_cancel hB
+  have eq : B * smallQ p b =
+      b * smallQ p B + (B-b)*(smallU p - smallH p*(b*B)) := by
+    unfold smallQ
+    grind
+  rw [eq]
+  exact Rat.add_nonneg h4 h3
+
+private theorem small_side (p S a b B : Rat) (hp : 0 ≤ p)
+    (hS : a+b ≤ S) (hB : smallD p (S-B) B = 0)
+    (hD : 0 < 2*(3+p)-(4-p+p^2)) (hb' : B ≤ b)
+    (hg : 0 ≤ gap p (S-b) b) : 0 ≤ gap p a b := by
+  have hpos : 0 < 4*(3+p) := by grind
+  have h1 := Rat.mul_le_mul_of_nonneg_left hb' (Rat.le_of_lt hD)
+  have h2 := Rat.mul_le_mul_of_nonneg_left (show a ≤ S-b by grind)
+    (show 0 ≤ 2*(3+p) by grind)
+  have h3 : smallD p a b ≤ smallD p (S-b) b ∧ smallD p (S-b) b ≤ 0 := by
+    unfold smallD at *
+    grind
+  have h4 := Rat.mul_nonneg
+    (show 0 ≤ smallD p (S-b) b - smallD p a b by grind)
+    (show 0 ≤ -smallD p (S-b) b - smallD p a b by grind)
+  have h5 := Rat.mul_nonneg (Rat.le_of_lt hpos) hg
+  apply small_cancel hpos
+  rw [small_square] at h5 ⊢
+  grind
+
+/-- For small cross density, the minimum is controlled by the boundary and
+    the residual quadratic obtained by completing the square in a. -/
+theorem small_gap (p a b : Rat) (hp : 0 ≤ p) (hp' : p ≤ 108/1000)
+    (hb : 0 ≤ b) (hs : (1-p)*(a+b) ≤ 1-c)
+    (boundary : ∀ x y : Rat, (1-p)*(x+y) = 1-c → 0 ≤ gap p x y) : 0 ≤ gap p a b := by
+  let S := (1-c)/(1-p)
+  have ht : 0 < 1-p := by grind
+  have hS : (1-p)*S = 1-c := by
+    rw [Rat.mul_comm]
+    exact Rat.div_mul_cancel (Rat.ne_of_gt ht)
+  have hsb : a+b ≤ S := by
+    apply Rat.le_of_mul_le_mul_left _ ht
+    rw [hS]
+    exact hs
+  obtain ⟨hlo,hhi⟩ := small_interval p S hp hp' hS
+  let D := 2*(3+p)-(4-p+p^2)
+  let B := (2*(3+p)*S-(3+p*c))/D
+  have hD : 0 < D := by unfold D; grind
+  have hB : B*D = 2*(3+p)*S-(3+p*c) := Rat.div_mul_cancel (Rat.ne_of_gt hD)
+  have hB0 : 0 < B := by
+    apply Rat.lt_of_mul_lt_mul_right _ (Rat.le_of_lt hD)
+    rw [Rat.zero_mul, hB]
+    exact hlo
+  have hB1 : B ≤ 1/2 := by
+    apply Rat.le_of_mul_le_mul_right _ hD
+    unfold D at *
+    grind
+  have hB2 : smallD p (S-B) B = 0 := by
+    unfold smallD
+    unfold D at hB
+    grind
+  have hbound : ∀ y : Rat, 0 ≤ gap p (S-y) y := by
+    intro y
+    apply boundary
+    grind
+  cases (Rat.le_total : b ≤ B ∨ B ≤ b) with
+  | inl h =>
+    have hpos : 0 < 4*(3+p) := by grind
+    have hq : 0 ≤ smallQ p B := by
+      have hq' := Rat.mul_nonneg (Rat.le_of_lt hpos) (hbound B)
+      rw [small_square, hB2] at hq'
+      grind
+    apply small_cancel hpos
+    rw [small_square]
+    exact Rat.add_nonneg (square_nn _) (small_interp p B b hp hp' hB0 hB1 hb h hq)
+  | inr h => exact small_side p S a b B hp hsb hB2 hD h (hbound b)
+
+/-- When the determinant is positive, complete the two squares in a and b.
+    The remaining term is the quartic checked by determinant_nonneg. -/
+theorem large_gap (p a b : Rat) (hp : 108/1000 ≤ p) (hp' : p ≤ 1) :
+    0 ≤ gap p a b := by
+  have h0 : 0 ≤ p := by grind
+  have h1 := Rat.mul_le_mul_of_nonneg_left hp h0
+  have h2 := Rat.mul_le_mul_of_nonneg_left hp' (Rat.pow_nonneg (n := 3) h0)
+  have h3 := Rat.pow_nonneg (n := 3) h0
+  have hH : 0 < smallH p := by unfold smallH; grind
+  have hA : 0 < 4*(3+p) := by grind
+  have hh : 4*smallH p*smallU p - (smallV p)^2 =
+      16*(3+p)*(-4*(2-p)^2*c^2+(16-24*p-16*p^2)*c-4+8*p+7*p^2+2*p^3-p^4) := by
+    unfold smallH smallU smallV
+    grind
+  have hq : 0 ≤ smallQ p b := by
+    apply small_cancel (show 0 < 4*smallH p by grind)
+    have id : 4*smallH p*smallQ p b =
+        (2*smallH p*b+smallV p)^2 + (4*smallH p*smallU p - (smallV p)^2) := by
+      unfold smallQ
+      grind
+    rw [id, hh]
+    exact Rat.add_nonneg (square_nn _) (Rat.mul_nonneg (by grind) (determinant_nonneg p hp hp'))
+  apply small_cancel hA
+  rw [small_square]
+  exact Rat.add_nonneg (square_nn _) hq
+
+private theorem quad_floor (x : Rat) : 0 ≤ 3*x^2 - (3+c)*x + 1 := by
+  have hc : 0 ≤ 12 - (3+c)^2 := by decide +kernel
+  have hs := square_nn (6*x - (3+c))
+  have he : 12*(3*x^2 - (3+c)*x + 1) = (6*x - (3+c))^2 + (12 - (3+c)^2) := by grind
+  grind
+
+theorem boundary_gap (p x y : Rat) (hp : 0 ≤ p) (_hp' : p ≤ 1)
+    (h : (1-p)*(x+y) = 1-c) : 0 ≤ gap p x y := by
+  have hi : gap p x y = (3*(x+y)^2 - (3+c)*(x+y) + 1) + p*(x-y)^2 +
+      ((1-p)*(x+y) - (1-c))*(c - (2+p)*y) := by unfold gap; grind
+  rw [hi, h, Rat.sub_self, Rat.zero_mul, Rat.add_zero]
+  exact Rat.add_nonneg (quad_floor (x+y)) (Rat.mul_nonneg hp (square_nn _))
+
+/-- Moving all of Z into the middle while preserving the ALR cap. -/
+private theorem cap_empty_z (p a b : Rat) (hp : 0 ≤ p) (hp' : p ≤ 1)
+    (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ c-a+(1-p)*b) :
+    0 ≤ 1 - 4*(a*(1-a)-(1-p)*a*b) - (1-a-b)*(c-a+(1-p)*b) := by
+  have hu : 0 ≤ 1-p := by grind
+  by_cases h : 1 ≤ 5*a
+  · have hd := Rat.add_nonneg (Rat.mul_nonneg hu (show 0 ≤ 5*a-1 from by grind)) hr
+    have hq := quad_floor (1-a)
+    have he : 1 - 4*(a*(1-a)-(1-p)*a*b) - (1-a-b)*(c-a+(1-p)*b) =
+        (3*(1-a)^2 - (3+c)*(1-a) + 1) + b*((1-p)*(5*a-1) + (c-a+(1-p)*b)) := by grind
+    rw [he]
+    exact Rat.add_nonneg hq (Rat.mul_nonneg hb hd)
+  · have hc : 0 ≤ 2-4*c ∧ 1 ≤ 5*c := by decide +kernel
+    have h1 := Rat.mul_nonneg hc.1 (show 0 ≤ 1-a from by grind)
+    have h2 := Rat.mul_nonneg (show 0 ≤ 1-5*a from by grind) (show 0 ≤ 1+5*a from by grind)
+    have h3 := square_nn a
+    have h4 := Rat.mul_nonneg hp (square_nn (1-5*a))
+    have h5 := Rat.mul_nonneg hu (square_nn (2*b+5*a-1))
+    have h6 := Rat.mul_nonneg hb (show 0 ≤ c-a from by grind)
+    have he : 4*(1 - 4*(a*(1-a)-(1-p)*a*b) - (1-a-b)*(c-a+(1-p)*b)) =
+        (2-4*c)*(1-a) + (1-5*a)*(1+5*a) + 12*a^2 + p*(1-5*a)^2 +
+        (1-p)*(2*b+5*a-1)^2 + 4*(b*(c-a)) := by grind
+    grind
+
+theorem gap_nonneg (p a b : Rat) (hp : 0 ≤ p) (hp' : p ≤ 1) (hb : 0 ≤ b)
+    (hs : (1-p)*(a+b) ≤ 1-c) : 0 ≤ gap p a b := by
+  cases (Rat.le_total : p ≤ 108/1000 ∨ 108/1000 ≤ p) with
+  | inl h => exact small_gap p a b hp h hb hs (fun x y => boundary_gap p x y hp hp')
+  | inr h => exact large_gap p a b h hp'
+
+/-- A degree-sum cap on both triangle types forces the density down to the
+    Turán threshold or below. Eliminate r, then optimize linearly in z. -/
+theorem family_lower (p a b m z r : Rat) (hp : 0 ≤ p) (hp' : p ≤ 1)
+    (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : 0 ≤ m) (hz : 0 ≤ z)
+    (sum : a+b+m+z=1) (hE : 1 < 4*(a*(1-a)-(1-p)*a*b+b*z)+2*m*r) :
+    c < max (z+p*(a+b)) (a-(1-p)*b+2*r) := by
+  apply Rat.not_le.mp
+  intro h
+  have hZ : 0 ≤ c-p*(a+b)-z := by grind
+  have hR : 0 ≤ c-a+(1-p)*b-2*r := by grind
+  have hr := Rat.mul_nonneg hm hR
+  by_cases hB : 4*b ≤ c-a+(1-p)*b
+  · have hq := cap_empty_z p a b hp hp' ha hb (by grind)
+    have hz' := Rat.mul_nonneg hz (Rat.le_iff_sub_nonneg _ _ |>.mp hB)
+    have he : 1 - (4*(a*(1-a)-(1-p)*a*b+b*z)+2*m*r) =
+        (1 - 4*(a*(1-a)-(1-p)*a*b) - (1-a-b)*(c-a+(1-p)*b)) +
+        z*(c-a+(1-p)*b-4*b) + m*(c-a+(1-p)*b-2*r) := by grind
+    grind
+  · have hT : 0 ≤ 4*b-(c-a+(1-p)*b) := by grind
+    by_cases hD : (1-p)*(a+b) ≤ 1-c
+    · have hg := gap_nonneg p a b hp hp' hb hD
+      have hz' := Rat.mul_nonneg hZ hT
+      have he : 1 - (4*(a*(1-a)-(1-p)*a*b+b*z)+2*m*r) =
+          gap p a b + (c-p*(a+b)-z)*(4*b-(c-a+(1-p)*b)) +
+          m*(c-a+(1-p)*b-2*r) := by unfold gap; grind
+      grind
+    · have hq := quad_floor (a+b)
+      have hs := Rat.mul_nonneg hp (square_nn (a-b))
+      have hd := Rat.mul_nonneg (show 0 ≤ (1-p)*(a+b)-(1-c) from by grind) (Rat.add_nonneg ha hb)
+      have ht := Rat.mul_nonneg hm hT
+      have he : 1 - (4*(a*(1-a)-(1-p)*a*b+b*z)+2*m*r) =
+          (3*(a+b)^2 - (3+c)*(a+b) + 1) + p*(a-b)^2 +
+          ((1-p)*(a+b)-(1-c))*(a+b) + m*(4*b-(c-a+(1-p)*b)) +
+          m*(c-a+(1-p)*b-2*r) := by grind
+      grind
+
+/-- If no ABZ triangle exists, only the ALR constraint is needed. -/
+private theorem no_abz (p a b m z r : Rat) (hp : 0 ≤ p) (hp' : p ≤ 1)
+    (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : 0 ≤ m) (hz : 0 ≤ z) (hr : 0 ≤ r)
+    (sum : a+b+m+z=1) (hE : 1 < 4*(a*(1-a)-(1-p)*a*b+b*z)+2*m*r)
+    (absent : p=0 ∨ b=0 ∨ z=0) : c < a-(1-p)*b+2*r := by
+  apply Rat.not_le.mp
+  intro h
+  have hR : 0 ≤ c-a+(1-p)*b-2*r := by grind
+  have hq := cap_empty_z p a b hp hp' ha hb (by grind)
+  have hm' := Rat.mul_nonneg hm hR
+  have he : 1 - (4*(a*(1-a)-(1-p)*a*b+b*z)+2*m*r) =
+      (1 - 4*(a*(1-a)-(1-p)*a*b) - (1-a-b)*(c-a+(1-p)*b)) +
+      z*(c-a+(1-p)*b-4*b) + m*(c-a+(1-p)*b-2*r) := by grind
+  by_cases hB : 4*b ≤ c-a+(1-p)*b
+  · have hz' := Rat.mul_nonneg hz (Rat.le_iff_sub_nonneg _ _ |>.mp hB)
+    grind
+  · have hs := square_nn (2*(a+b)-1)
+    have ht := Rat.mul_nonneg hm (show 0 ≤ 4*b-2*r from by grind)
+    have hi : 1 - (4*(a*(1-a)-(1-p)*a*b+b*z)+2*m*r) =
+        (2*(a+b)-1)^2 - 4*p*a*b + m*(4*b-2*r) := by grind
+    by_cases hZ : z=0
+    · rw [hZ, Rat.zero_mul] at he
+      rw [hZ] at hE
+      grind
+    · have hs0 : 4*p*a*b=0 := by grind
+      grind
+
+/-- If no ALR triangle exists, only the ABZ constraint is needed. -/
+private theorem no_alr (p a b m z : Rat) (hp : 0 ≤ p)
+    (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : 0 ≤ m)
+    (sum : a+b+m+z=1) (hE : 1 < 4*(a*(1-a)-(1-p)*a*b+b*z)) :
+    c < z+p*(a+b) := by
+  apply Rat.not_le.mp
+  intro h
+  have hd : 0 ≤ m-(1-c-(1-p)*(a+b)) := by grind
+  have h1 := Rat.mul_nonneg hb hd
+  have h2 := Rat.mul_nonneg hp (square_nn b)
+  by_cases hs : a+b ≤ 1-c
+  · have h3 := Rat.mul_nonneg hb (show 0 ≤ 1-c-(a+b) from by grind)
+    have h4 := square_nn (2*(a+b)-1)
+    have hi : 1 - 4*(a*(1-a)-(1-p)*a*b+b*z) =
+        (2*(a+b)-1)^2 + 4*(b*(m-(1-c-(1-p)*(a+b)))) + 4*(p*b^2) + 4*(b*(1-c-(a+b))) := by grind
+    grind
+  · have h3 := quad_floor (a+b)
+    have h4 := Rat.mul_nonneg hp (square_nn (a-b))
+    by_cases ht : 3*b ≤ a
+    · have h6 := Rat.mul_nonneg (show 0 ≤ a+b-(1-c) from by grind) (show 0 ≤ a-3*b from by grind)
+      have hi : 1 - 4*(a*(1-a)-(1-p)*a*b+b*z) =
+          (3*(a+b)^2-(3+c)*(a+b)+1) + 4*(b*(m-(1-c-(1-p)*(a+b)))) +
+          4*(p*b^2) + (a+b-(1-c))*(a-3*b) := by grind
+      grind
+    · have h6 := Rat.mul_nonneg hm (show 0 ≤ 3*b-a from by grind)
+      have h7 := Rat.mul_nonneg hd (Rat.add_nonneg ha hb)
+      have hi : 1 - 4*(a*(1-a)-(1-p)*a*b+b*z) =
+          (3*(a+b)^2-(3+c)*(a+b)+1) + p*(a-b)^2 +
+          m*(3*b-a) + (m-(1-c-(1-p)*(a+b)))*(a+b) := by grind
+      grind
+
+private theorem realized_bound (p a b m z r : Rat) (hp : 0 ≤ p) (hp' : p ≤ 1)
+    (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : 0 ≤ m) (hz : 0 ≤ z) (hr : 0 ≤ r)
+    (sum : a+b+m+z=1) (hE : 1 < 4*(a*(1-a)-(1-p)*a*b+b*z)+2*m*r)
+    (h : c < max (z+p*(a+b)) (a-(1-p)*b+2*r)) :
+    (0 < p ∧ 0 < b ∧ 0 < z ∧ c < z+p*(a+b)) ∨ (0 < r ∧ c < a-(1-p)*b+2*r) := by
+  by_cases hR : r=0
+  · rw [hR, Rat.mul_zero, Rat.add_zero] at hE
+    have h1 : 0 < p ∧ 0 < b := by
+      have h2 := square_nn (2*(a+b)-1)
+      have h3 := Rat.mul_nonneg hb hm
+      have hi : 1 - 4*(a*(1-a)-(1-p)*a*b+b*z) =
+          (2*(a+b)-1)^2 - 4*p*a*b + 4*(b*m) := by grind
+      have h4 : 0 < 4*p*a*b := by grind
+      have h5 : 4*p*a*b ≠ 0 := Rat.ne_of_gt h4
+      grind
+    have hZ : 0 < z := by
+      have h2 := square_nn (2*a-1)
+      have h3 := Rat.mul_nonneg (Rat.mul_nonneg (show 0 ≤ 1-p from by grind) ha) hb
+      have hi : 1 - 4*(a*(1-a)-(1-p)*a*b+b*z) =
+          (2*a-1)^2 + 4*((1-p)*a*b) - 4*b*z := by grind
+      have h4 : 0 < 4*b*z := by grind
+      have h5 : 4*b*z ≠ 0 := Rat.ne_of_gt h4
+      grind
+    exact Or.inl ⟨h1.1, h1.2, hZ, no_alr p a b m z hp ha hb hm sum hE⟩
+  · by_cases hA : p=0 ∨ b=0 ∨ z=0
+    · exact Or.inr ⟨by grind, no_abz p a b m z r hp hp' ha hb hm hz hr sum hE hA⟩
+    · grind
+
+private theorem mul_difference (a b c : Rat) : (a-b)*c = a*c-b*c := by grind
+
+private theorem trans_lt_le {a b c : Rat} (h : a < b) (g : b ≤ c) : a < c := by grind
+
+private theorem unscale {x y n : Rat} (hn : 0 < n) (h : x*n = y*n) : x = y := by
+  have e := congrArg (fun z => z/n) h
+  simpa only [Rat.mul_div_cancel (Rat.ne_of_gt hn)] using e
+
+private theorem clear_scale (p a b m z r n : Rat) :
+    (4*(a*(1-a)-(1-p)*a*b+b*z)+2*m*r)*n^2 =
+      4*((a*n)*(n-(a*n))-(a*n)*(b*n)+(p*(a*n))*(b*n)+(b*n)*(z*n))+
+      2*(m*n)*(r*n) := by grind
+
+private theorem positive_x (P : Pattern) (he : P.order^2 < 2*P.volume) : 0 < P.x := by
+  by_cases hx : P.x=0
+  · have h0 : P.p * P.a = 0 := Nat.eq_zero_of_le_zero (Nat.le_trans
+      (Nat.mul_le_mul_right P.a P.pk) (Nat.le_of_eq hx))
+    have hr : P.w * (P.q * P.m) ≤ P.w * P.w :=
+      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right P.m P.qh)
+    have hy : 4*(P.y*P.z) ≤ (P.y+P.z)^2 := by
+      rcases Nat.le_total P.y P.z with h|h
+      · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
+        rw [hd]
+        grind
+      · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
+        rw [hd]
+        grind
+    simp only [Pattern.order, Pattern.volume, Pattern.deg, hx, h0, Nat.zero_mul, Nat.zero_add] at he
+    have hi : (P.y+P.w+P.w+P.z)^2 =
+        (P.y+P.z)^2 + 4*(P.w*P.w) + 4*P.w*(P.y+P.z) := by grind
+    rw [hi, Nat.mul_comm P.z P.y] at he
+    omega
+  · omega
+
+private theorem integer_lower {s n : Nat} (h : (1+c)*(n : Rat) < s) :
+    146387722696132571392755795605321240004064 * n < 100000000000000000000000000000000000000000 * s := by
+  apply Rat.natCast_lt_natCast.mp
+  simp only [Rat.natCast_mul, Rat.natCast_ofNat]
+  have hc : (100000000000000000000000000000000000000000 : Rat)*(1+c) = 146387722696132571392755795605321240004064 := by decide +kernel
+  rw [← hc, Rat.mul_assoc]
+  exact Rat.mul_lt_mul_of_pos_left h (by decide +kernel)
+
+/-- Even if a part is empty, some actual triangle witnesses the family lower bound. -/
+theorem pattern_attained (P : Pattern)
+    (he : P.order^2 < 2*P.volume) :
+    ∃ i j l, (P.graph 0).Triangle i j l ∧
+      146387722696132571392755795605321240004064 * P.order < 100000000000000000000000000000000000000000 *
+      ((P.graph 0).degree i + (P.graph 0).degree j + (P.graph 0).degree l) := by
+  have hx := positive_x P he
+  have hk : 0 < P.k := Nat.pos_of_mul_pos_right hx
+  have hn : 0 < P.order := by unfold Pattern.order; omega
+  let n : Rat := P.order
+  let p : Rat := (P.p : Rat)/P.k
+  let a : Rat := (P.x : Rat)/n
+  let b : Rat := (P.y : Rat)/n
+  let m : Rat := (P.w+P.w : Rat)/n
+  let z : Rat := (P.z : Rat)/n
+  let r : Rat := ((P.q : Rat)*P.m)/n
+  have hn' : 0 < n := Rat.natCast_pos.mpr hn
+  have hk' : 0 < (P.k : Rat) := Rat.natCast_pos.mpr hk
+  have hp : 0 ≤ p := Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr hk'))
+  have hp' : p ≤ 1 := by
+    apply Rat.le_of_mul_le_mul_right _ hk'
+    rw [Rat.one_mul, show p*P.k = P.p from Rat.div_mul_cancel (Rat.ne_of_gt hk')]
+    exact Rat.natCast_le_natCast.mpr P.pk
+  have hn0 := Rat.ne_of_gt hn'
+  have ax : a*n = P.x := Rat.div_mul_cancel hn0
+  have by' : b*n = P.y := Rat.div_mul_cancel hn0
+  have mw : m*n = (P.w : Rat)+P.w := Rat.div_mul_cancel hn0
+  have zz : z*n = P.z := Rat.div_mul_cancel hn0
+  have rr : r*n = (P.q : Rat)*P.m := Rat.div_mul_cancel hn0
+  have px : p*P.x = (P.p : Rat)*P.a := by
+    rw [Pattern.x, Rat.natCast_mul, ← Rat.mul_assoc, show p*P.k = P.p from Rat.div_mul_cancel (Rat.ne_of_gt hk')]
+  have py : p*P.y = (P.p : Rat)*P.b := by
+    rw [Pattern.y, Rat.natCast_mul, ← Rat.mul_assoc, show p*P.k = P.p from Rat.div_mul_cancel (Rat.ne_of_gt hk')]
+  have sum : a+b+m+z=1 := by
+    apply unscale hn'
+    rw [Rat.add_mul, Rat.add_mul, Rat.add_mul, ax, by', mw, zz, Rat.one_mul]
+    simp only [n, Pattern.order, Rat.natCast_add, Rat.add_assoc]
+  have energy : 1 < 4*(a*(1-a)-(1-p)*a*b+b*z)+2*m*r := by
+    apply (Rat.mul_lt_mul_right (Rat.pow_pos (n := 2) hn')).mp
+    rw [Rat.one_mul, clear_scale, ax, by', mw, zz, rr, px]
+    have e : (P.order : Rat)^2 < 2*P.volume := by
+      simpa only [Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_ofNat] using Rat.natCast_lt_natCast.mpr he
+    refine trans_lt_le e ?_
+    suffices 2*(P.volume : Rat) =
+        4*((P.x : Rat)*(n-P.x)-(P.x : Rat)*P.y+((P.p : Rat)*P.a)*P.y+(P.y : Rat)*P.z)+
+        2*((P.w : Rat)+P.w)*((P.q : Rat)*P.m) by rw [this]; exact Rat.le_refl
+    simp only [n, Pattern.volume, Pattern.deg, Pattern.order, Pattern.x, Pattern.y,
+      Rat.natCast_mul, Rat.natCast_add]
+    grind
+  have za : (1 + (z+p*(a+b)))*n = P.abz := by
+    rw [Rat.add_mul, Rat.one_mul, Rat.add_mul, zz, Rat.mul_assoc p, Rat.add_mul, ax, by', Rat.mul_add, px, py]
+    simp only [n, Pattern.order, Pattern.abz, Pattern.deg, Rat.natCast_mul, Rat.natCast_add]
+    grind
+  have lr : (1 + (a-(1-p)*b+2*r))*n = P.alr := by
+    rw [Rat.add_mul, Rat.one_mul, Rat.add_mul, Rat.mul_assoc 2, rr, mul_difference, ax, Rat.mul_assoc, by',
+      mul_difference, Rat.one_mul, py]
+    simp only [n, Pattern.order, Pattern.alr, Pattern.deg, Rat.natCast_mul, Rat.natCast_add]
+    grind
+  have hi := Rat.le_of_lt (Rat.inv_pos.mpr hn')
+  have ha : 0 ≤ a := Rat.mul_nonneg Rat.natCast_nonneg hi
+  have hb : 0 ≤ b := Rat.mul_nonneg Rat.natCast_nonneg hi
+  have hm : 0 ≤ m := Rat.mul_nonneg (Rat.add_nonneg Rat.natCast_nonneg Rat.natCast_nonneg) hi
+  have hz : 0 ≤ z := Rat.mul_nonneg Rat.natCast_nonneg hi
+  have hr : 0 ≤ r := Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg) hi
+  have h := family_lower p a b m z r hp hp' ha hb hm hz sum energy
+  rcases realized_bound p a b m z r hp hp' ha hb hm hz hr sum energy h with
+      ⟨hP, hB, hZ, hT⟩ | ⟨hR, hT⟩
+  · have hpp : 0 < P.p := Rat.natCast_pos.mp (by
+      rw [← show p*P.k = P.p from Rat.div_mul_cancel (Rat.ne_of_gt hk')]
+      exact Rat.mul_pos hP hk')
+    have hyy : 0 < P.y := Rat.natCast_pos.mp (by rw [← by']; exact Rat.mul_pos hB hn')
+    have hzz : 0 < P.z := Rat.natCast_pos.mp (by rw [← zz]; exact Rat.mul_pos hZ hn')
+    obtain ⟨i, j, l, ht, hd⟩ := P.attain_abz 0 hx hyy hzz hpp
+    refine ⟨i, j, l, ht, ?_⟩
+    rw [hd]
+    apply integer_lower
+    rw [← za]
+    exact Rat.mul_lt_mul_of_pos_right (Rat.add_lt_add_left.mpr hT) hn'
+  · have hrm : 0 < P.q*P.m := Rat.natCast_pos.mp (by
+      rw [Rat.natCast_mul, ← rr]
+      exact Rat.mul_pos hR hn')
+    have hw : 0 < P.w := Nat.lt_of_lt_of_le hrm (Nat.mul_le_mul_right _ P.qh)
+    obtain ⟨i, j, l, ht, hd⟩ := P.attain_alr 0 hx hw (Nat.pos_of_mul_pos_right hrm)
+    refine ⟨i, j, l, ht, ?_⟩
+    rw [hd]
+    apply integer_lower
+    rw [← lr]
+    exact Rat.mul_lt_mul_of_pos_right (Rat.add_lt_add_left.mpr hT) hn'
+
+theorem pattern_lower (P : Pattern)
+    (he : P.order^2 < 2*P.volume) :
+    146387722696132571392755795605321240004064 * P.order < 100000000000000000000000000000000000000000 * max P.abz P.alr := by
+  obtain ⟨i, j, l, ht, hd⟩ := pattern_attained P he
+  rcases P.triangle 0 i j l ht with h|h <;> rw [h] at hd <;> omega
+
+
+/-- The lower end of the interval is witnessed by a triangle of every
+    unpadded pattern above the threshold. There is no positivity condition
+    on the individual part sizes or window widths. -/
+theorem family_floor (P : Pattern) (he : P.order^2 < 4*(P.graph 0).edges) :
+    ∃ i j l, (P.graph 0).Triangle i j l ∧
+      146387722696132571392755795605321240004064 * P.order <
+        10^41 * ((P.graph 0).degree i + (P.graph 0).degree j + (P.graph 0).degree l) := by
+  apply pattern_attained
+  rw [← P.edge_count 0, ← Nat.mul_assoc]
+  exact he
+
+private theorem upper_certificate (P : Pattern) (L : Nat)
+    (he : P.order^2 < 2*P.volume)
+    (h₁ : 10^41 * P.abz < (L+1)*P.order)
+    (h₂ : 10^41 * P.alr < (L+1)*P.order) :
+    P.order^2 < 4*(P.graph 0).edges ∧
+    ∀ i j l, (P.graph 0).Triangle i j l →
+      10^41 * ((P.graph 0).degree i + (P.graph 0).degree j + (P.graph 0).degree l)
+        < (L+1)*P.order := by
+  rw [← P.edge_count 0, ← Nat.mul_assoc] at he
+  refine ⟨he, ?_⟩
+  intro i j l ht
+  rcases P.triangle 0 i j l ht with h|h
+  · rw [h]; exact h₁
+  · rw [h]; exact h₂
+
+/-- The exhibited pattern lies above the density threshold and beats the
+    upper endpoint. Every unpadded pattern above the threshold has an
+    actual triangle beating the lower endpoint. -/
+theorem family_interval :
+    let L := 146387722696132571392755795605321240004064
+    best.order^2 < 4*(best.graph 0).edges ∧
+    (∀ i j l, (best.graph 0).Triangle i j l →
+      10^41 * ((best.graph 0).degree i + (best.graph 0).degree j + (best.graph 0).degree l)
+        < (L+1)*best.order) ∧
+    (∀ P : Pattern, P.order^2 < 4*(P.graph 0).edges →
+      ∃ i j l, (P.graph 0).Triangle i j l ∧
+        L * P.order < 10^41 * ((P.graph 0).degree i + (P.graph 0).degree j +
+          (P.graph 0).degree l)) := by
+  have h := upper_certificate best 146387722696132571392755795605321240004064
+    (by decide) (by decide) (by decide)
+  exact ⟨h.1, h.2, family_floor⟩
+
+end Erdos1033Next
+
+/- Kernel dependency audit for every theorem above, including private helpers. -/
+#print axioms Erdos1033Next.total_empty
+#print axioms Erdos1033Next.total_step
+#print axioms Erdos1033Next.total_const
+#print axioms Erdos1033Next.total_add
+#print axioms Erdos1033Next.total_swap
+#print axioms Erdos1033Next.Graph.handshake
+#print axioms Erdos1033Next.block_add
+#print axioms Erdos1033Next.block_congr
+#print axioms Erdos1033Next.block_const
+#print axioms Erdos1033Next.window_period
+#print axioms Erdos1033Next.window_count
+#print axioms Erdos1033Next.Pattern.blocks
+#print axioms Erdos1033Next.Pattern.degree
+#print axioms Erdos1033Next.Pattern.edge_count
+#print axioms Erdos1033Next.Pattern.triangle_types
+#print axioms Erdos1033Next.Pattern.triangle
+#print axioms Erdos1033Next.Pattern.attain_abz
+#print axioms Erdos1033Next.Pattern.attain_alr
+#print axioms Erdos1033Next.Pattern.scale_order
+#print axioms Erdos1033Next.Pattern.scale_volume
+#print axioms Erdos1033Next.Pattern.scale_abz
+#print axioms Erdos1033Next.Pattern.scale_alr
+#print axioms Erdos1033Next.realization
+#print axioms Erdos1033Next.one_extra_edge
+#print axioms Erdos1033Next.compact
+#print axioms Erdos1033Next.quota
+#print axioms Erdos1033Next.total_mono
+#print axioms Erdos1033Next.trim
+#print axioms Erdos1033Next.max_on_fin
+#print axioms Erdos1033Next.total_scale
+#print axioms Erdos1033Next.mantel_quad
+#print axioms Erdos1033Next.has_triangle
+#print axioms Erdos1033Next.arithmetic
+#print axioms Erdos1033Next.padded
+#print axioms Erdos1033Next.sharp_multiples
+#print axioms Erdos1033Next.padding_margin
+#print axioms Erdos1033Next.all_large
+#print axioms Erdos1033Next.exactly_one_over
+#print axioms Erdos1033Next.below_threshold
+#print axioms Erdos1033Next.square_nn
+#print axioms Erdos1033Next.determinant_nonneg
+#print axioms Erdos1033Next.small_cancel
+#print axioms Erdos1033Next.small_square
+#print axioms Erdos1033Next.small_c_bounds
+#print axioms Erdos1033Next.small_H_upper
+#print axioms Erdos1033Next.small_U_lower
+#print axioms Erdos1033Next.small_interval
+#print axioms Erdos1033Next.small_interp
+#print axioms Erdos1033Next.small_side
+#print axioms Erdos1033Next.small_gap
+#print axioms Erdos1033Next.large_gap
+#print axioms Erdos1033Next.quad_floor
+#print axioms Erdos1033Next.boundary_gap
+#print axioms Erdos1033Next.cap_empty_z
+#print axioms Erdos1033Next.gap_nonneg
+#print axioms Erdos1033Next.family_lower
+#print axioms Erdos1033Next.no_abz
+#print axioms Erdos1033Next.no_alr
+#print axioms Erdos1033Next.realized_bound
+#print axioms Erdos1033Next.mul_difference
+#print axioms Erdos1033Next.trans_lt_le
+#print axioms Erdos1033Next.unscale
+#print axioms Erdos1033Next.clear_scale
+#print axioms Erdos1033Next.positive_x
+#print axioms Erdos1033Next.integer_lower
+#print axioms Erdos1033Next.pattern_attained
+#print axioms Erdos1033Next.pattern_lower
+#print axioms Erdos1033Next.family_floor
+#print axioms Erdos1033Next.upper_certificate
+#print axioms Erdos1033Next.family_interval
```

</details>
