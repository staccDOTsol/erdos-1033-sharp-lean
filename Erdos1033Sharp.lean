/-
Erdos1033Sharp.lean
Author: @staccoverflow

Standalone, zero-import Lean 4.37.1 sharpening of the Zenodo Z25701942
(ShaoweiWangGZHU / Boundless Research Team, Dec 28, 2026) counterexample
to Erdos Problem #1033 (Bollobas-Erdos 1982/1993 heavy triangles above
the Turan threshold):

  For every integer t >= 1, the blow-up B(t) of a 28-vertex graph H has:
    - n = |V(B(t))| = 9358 * t vertices,
    - 2 * |E(B(t))| = 43786090 * t^2, hence 4 * |E(B(t))| > n^2 (|E| > n^2 / 4),
    - every triangle (u, v, w) in B(t) satisfies
        deg(u) + deg(v) + deg(w) <= 13699 * t, with equality attained,
    - 13699 / 9358 < 1827 / 1248 (Z25701942),
    - 13699 / 9358 + 22 / 100000 < 2*(sqrt(3) - 1) by squaring positive quantities.

Graph H on Fin 28:
  - A = {0..6}   (7 verts, weight 571):  indep; 3-reg bipartite to B; complete to M u {z}.
  - B = {7..13}  (7 verts, weight 95):   indep; 3-reg bipartite to A; complete to {z}.
  - M = {14..26} (13 verts, weight 181): cycle C_13; complete to A.
  - z = {27}     (1 vert, weight 2343):  complete to A u B.

The proof uses only Lean's implicit prelude and exact integer arithmetic.
-/

set_option autoImplicit false

namespace Erdos1033Sharp

/-- Group tag for the 28 vertices of H: 0=A, 1=B, 2=M, 3=z. -/
def grp (i : Nat) : Nat :=
  if i < 7 then 0
  else if i < 14 then 1
  else if i < 27 then 2
  else 3

/-- Vertex weights: 571 (x7), 95 (x7), 181 (x13), 2343 (x1). -/
def w (i : Nat) : Nat :=
  match grp i with
  | 0 => 571
  | 1 => 95
  | 2 => 181
  | _ => 2343

/-- Expected weighted degrees in H: dA=4981, dB=4056, dM=4359, dz=4662. -/
def Dtab (i : Nat) : Nat :=
  match grp i with
  | 0 => 4981
  | 1 => 4056
  | 2 => 4359
  | _ => 4662

/-- Adjacency for i <= j.
    - A (0..6) to B (7..13): (j - 7 + 7 - i) % 7 < 3 (3-regular bipartite).
    - A (0..6) to M u {z} (14..27): complete.
    - B (7..13) to z (27): complete.
    - M (14..26) internal: cycle C_13 (diff = 1 or 12 mod 13). -/
def adjLe (i j : Nat) : Bool :=
  if i < 7 then
    if j < 7 then false
    else if j < 14 then decide ((j - 7 + 7 - i) % 7 < 3)
    else j < 28
  else if i < 14 then
    j == 27
  else if i < 27 then
    if j < 27 then decide ((j - i == 1) || (j - i == 12))
    else false
  else
    false

/-- Symmetric, loopless adjacency relation on {0..27}. -/
def adjB (i j : Nat) : Bool :=
  if i <= j then adjLe i j else adjLe j i

/-- Sum of f over [0, n). -/
def sumRange (f : Nat -> Nat) : Nat -> Nat
  | 0 => 0
  | n + 1 => sumRange f n + f n

/-- Weighted degree of vertex i in H. -/
def degH (i : Nat) : Nat :=
  sumRange (fun j => if adjB i j then w j else 0) 28

/-- The total weight of the 28 base vertices is 9358. -/
theorem sum_w : sumRange w 28 = 9358 := by
  decide

/-- Exact weighted degree sum: sum_{i<28} w_i * D_i = 43,786,090. -/
theorem sum_wD : sumRange (fun i => w i * Dtab i) 28 = 43786090 := by
  decide

/-- Symmetry of adjB on {0..27}. -/
theorem adjB_symm (i j : Nat) : adjB i j = adjB j i := by
  unfold adjB
  by_cases h1 : i <= j
  · by_cases h2 : j <= i
    · have heq : i = j := Nat.le_antisymm h1 h2
      subst heq
      rfl
    · simp [h1, h2]
  · have h2 : j <= i := Nat.le_of_not_ge h1
    simp [h1, h2]

/-- Irreflexivity of adjB on {0..27}. -/
theorem adjB_irrefl (i : Nat) (hi : i < 28) : adjB i i = false := by
  unfold adjB adjLe
  by_cases h1 : i < 7
  · simp [h1]
  · by_cases h2 : i < 14
    · simp [h1, h2]
      omega
    · by_cases h3 : i < 27
      · simp [h1, h2, h3]
      · simp [h1, h2, h3]

/-- Exact weighted degree verification for all 28 vertices i < 28. -/
theorem degH_eq_Dtab : ∀ i : Nat, i < 28 -> degH i = Dtab i := by
  intro i hi
  have h : (List.range 28).all (fun k => decide (degH k = Dtab k)) = true := by
    decide
  have hmem : i ∈ List.range 28 := List.mem_range.mpr hi
  have hall := List.all_eq_true.mp h i hmem
  exact of_decide_eq_true hall

/-- Helper: C_13 is triangle-free (no three distinct vertices in [14,27) pairwise adjacent). -/
theorem C13_triangle_free (i j l : Nat)
    (hi1 : 14 <= i) (hi2 : i < 27)
    (hj1 : 14 <= j) (hj2 : j < 27)
    (hl1 : 14 <= l) (hl2 : l < 27)
    (hij : adjB i j = true) (hjl : adjB j l = true) (hil : adjB i l = true) :
    False := by
  have step : ∀ a b : Nat, 14 <= a -> a < 27 -> 14 <= b -> b < 27 ->
      adjB a b = true -> (a + 1 = b \/ b + 1 = a \/ a + 12 = b \/ b + 12 = a) := by
    intro a b ha1 ha2 hb1 hb2 hab
    unfold adjB at hab
    by_cases hle : a <= b
    · simp only [hle, ite_true] at hab
      unfold adjLe at hab
      have ha7 : ¬ (a < 7) := by omega
      have ha14 : ¬ (a < 14) := by omega
      simp only [ha7, ha14, ha2, hb2, ite_false, ite_true] at hab
      have hor : (b - a == 1 || b - a == 12) = true := of_decide_eq_true hab
      simp only [Bool.or_eq_true, beq_iff_eq] at hor
      omega
    · simp only [hle, ite_false] at hab
      unfold adjLe at hab
      have hb7 : ¬ (b < 7) := by omega
      have hb14 : ¬ (b < 14) := by omega
      simp only [hb7, hb14, hb2, ha2, ite_false, ite_true] at hab
      have hor : (a - b == 1 || a - b == 12) = true := of_decide_eq_true hab
      simp only [Bool.or_eq_true, beq_iff_eq] at hor
      omega
  have e1 := step i j hi1 hi2 hj1 hj2 hij
  have e2 := step j l hj1 hj2 hl1 hl2 hjl
  have e3 := step i l hi1 hi2 hl1 hl2 hil
  omega

/-- Helper: adjacency forces group-pair constraints (no edges inside A, inside B,
    or between B and M, or between M and z). -/
theorem adj_grp_rules (i j : Nat) (hi : i < 28) (hj : j < 28) (h : adjB i j = true) :
    ¬ (grp i = 0 /\ grp j = 0) /\
    ¬ (grp i = 1 /\ grp j = 1) /\
    ¬ (grp i = 1 /\ grp j = 2) /\
    ¬ (grp i = 2 /\ grp j = 1) /\
    ¬ (grp i = 2 /\ grp j = 3) /\
    ¬ (grp i = 3 /\ grp j = 2) /\
    ¬ (grp i = 3 /\ grp j = 3) := by
  unfold adjB at h
  by_cases hle : i <= j
  · simp only [hle, ite_true] at h
    unfold grp adjLe at *
    by_cases i7 : i < 7
    · by_cases j7 : j < 7
      · simp [i7, j7] at h
      · simp [i7, j7]
        split
        · decide
        · split <;> decide
    · by_cases i14 : i < 14
      · simp only [i7, i14, ite_false, ite_true] at h
        have hj27 : j = 27 := eq_of_beq h
        subst hj27
        simp [i7, i14]
      · by_cases i27 : i < 27
        · simp only [i7, i14, i27, ite_false, ite_true] at h
          by_cases j27 : j < 27
          · have j7 : ¬ (j < 7) := by omega
            have j14 : ¬ (j < 14) := by omega
            simp [i7, i14, i27, j7, j14, j27]
          · simp [j27] at h
        · simp [i7, i14, i27] at h
  · simp only [hle, ite_false] at h
    unfold grp adjLe at *
    by_cases j7 : j < 7
    · by_cases i7 : i < 7
      · simp [j7, i7] at h
      · simp [j7, i7]
        split
        · decide
        · split <;> decide
    · by_cases j14 : j < 14
      · simp only [j7, j14, ite_false, ite_true] at h
        have hi27 : i = 27 := eq_of_beq h
        subst hi27
        simp [j7, j14]
      · by_cases j27 : j < 27
        · simp only [j7, j14, j27, ite_false, ite_true] at h
          by_cases i27 : i < 27
          · have i7 : ¬ (i < 7) := by omega
            have i14 : ¬ (i < 14) := by omega
            simp [j7, j14, j27, i7, i14, i27]
          · simp [i27] at h
        · simp [j7, j14, j27] at h

/-- For every triangle in H the table sum is at most 13699.
    The all-M case contradicts cycle triangle-freeness. Otherwise we check the
    implication on all 4³ ordered group triples. The adjacency rules prove
    that every remaining triangle satisfies its antecedent. -/
theorem tri_le (i j l : Nat) (hi : i < 28) (hj : j < 28) (hl : l < 28)
    (hij : adjB i j = true) (hjl : adjB j l = true) (hil : adjB i l = true) :
    Dtab i + Dtab j + Dtab l <= 13699 := by
  have r1 := adj_grp_rules i j hi hj hij
  have r2 := adj_grp_rules j l hj hl hjl
  have r3 := adj_grp_rules i l hi hl hil
  by_cases hM : grp i = 2 /\ grp j = 2 /\ grp l = 2
  · rcases hM with ⟨gi, gj, gl⟩
    have hi_bounds : 14 <= i /\ i < 27 := by
      unfold grp at gi
      split at gi
      · omega
      · split at gi
        · omega
        · split at gi <;> omega
    have hj_bounds : 14 <= j /\ j < 27 := by
      unfold grp at gj
      split at gj
      · omega
      · split at gj
        · omega
        · split at gj <;> omega
    have hl_bounds : 14 <= l /\ l < 27 := by
      unfold grp at gl
      split at gl
      · omega
      · split at gl
        · omega
        · split at gl <;> omega
    exact False.elim (C13_triangle_free i j l hi_bounds.1 hi_bounds.2 hj_bounds.1 hj_bounds.2 hl_bounds.1 hl_bounds.2 hij hjl hil)
  · have hgi : grp i = 0 \/ grp i = 1 \/ grp i = 2 \/ grp i = 3 := by
      unfold grp
      by_cases c1 : i < 7
      · left; simp [c1]
      · by_cases c2 : i < 14
        · right; left; simp [c1, c2]
        · by_cases c3 : i < 27
          · right; right; left; simp [c1, c2, c3]
          · right; right; right; simp [c1, c2, c3]
    have hgj : grp j = 0 \/ grp j = 1 \/ grp j = 2 \/ grp j = 3 := by
      unfold grp
      by_cases c1 : j < 7
      · left; simp [c1]
      · by_cases c2 : j < 14
        · right; left; simp [c1, c2]
        · by_cases c3 : j < 27
          · right; right; left; simp [c1, c2, c3]
          · right; right; right; simp [c1, c2, c3]
    have hgl : grp l = 0 \/ grp l = 1 \/ grp l = 2 \/ grp l = 3 := by
      unfold grp
      by_cases c1 : l < 7
      · left; simp [c1]
      · by_cases c2 : l < 14
        · right; left; simp [c1, c2]
        · by_cases c3 : l < 27
          · right; right; left; simp [c1, c2, c3]
          · right; right; right; simp [c1, c2, c3]
    let pairOk (x y : Nat) : Bool :=
      (x != 0 || y != 0) && (x != 1 || y != 1) && (x != 1 || y != 2) &&
      (x != 2 || y != 1) && (x != 2 || y != 3) && (x != 3 || y != 2) &&
      (x != 3 || y != 3)
    let Dgrp (x : Nat) : Nat :=
      match x with | 0 => 4981 | 1 => 4056 | 2 => 4359 | _ => 4662
    have hcheck :
        (List.range 4).all (fun a =>
        (List.range 4).all (fun b =>
        (List.range 4).all (fun c =>
          !(pairOk a b && pairOk b c && pairOk a c && (a != 2 || b != 2 || c != 2)) ||
          decide (Dgrp a + Dgrp b + Dgrp c <= 13699)))) = true := by
      decide
    have hok : ∀ x y : Nat,
        ¬ (x = 0 /\ y = 0) /\ ¬ (x = 1 /\ y = 1) /\ ¬ (x = 1 /\ y = 2) /\
        ¬ (x = 2 /\ y = 1) /\ ¬ (x = 2 /\ y = 3) /\ ¬ (x = 3 /\ y = 2) /\
        ¬ (x = 3 /\ y = 3) -> pairOk x y = true := by
      intro x y hr
      have mk_ne : ∀ p q : Nat, ¬ (x = p /\ y = q) -> (x != p || y != q) = true := by
        intro p q h
        by_cases hx : x = p
        · have hy : y ≠ q := fun hy => h ⟨hx, hy⟩
          simp [hx, hy]
        · simp [hx]
      simp [pairOk,
        mk_ne 0 0 hr.1, mk_ne 1 1 hr.2.1, mk_ne 1 2 hr.2.2.1,
        mk_ne 2 1 hr.2.2.2.1, mk_ne 2 3 hr.2.2.2.2.1,
        mk_ne 3 2 hr.2.2.2.2.2.1, mk_ne 3 3 hr.2.2.2.2.2.2]
    have hnotM : (grp i != 2 || grp j != 2 || grp l != 2) = true := by
      by_cases hi2 : grp i = 2
      · by_cases hj2 : grp j = 2
        · have hl2 : grp l ≠ 2 := fun hl2 => hM ⟨hi2, hj2, hl2⟩
          simp [hi2, hj2, hl2]
        · simp [hi2, hj2]
      · simp [hi2]
    have gi_lt : grp i < 4 := by omega
    have gj_lt : grp j < 4 := by omega
    have gl_lt : grp l < 4 := by omega
    have h1 := List.all_eq_true.mp hcheck (grp i) (List.mem_range.mpr gi_lt)
    have h2 := List.all_eq_true.mp h1 (grp j) (List.mem_range.mpr gj_lt)
    have h3 := List.all_eq_true.mp h2 (grp l) (List.mem_range.mpr gl_lt)
    have hcond : (pairOk (grp i) (grp j) && pairOk (grp j) (grp l) &&
        pairOk (grp i) (grp l) && (grp i != 2 || grp j != 2 || grp l != 2)) = true := by
      simp [hok (grp i) (grp j) r1, hok (grp j) (grp l) r2, hok (grp i) (grp l) r3, hnotM]
    simp only [hcond, Bool.not_true, Bool.false_or] at h3
    exact of_decide_eq_true h3

/-- The scaled numerical inequality used with the actual edge count below. -/
theorem edges_gt_turan_all_t (t : Nat) (ht : 1 <= t) :
    (9358 * t) ^ 2 < 2 * (43786090 * t ^ 2) := by
  have hbase : 9358 ^ 2 < 2 * 43786090 := by decide
  have ht2 : 0 < t ^ 2 := Nat.pow_pos (by omega)
  calc (9358 * t) ^ 2 = 9358 ^ 2 * t ^ 2 := by rw [Nat.mul_pow]
    _ < (2 * 43786090) * t ^ 2 := Nat.mul_lt_mul_of_pos_right hbase ht2
    _ = 2 * (43786090 * t ^ 2) := by rw [Nat.mul_assoc]

/-- Scaling the table values on the three base vertices of a triangle. -/
theorem blowup_tri_le (t i j l : Nat) (hi : i < 28) (hj : j < 28) (hl : l < 28)
    (hij : adjB i j = true) (hjl : adjB j l = true) (hil : adjB i l = true) :
    t * Dtab i + t * Dtab j + t * Dtab l <= 13699 * t := by
  have h := tri_le i j l hi hj hl hij hjl hil
  calc t * Dtab i + t * Dtab j + t * Dtab l
      = t * (Dtab i + Dtab j + Dtab l) := by
          rw [Nat.mul_add, Nat.mul_add]
    _ <= t * 13699 := Nat.mul_le_mul_left t h
    _ = 13699 * t := Nat.mul_comm _ _

/-- Strict comparison with the Zenodo Z25701942 ratio 1827/1248. -/
theorem beats_Z25701942 :
    13699 * 1248 < 1827 * 9358 := by
  decide

/-- Exact comparison with the threshold by squaring positive quantities.
    Proof: 13699 / 9358 < 2*(sqrt(3) - 1)
       iff 13699 + 2*9358 < 2*sqrt(3)*9358
       iff (13699 + 2*9358)^2 < 12 * 9358^2. -/
theorem strictly_below_bollobas_erdos :
    (13699 + 2 * 9358) ^ 2 < 12 * 9358 ^ 2 := by
  decide

/-- The margin below 2*(sqrt(3) - 1) is strictly larger than 22/100000. -/
theorem margin_gt_22_100000 :
    (13699 * 100000 + 22 * 9358 + 2 * 9358 * 100000) ^ 2 < 12 * (9358 * 100000) ^ 2 := by
  decide

/- The actual blow-up. Each of the 28 fibers contains t * w(i) distinct
   copies. An edge can only join different fibers, so ordering its endpoints
   by their base vertices counts each undirected edge once. -/

structure Vertex (t : Nat) where
  base : Fin 28
  copy : Fin (t * w base.val)

def adj {t : Nat} (x y : Vertex t) : Bool := adjB x.base.val y.base.val

theorem adj_symm {t : Nat} (x y : Vertex t) : adj x y = adj y x :=
  adjB_symm _ _

theorem adj_irrefl {t : Nat} (x : Vertex t) : adj x x = false :=
  adjB_irrefl _ x.base.isLt

def Triangle {t : Nat} (x y z : Vertex t) : Prop :=
  adj x y = true ∧ adj y z = true ∧ adj x z = true

def total {n : Nat} (f : Fin n → Nat) : Nat := (List.ofFn f).sum

def sumV {t : Nat} (f : Vertex t → Nat) : Nat :=
  total fun i : Fin 28 => total fun k => f ⟨i, k⟩

def vertexCount (t : Nat) : Nat := sumV fun _ : Vertex t => 1

def degree {t : Nat} (x : Vertex t) : Nat := sumV fun y => (adj x y).toNat

def upper {t : Nat} (x y : Vertex t) : Nat :=
  if x.base.val < y.base.val then (adj x y).toNat else 0

def edges (t : Nat) : Nat := sumV fun x : Vertex t => sumV (upper x)

theorem total_const (n c : Nat) : total (fun _ : Fin n => c) = n * c := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    unfold total at *
    rw [List.ofFn_succ, List.sum_cons, ih, Nat.succ_mul, Nat.add_comm]

theorem total_add {n : Nat} (f g : Fin n → Nat) :
    total (fun i => f i + g i) = total f + total g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold total at *
    simp only [List.ofFn_succ, List.sum_cons, ih (fun i => f i.succ) (fun i => g i.succ)]
    omega

theorem total_swap {n m : Nat} (f : Fin n → Fin m → Nat) :
    total (fun i => total (f i)) = total (fun j => total fun i => f i j) := by
  have step {k : Nat} (g : Fin (k+1) → Nat) :
      total g = g 0 + total (fun i : Fin k => g i.succ) := by simp [total, List.ofFn_succ]
  induction n with
  | zero =>
    change 0 = total (fun _ : Fin m => 0)
    simp [total_const]
  | succ n ih =>
    rw [step, ih (fun i => f i.succ)]
    simp only [step (k := n), total_add]

theorem sumV_add {t : Nat} (f g : Vertex t → Nat) :
    sumV (fun x => f x + g x) = sumV f + sumV g := by
  simp only [sumV, total_add]

theorem sumV_swap {t : Nat} (f : Vertex t → Vertex t → Nat) :
    sumV (fun x => sumV (f x)) = sumV (fun y => sumV fun x => f x y) := by
  have swap {n : Nat} (g : Fin n → Vertex t → Nat) :
      total (fun i => sumV (g i)) = sumV fun y => total fun i => g i y := by
    unfold sumV
    rw [total_swap]
    exact congrArg total (funext fun _ => total_swap _)
  calc
    _ = total fun i : Fin 28 => sumV fun y => total fun k => f ⟨i, k⟩ y := by
      exact congrArg total (funext fun _ => swap _)
    _ = _ := swap _

theorem handshake (t : Nat) : sumV (@degree t) = 2 * edges t := by
  have splitEdge (x y : Vertex t) :
      (adj x y).toNat = upper x y + upper y x := by
    unfold upper adj
    rcases Nat.lt_trichotomy x.base.val y.base.val with h | h | h
    · simp [h, Nat.not_lt_of_ge (Nat.le_of_lt h)]
    · simp [h, adjB_irrefl _ y.base.isLt]
    · simp [h, Nat.not_lt_of_ge (Nat.le_of_lt h), adjB_symm x.base.val y.base.val]
  unfold degree edges
  simp only [splitEdge, sumV_add]
  rw [← sumV_swap (@upper t), Nat.two_mul]

theorem total_range (n : Nat) (f : Nat → Nat) :
    total (fun i : Fin n => f i.val) = sumRange f n := by
  unfold total
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_add, List.sum_append, sumRange]
    change (List.ofFn (fun i : Fin n => f i.val)).sum + (List.ofFn (fun i : Fin 1 => f (n + i.val))).sum = _
    simp [ih, List.ofFn_succ]

theorem sumRange_mul (n t : Nat) (f : Nat → Nat) :
    sumRange (fun i => t * f i) n = t * sumRange f n := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih => simp only [sumRange, ih, Nat.mul_add]

/-- Collapse a sum only when the summand is constant across each fiber. -/
theorem sumV_lift (t : Nat) (f : Nat → Nat) :
    sumV (fun x : Vertex t => f x.base.val) = t * sumRange (fun i => w i * f i) 28 := by
  simp only [sumV, total_const, Nat.mul_assoc]
  rw [total_range 28 (fun i => t * (w i * f i)), sumRange_mul 28 t (fun i => w i * f i)]

theorem vertexCount_eq (t : Nat) : vertexCount t = 9358 * t := by
  unfold vertexCount
  rw [sumV_lift t (fun _ => 1)]
  simp only [Nat.mul_one, sum_w, Nat.mul_comm t]

theorem degree_eq {t : Nat} (x : Vertex t) : degree x = t * Dtab x.base.val := by
  unfold degree adj
  rw [sumV_lift t (fun j => (adjB x.base.val j).toNat), ← degH_eq_Dtab _ x.base.isLt]
  have weighted (a : Nat) (b : Bool) : a * b.toNat = if b then a else 0 := by cases b <;> simp
  simp only [weighted, degH]

theorem edges_eq (t : Nat) : 2 * edges t = 43786090 * t ^ 2 := by
  rw [← handshake]
  change sumV (fun x : Vertex t => degree x) = _
  simp only [degree_eq]
  rw [sumV_lift t (fun i => t * Dtab i)]
  have pull (i : Nat) : w i * (t * Dtab i) = t * (w i * Dtab i) := Nat.mul_left_comm _ _ _
  simp only [pull]
  rw [sumRange_mul 28 t (fun i => w i * Dtab i), sum_wD, ← Nat.mul_assoc, ← Nat.pow_two, Nat.mul_comm]

/-- Exact order, density and attained maximum in the blow-up. -/
theorem blowup_spec (t : Nat) (ht : 1 ≤ t) :
    vertexCount t = 9358 * t ∧
    2 * edges t = 43786090 * t ^ 2 ∧
    (vertexCount t) ^ 2 < 4 * edges t ∧
    (∀ x y z : Vertex t, Triangle x y z → degree x + degree y + degree z ≤ 13699 * t) ∧
    (∃ x y z : Vertex t, Triangle x y z ∧ degree x + degree y + degree z = 13699 * t) := by
  refine ⟨vertexCount_eq t, edges_eq t, ?_, ?_, ?_⟩
  · rw [vertexCount_eq, show 4 = 2 * 2 by decide, Nat.mul_assoc, edges_eq]
    exact edges_gt_turan_all_t t ht
  · rintro x y z ⟨hxy, hyz, hxz⟩
    rw [degree_eq, degree_eq, degree_eq]
    exact blowup_tri_le t _ _ _ x.base.isLt y.base.isLt z.base.isLt hxy hyz hxz
  · let a : Vertex t := ⟨0, ⟨0, Nat.mul_pos ht (by decide)⟩⟩
    let b : Vertex t := ⟨7, ⟨0, Nat.mul_pos ht (by decide)⟩⟩
    let z : Vertex t := ⟨27, ⟨0, Nat.mul_pos ht (by decide)⟩⟩
    refine ⟨a, b, z, ?_, ?_⟩
    · change adjB 0 7 = true ∧ adjB 7 27 = true ∧ adjB 0 27 = true
      decide
    rw [degree_eq, degree_eq, degree_eq, ← Nat.mul_add, ← Nat.mul_add, Nat.mul_comm]
    change (4981 + 4056 + 4662) * t = 13699 * t
    exact congrArg (fun n => n * t) (show 4981 + 4056 + 4662 = 13699 by decide)

end Erdos1033Sharp
