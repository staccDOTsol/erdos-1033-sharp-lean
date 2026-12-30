/-
Erdős #1033, second step. Standalone Lean 4.37.1.
The seven-part graph contains a K₄. The triangle cap is strictly below
1.463877226961325713927557956053212400040642.
Finite sums, cyclic windows, trimming, Mantel and the lower-bound
polynomials are adapted from Erdos1033Next.lean.
-/

set_option autoImplicit false
namespace Erdos1033NextV2

/- Finite sums and the handshaking identity. -/

def total {n : Nat} (f : Fin n → Nat) : Nat := (List.ofFn f).sum

theorem total_empty (f : Fin 0 → Nat) : total f = 0 := rfl

theorem total_step {n : Nat} (f : Fin (n+1) → Nat) :
    total f = f 0 + total (fun i : Fin n => f i.succ) := by
  simp [total, List.ofFn_succ]

theorem total_const (n c : Nat) : total (fun _ : Fin n => c) = n * c := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total_step, ih, Nat.succ_mul, Nat.add_comm]

theorem total_add {n : Nat} (f g : Fin n → Nat) :
    total (fun i => f i + g i) = total f + total g := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total_step, total_step f, total_step g, ih (fun i => f i.succ) (fun i => g i.succ)]
    omega

theorem total_swap {n m : Nat} (f : Fin n → Fin m → Nat) :
    total (fun i => total (f i)) = total (fun j => total (fun i => f i j)) := by
  induction n with
  | zero => simp only [total_empty, total_const, Nat.mul_zero]
  | succ n ih =>
    rw [total_step, ih (fun i => f i.succ)]
    simp only [total_step (n := n), total_add]

structure Graph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ i j, adj i j = adj j i
  loopless : ∀ i, adj i i = false

namespace Graph
variable {n : Nat} (G : Graph n)

def degree (i : Fin n) : Nat := total fun j => (G.adj i j).toNat

def upper (i j : Fin n) : Nat := if i < j then (G.adj i j).toNat else 0

def edges : Nat := total fun i => total (G.upper i)

def Triangle (i j l : Fin n) : Prop :=
  G.adj i j = true ∧ G.adj j l = true ∧ G.adj i l = true

theorem handshake : total G.degree = 2 * G.edges := by
  have splitEntry (i j : Fin n) :
      (G.adj i j).toNat = G.upper i j + G.upper j i := by
    unfold upper
    rcases Nat.lt_trichotomy i.val j.val with h | h | h
    · rw [ite_eq_left (show i < j from h), ite_eq_right (show ¬ j < i by omega), Nat.add_zero]
    · rw [Fin.ext h, G.loopless]; simp
    · rw [ite_eq_right (show ¬ i < j by omega), ite_eq_left (show j < i from h), Nat.zero_add, G.symm]
  unfold degree edges
  simp only [splitEntry, total_add]
  rw [← total_swap G.upper, Nat.two_mul]

end Graph

/- A cyclic window of width p in each k consecutive columns.
   Its row sum is independent of both the row and the column offset. -/

def block (len : Nat) (f : Nat → Nat) : Nat := total fun j : Fin len => f j.val

theorem block_add (a b : Nat) (f : Nat → Nat) :
    block (a + b) f = block a f + block b (fun j => f (a + j)) := by
  unfold block total
  rw [List.ofFn_add, List.sum_append]
  rfl

theorem block_congr {n : Nat} {f g : Nat → Nat} (h : ∀ j, j < n → f j = g j) :
    block n f = block n g := by
  exact congrArg total (funext fun j : Fin n => h j.val j.isLt)

theorem block_const (n c : Nat) : block n (fun _ => c) = n * c := total_const n c

def window (k p i : Nat) : Bool := decide (i % k < p)

theorem window_period (k p s : Nat) (hp : p ≤ k) :
    block k (fun j => (window k p (s+j)).toNat) = p := by
  induction s with
  | zero =>
    simp only [Nat.zero_add]
    have cut : k = p + (k-p) := by omega
    conv => lhs; arg 1; rw [cut]
    rw [block_add]
    have L : block p (fun j => (window k p j).toNat) = block p (fun _ => 1) := by
      apply block_congr
      intro j hj
      simp [window, Nat.mod_eq_of_lt (show j < k by omega), hj]
    have R : block (k-p) (fun j => (window k p (p+j)).toNat) =
        block (k-p) (fun _ => 0) := by
      apply block_congr
      intro j hj
      simp [window, Nat.mod_eq_of_lt (show p+j < k by omega)]
    rw [L, R, block_const, block_const]; simp
  | succ s ih =>
    let f := fun i => (window k p (s+i)).toNat
    have h := congrArg (fun n => block n f) (Nat.add_comm k 1)
    change block (k+1) f = block (1+k) f at h
    rw [block_add, block_add 1] at h
    have one (g : Nat → Nat) : block 1 g = g 0 := by simp [block, total, List.ofFn_succ]
    rw [one, one] at h
    simp only [f, Nat.add_zero, ih] at h
    have per : window k p (s+k) = window k p s := by simp [window, Nat.add_mod_right]
    simp only [per, ← Nat.add_assoc] at h
    omega

theorem window_count (k p a s : Nat) (hp : p ≤ k) :
    block (k*a) (fun j => (window k p (s+j)).toNat) = p*a := by
  induction a with
  | zero => simp [block, total]
  | succ a ih =>
    rw [Nat.mul_succ, block_add, ih, Nat.mul_succ]
    simp only [← Nat.add_assoc]
    rw [window_period _ _ _ hp]

/- The seven positive parts are L, R, U, V, A, B, Z in this order.
   I allows isolated vertices. Starting L at zero aligns the three
   middle windows on the first vertex of each of L, R, U. -/
namespace Seven

inductive Part where
  | L | R | U | V | A | B | Z | I

structure Params where
  k : Nat
  p : Nat
  h : Nat
  q : Nat
  a : Nat
  b : Nat
  m : Nat
  z : Nat
  pk : p ≤ k
  qh : 20*q ≤ h

namespace Params
open Part
variable (P : Params)

def l := P.h * (4*P.m)
def r := P.h * (5*P.m)
def u := P.h * (6*P.m)
def v := P.h * (3*P.m)
def x := P.k * P.a
def y := P.k * P.b
def mid := P.l + P.r + P.u + P.v
def order := P.mid + P.x + P.y + P.z

def part (i : Nat) : Part :=
  if i < P.l then L
  else if i < P.l + P.r then R
  else if i < P.l + P.r + P.u then U
  else if i < P.mid then V
  else if i < P.mid + P.x then A
  else if i < P.mid + P.x + P.y then B
  else if i < P.order then Z
  else I

def link (s : Nat) : Part → Part → Bool
  | A, B | B, A => window P.k P.p s
  | L, R | R, L => window P.h (18*P.q) s
  | L, U | U, L => window P.h (5*P.q) s
  | R, U | U, R => window P.h (8*P.q) s
  | U, V | V, U => window P.h (20*P.q) s
  | A, L | A, R | A, U | A, V | A, Z | B, Z
  | L, A | R, A | U, A | V, A | Z, A | Z, B => true
  | _, _ => false

def graph (pad : Nat) : Graph (P.order + pad) where
  adj i j := P.link (i.val + j.val) (P.part i.val) (P.part j.val)
  symm i j := by
    rw [Nat.add_comm i.val j.val]
    cases P.part i.val <;> cases P.part j.val <;> rfl
  loopless i := by cases P.part i.val <;> rfl

def deg : Part → Nat
  | A => P.mid + P.p*P.b + P.z
  | B => P.p*P.a + P.z
  | L | R | U | V => P.x + 120*(P.q*P.m)
  | Z => P.x + P.y
  | I => 0

theorem blocks (pad : Nat) (f : Nat → Part → Nat) :
    (total fun j : Fin (P.order + pad) => f j.val (P.part j.val)) =
      block P.l (fun j => f j L) +
      block P.r (fun j => f (P.l+j) R) +
      block P.u (fun j => f (P.l+P.r+j) U) +
      block P.v (fun j => f (P.l+P.r+P.u+j) V) +
      block P.x (fun j => f (P.mid+j) A) +
      block P.y (fun j => f (P.mid+P.x+j) B) +
      block P.z (fun j => f (P.mid+P.x+P.y+j) Z) +
      block pad (fun j => f (P.order+j) I) := by
  change block (P.order+pad) (fun i => f i (P.part i)) = _
  unfold order mid
  rw [block_add, block_add, block_add, block_add, block_add, block_add, block_add]
  have add {a b c d : Nat} (h : a = c) (g : b = d) : a+b = c+d := by rw [h, g]
  repeat' apply add
  all_goals apply block_congr; intro j hj
  all_goals
    unfold part order mid
    repeat' split
    all_goals first | rfl | omega

theorem degree (pad : Nat) (i : Fin (P.order+pad)) :
    (P.graph pad).degree i = P.deg (P.part i.val) := by
  change (total fun j : Fin (P.order+pad) =>
    (P.link (i.val+j.val) (P.part i.val) (P.part j.val)).toNat) = _
  rw [P.blocks pad (fun j t => (P.link (i.val+j) (P.part i.val) t).toNat)]
  have h20 := P.qh
  have h18 : 18*P.q ≤ P.h := by omega
  have h5 : 5*P.q ≤ P.h := by omega
  have h8 : 8*P.q ≤ P.h := by omega
  cases P.part i.val <;>
    simp only [link, deg, Bool.toNat_true, Bool.toNat_false, block_const,
      ← Nat.add_assoc, Nat.mul_zero, Nat.mul_one, Nat.zero_add, Nat.add_zero] <;>
    simp only [mid, l, r, u, v, x, y, window_count _ _ _ _ P.pk,
      window_count _ _ _ _ h18, window_count _ _ _ _ h5,
      window_count _ _ _ _ h8, window_count _ _ _ _ h20] <;> grind

def volume :=
  P.l * P.deg L + P.r * P.deg R + P.u * P.deg U + P.v * P.deg V +
  P.x * P.deg A + P.y * P.deg B + P.z * P.deg Z

theorem edge_count (pad : Nat) : 2 * (P.graph pad).edges = P.volume := by
  rw [← Graph.handshake]
  have hd : (P.graph pad).degree = fun i => P.deg (P.part i.val) := funext (P.degree pad)
  rw [hd, P.blocks pad (fun _ t => P.deg t)]
  simp only [block_const, volume, deg, Nat.mul_zero, Nat.add_zero]

def abz := P.deg A + P.deg B + P.deg Z
def amm := P.deg A + P.deg L + P.deg L
def mmm := P.deg L + P.deg L + P.deg L

theorem triangle_types (a b c : Part) (s t w : Nat)
    (hab : P.link s a b = true) (hbc : P.link t b c = true) (hac : P.link w a c = true) :
    let d := P.deg a + P.deg b + P.deg c
    d = P.abz ∨ d = P.amm ∨ d = P.mmm := by
  dsimp only [abz, amm, mmm]
  cases a <;> cases b <;> simp only [link, Bool.false_eq_true] at hab <;> try contradiction
  all_goals
    cases c <;> simp only [link, Bool.false_eq_true] at hbc hac <;> try contradiction
    all_goals simp [deg, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem triangle (pad : Nat) (i j k : Fin (P.order+pad)) (h : (P.graph pad).Triangle i j k) :
    let G := P.graph pad
    let d := G.degree i + G.degree j + G.degree k
    d = P.abz ∨ d = P.amm ∨ d = P.mmm := by
  dsimp only
  rw [P.degree, P.degree, P.degree]
  exact P.triangle_types _ _ _ (i.val+j.val) (j.val+k.val) (i.val+k.val) h.1 h.2.1 h.2.2

/-- The first vertices of A,L,R,U induce a complete graph on four vertices.
    Two faces witness amm and mmm. Their strict ordering in the chosen
    construction uses the additional inequality in realization. -/
theorem clique (pad : Nat) (hx : 0 < P.x) (hm : 0 < P.m) (hq : 0 < P.q) :
    let G := P.graph pad
    ∃ i j k w, G.Triangle i j k ∧ G.Triangle j k w ∧ G.adj i w = true ∧
      G.degree i + G.degree j + G.degree k = P.amm ∧
      G.degree j + G.degree k + G.degree w = P.mmm := by
  have hh : 0 < P.h := by have := P.qh; omega
  have hl : 0 < P.l := Nat.mul_pos hh (by omega)
  have hr : 0 < P.r := Nat.mul_pos hh (by omega)
  have hu : 0 < P.u := Nat.mul_pos hh (by omega)
  have ha : P.part P.mid = A := by
    unfold part order mid
    repeat' split
    all_goals first | rfl | omega
  have hL : P.part 0 = L := by simp [part, hl]
  have hR : P.part P.l = R := by simp [part, Nat.lt_add_of_pos_right hr]
  have hU : P.part (P.l+P.r) = U := by simp [part, Nat.lt_add_of_pos_right hu]
  refine ⟨⟨P.mid, by unfold order; omega⟩, ⟨0, by unfold order; omega⟩,
    ⟨P.l, by unfold order mid; omega⟩, ⟨P.l+P.r, by unfold order mid; omega⟩, ?_⟩
  simp only [degree]
  simp only [Graph.Triangle, graph, ha, hL, hR, hU, link, amm, mmm]
  simp [window, l, r, ← Nat.mul_add, Nat.mul_mod_right, hq, deg]

def scale (t : Nat) : Params :=
  { P with a := P.a*t, b := P.b*t, m := P.m*t, z := P.z*t }

theorem scale_order (t : Nat) : (P.scale t).order = P.order * t := by
  simp only [order, mid, l, r, u, v, x, y, scale, Nat.add_mul, Nat.mul_assoc]

theorem scale_degree (t : Nat) (i : Part) : (P.scale t).deg i = P.deg i * t := by
  cases i <;> simp only [deg, mid, l, r, u, v, x, y, scale, Nat.add_mul, Nat.mul_assoc, Nat.zero_mul]

theorem scale_volume (t : Nat) : (P.scale t).volume = P.volume * t^2 := by
  simp only [volume, scale_degree]
  simp only [l, r, u, v, x, y, scale]
  grind

end Params
end Seven

/-- An attained maximum and a strictly lighter face in the same K₄. -/
theorem realization (P : Seven.Params) (n e s f : Nat)
    (hn : P.order = n) (he : P.volume = 2*e)
    (h₁ : P.abz = s) (h₂ : P.amm = s) (h₃ : P.mmm = f) (h₄ : f < s)
    (hx : 0 < P.x) (hm : 0 < P.m) (hq : 0 < P.q)
    (t r : Nat) (ht : 0 < t) :
    ∃ G : Graph (n*t+r), G.edges = e*t^2 ∧
      (∃ i j k w, G.Triangle i j k ∧ G.Triangle j k w ∧ G.adj i w = true ∧
        G.degree i + G.degree j + G.degree k = s*t ∧
        G.degree j + G.degree k + G.degree w = f*t ∧ f*t < s*t) ∧
      ∀ i j k, G.Triangle i j k → G.degree i + G.degree j + G.degree k ≤ s*t := by
  rw [← hn, ← P.scale_order]
  have hxt : 0 < (P.scale t).x := by
    change 0 < P.k * (P.a*t)
    rw [← Nat.mul_assoc]
    exact Nat.mul_pos hx ht
  have hmt : 0 < (P.scale t).m := Nat.mul_pos hm ht
  have t₁ : (P.scale t).abz = s*t := by
    rw [← h₁]
    simp only [Seven.Params.abz, P.scale_degree, Nat.add_mul]
  have t₂ : (P.scale t).amm = s*t := by
    rw [← h₂]
    simp only [Seven.Params.amm, P.scale_degree, Nat.add_mul]
  have t₃ : (P.scale t).mmm = f*t := by
    rw [← h₃]
    simp only [Seven.Params.mmm, P.scale_degree, Nat.add_mul]
  have t₄ := Nat.mul_lt_mul_of_pos_right h₄ ht
  obtain ⟨i,j,k,w,h,g,adj,hs,hf⟩ := (P.scale t).clique r hxt hmt hq
  refine ⟨(P.scale t).graph r, ?_, ⟨i,j,k,w,h,g,adj,hs.trans t₂,hf.trans t₃,t₄⟩, ?_⟩
  · have H := (P.scale t).edge_count r
    rw [P.scale_volume, he, Nat.mul_assoc] at H
    omega
  · intro u v l huv
    rcases (P.scale t).triangle r u v l huv with d|d|d
    · rw [d,t₁]; exact Nat.le_refl _
    · rw [d,t₂]; exact Nat.le_refl _
    · rw [d,t₃]; exact Nat.le_of_lt t₄

section EdgeTrimming

private theorem quota {n : Nat} (f : Fin n → Nat) (e : Nat) (h : e ≤ total f) :
    ∃ g : Fin n → Nat, total g = e ∧ ∀ i, g i ≤ f i := by
  induction n generalizing e with
  | zero =>
    rw [total_empty] at h
    exact ⟨f, by rw [total_empty]; omega, fun _ => Nat.le_refl _⟩
  | succ n ih =>
    rw [total_step] at h
    let x := min e (f 0)
    obtain ⟨g, hg, hl⟩ := ih (fun i => f i.succ) (e-x) (by unfold x; omega)
    refine ⟨Fin.cases (motive := fun _ => Nat) x g, ?_, ?_⟩
    · rw [total_step]
      simp only [Fin.cases_zero, Fin.cases_succ, hg]
      unfold x
      omega
    · intro i
      cases i using Fin.cases
      · exact Nat.min_le_right _ _
      · exact hl _

private theorem total_mono {n : Nat} {f g : Fin n → Nat}
    (h : ∀ i, f i ≤ g i) : total f ≤ total g := by
  induction n with
  | zero => rw [total_empty, total_empty]; exact Nat.le_refl _
  | succ n ih =>
    rw [total_step, total_step g]
    exact Nat.add_le_add (h 0) (ih (fun i => h i.succ))

/-- Choose row counts first, then the entries within each row of the strict
    upper triangle. Reflecting the retained entries gives a spanning subgraph. -/
theorem trim {n : Nat} (G : Graph n) (e : Nat) (h : e ≤ G.edges) :
    ∃ H : Graph n, H.edges = e ∧ (∀ i, H.degree i ≤ G.degree i) ∧
      (∀ i j l, H.Triangle i j l → G.Triangle i j l) := by
  obtain ⟨r, hr, hl⟩ := quota (fun i => total (G.upper i)) e h
  obtain ⟨g, hg⟩ := Classical.axiomOfChoice (fun i => quota (G.upper i) (r i) (hl i))
  let H : Graph n := {
    adj := fun i j => G.adj i j && (g i j + g j i == 1)
    symm := fun i j => by rw [G.symm i j, Nat.add_comm]
    loopless := fun i => by simp [G.loopless]
  }
  have sub (i j : Fin n) : H.adj i j = true → G.adj i j = true :=
    fun h => by simp [H] at h; exact h.1
  refine ⟨H, ?_, ?_, ?_⟩
  · have he : H.upper = g := by
      funext i j
      have hij := (hg i).2 j
      have hji := (hg j).2 i
      unfold Graph.upper at *
      by_cases l : i < j
      · simp only [l, ite_true, (show ¬ j < i by omega), ite_false, Nat.le_zero] at hij hji ⊢
        simp only [H, hji, Nat.add_zero]
        cases ha : G.adj i j
        · simp [ha] at hij
          simp [hij]
        · simp [ha] at hij
          rcases (show g i j = 0 ∨ g i j = 1 by omega) with hj | hj <;> simp [hj]
      · simp [l] at hij ⊢
        exact hij.symm
    have eq : (fun i => total (g i)) = r := funext fun i => (hg i).1
    unfold Graph.edges
    rw [he, eq, hr]
  · intro i
    apply total_mono
    intro j
    cases h' : H.adj i j
    · exact Nat.zero_le _
    · rw [sub i j h']; exact Nat.le_refl _
  · exact fun i j l t => ⟨sub i j t.1, sub j l t.2.1, sub i l t.2.2⟩

end EdgeTrimming

section Mantel

private theorem max_on_fin {n : Nat} (f : Fin (n+1) → Nat) :
    ∃ i, ∀ j, f j ≤ f i := by
  induction n with
  | zero =>
    refine ⟨0, fun j => ?_⟩
    rw [show j = 0 by omega]
    exact Nat.le_refl _
  | succ n ih =>
    obtain ⟨i, hi⟩ := ih (fun j => f j.succ)
    rcases Nat.le_total (f 0) (f i.succ) with le | le
    · refine ⟨i.succ, fun j => ?_⟩
      cases j using Fin.cases
      · exact le
      · exact hi _
    · refine ⟨0, fun j => ?_⟩
      cases j using Fin.cases
      · exact Nat.le_refl _
      · exact Nat.le_trans (hi _) le

private theorem total_scale {n : Nat} (k : Nat) (f : Fin n → Nat) :
    (total fun i => k * f i) = k * total f := by
  induction n with
  | zero => simp [total_empty]
  | succ n ih =>
    rw [total_step, total_step f, Nat.mul_add, ih (fun i => f i.succ)]

private theorem mantel_quad (n d : Nat) : 4*(n*d) ≤ n^2 + 4*(d*d) := by
  have aux (a b : Nat) (h : a ≤ b) : 2*a*b ≤ a^2+b^2 := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h
    have eq : a^2+b^2 = 2*a*b+k^2 := by rw [hk]; grind
    omega
  rcases Nat.le_total n (2*d) with h | h
  · have := aux n (2*d) h
    grind
  · have := aux (2*d) n h
    grind

/-- Mantel's bound. A vertex of maximum degree d has d neighbors of
    degree at most n-d when no triangle exists. -/
theorem has_triangle {n : Nat} (G : Graph n) (h : n^2 < 4*G.edges) :
    ∃ i j l, G.Triangle i j l := by
  cases n with
  | zero => simp [Graph.edges, total_empty] at h
  | succ m =>
    apply Classical.byContradiction
    intro ht
    obtain ⟨i, hi⟩ := max_on_fin G.degree
    let d := G.degree i
    have pair (j : Fin (m+1)) (hij : G.adj i j = true) : d + G.degree j ≤ m+1 := by
      have disj (l : Fin (m+1)) : (G.adj i l).toNat + (G.adj j l).toNat ≤ 1 := by
        cases hil : G.adj i l <;> cases hjl : G.adj j l <;> try decide
        exact False.elim (ht ⟨i, j, l, hij, hjl, hil⟩)
      have t := total_mono disj
      rw [total_add, total_const, Nat.mul_one] at t
      exact t
    have point (j : Fin (m+1)) :
        G.degree j + 2*d*(G.adj i j).toNat ≤ d + (m+1)*(G.adj i j).toNat := by
      cases hij : G.adj i j
      · simpa using hi j
      · have := pair j hij
        simp
        omega
    have summed := total_mono point
    rw [total_add, total_add, total_scale, total_scale, total_const, G.handshake] at summed
    change 2*G.edges + 2*d*d ≤ (m+1)*d + (m+1)*d at summed
    rw [Nat.mul_assoc] at summed
    have := mantel_quad (m+1) d
    omega

end Mantel

def best : Seven.Params where
  k := 1000000000000000000000000000000000
  p := 435120572190101348140711114673179
  h := 14149303770873254565978162581072942364392400830613962707948837827
  q := 319472082567875037162827962763623099319046004198159043944311821
  a := 427278434635551752776307481893318
  b := 70943471327836171985770701584754
  m := 1
  z := 247090626160893493050314890062615037440936785048948671256920919118
  pk := by decide
  qh := by decide

def N : Nat := 1000000000000000000000000000000000000000000000000000000000000000004
def T : Nat := 1463877226961325713927557956053212400040641326645711606424713950010
def F : Nat := 1396845253631090271707540512274858315754856561511337255819952255560
def E : Nat := 250000000000000000000000000000000000000000000000000000000000007049279646993403384306419105024993400210329183751732160006987897204360
def excess : Nat := 28189118587973613537225676420099973600841316735006928640027951588817424
def cutoff : Nat := 1463877226961325713927557956053212400040642
def lower : Nat := 1463877226961325713927557956053212400040641326645711606424713

/-- Exact integer form of both strict comparisons and the positive edge surplus. -/
theorem arithmetic :
    4*E = N^2 + excess ∧ 0 < excess ∧ F < T ∧
    lower*N < 10^60*T ∧ 10^60*T < (lower+1)*N ∧
    10^42*T < cutoff*N := by decide

theorem padded (t r : Nat) (ht : 0 < t) :
    ∃ G : Graph (N*t+r), G.edges = E*t^2 ∧
      (∃ i j k w, G.Triangle i j k ∧ G.Triangle j k w ∧ G.adj i w = true ∧
        G.degree i + G.degree j + G.degree k = T*t ∧
        G.degree j + G.degree k + G.degree w = F*t ∧ F*t < T*t) ∧
      ∀ i j k, G.Triangle i j k → G.degree i + G.degree j + G.degree k ≤ T*t :=
  realization best N E T F (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) t r ht

/-- Exact graph counts, a K₄, and a sharp maximum at every positive scale. -/
theorem sharp_multiples (t : Nat) (ht : 0 < t) :
    ∃ G : Graph (N*t), 4*G.edges = (N*t)^2 + excess*t^2 ∧
      (N*t)^2 < 4*G.edges ∧
      (∃ i j k w, G.Triangle i j k ∧ G.Triangle j k w ∧ G.adj i w = true ∧
        G.degree i + G.degree j + G.degree k = T*t ∧
        G.degree j + G.degree k + G.degree w = F*t ∧ F*t < T*t) ∧
      ∀ i j k, G.Triangle i j k → G.degree i + G.degree j + G.degree k ≤ T*t ∧
        10^42*(G.degree i + G.degree j + G.degree k) < cutoff*(N*t) := by
  obtain ⟨G, h, tr, hall⟩ := padded t 0 ht
  have he : 4*G.edges = (N*t)^2 + excess*t^2 := by
    rw [h, ← Nat.mul_assoc, arithmetic.1, Nat.mul_pow, Nat.add_mul]
  refine ⟨G, he, ?_, tr, ?_⟩
  · rw [he]
    exact Nat.lt_add_of_pos_right (Nat.mul_pos arithmetic.2.1 (Nat.pow_pos ht))
  · intro i j k hijk
    have hs := hall i j k hijk
    refine ⟨hs, Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hs) ?_⟩
    rw [← Nat.mul_assoc, ← Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right arithmetic.2.2.2.2.2 ht

/-- Scaling far enough pays for fewer than N isolated vertices. -/
theorem padding_margin (t r : Nat) (ht : 11*10^61 ≤ t) (hr : r < N) :
    (N*t+r)^2 < 4*(E*t^2) := by
  have h1 : 1 ≤ t := Nat.le_trans (by decide) ht
  have h2 : 3*N^2 ≤ excess*t :=
    Nat.le_trans (by decide) (Nat.mul_le_mul_left excess ht)
  have h3 := Nat.mul_le_mul_left (N^2) (show 2*t+1 ≤ 3*t by omega)
  have h4 := Nat.mul_le_mul_right t h2
  calc
    (N*t+r)^2 < (N*t+N)^2 := by
      have hh := Nat.add_lt_add_left hr (N*t)
      rw [Nat.pow_two, Nat.pow_two]
      exact Nat.mul_lt_mul_of_lt_of_lt hh hh
    _ = N^2*t^2 + N^2*(2*t+1) := by grind
    _ ≤ N^2*t^2 + excess*t^2 := by
      apply Nat.add_le_add_left
      exact Nat.le_trans h3 (by rw [Nat.mul_left_comm, Nat.pow_two t]; grind)
    _ = 4*(E*t^2) := by rw [← Nat.add_mul, ← arithmetic.1, Nat.mul_assoc]

/-- A graph of each sufficiently large order, with a nonempty set of triangles. -/
theorem all_large (n : Nat) (hn : N*(11*10^61) ≤ n) :
    ∃ G : Graph n, n^2 < 4*G.edges ∧ (∃ i j l, G.Triangle i j l) ∧
      ∀ i j l, G.Triangle i j l → N*(G.degree i + G.degree j + G.degree l) ≤ T*n := by
  have hN : 0 < N := by decide
  have ht : 11*10^61 ≤ n/N := (Nat.le_div_iff_mul_le hN).mpr (by rw [Nat.mul_comm]; exact hn)
  have hr := Nat.mod_lt n hN
  generalize ht' : n/N = t at *
  generalize hr' : n%N = r at *
  have eq := Nat.div_add_mod n N
  rw [ht', hr'] at eq
  clear ht' hr' hn
  subst n
  obtain ⟨G, h, tr, all⟩ := padded t r (Nat.lt_of_lt_of_le (by decide) ht)
  obtain ⟨i,j,k,_,htk,_⟩ := tr
  refine ⟨G, h ▸ ?_, ⟨i,j,k,htk⟩, ?_⟩
  · exact padding_margin t r ht hr
  · intro i j l htri
    apply Nat.le_trans (Nat.mul_le_mul_left _ (all i j l htri))
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left T (Nat.le_add_right _ _)

/-- Even requiring exactly floor(n²/4)+1 edges gives the same upper bound. -/
theorem exactly_one_over (n : Nat) (hn : N*(11*10^61) ≤ n) :
    ∃ G : Graph n, G.edges = n^2/4+1 ∧ n^2 < 4*G.edges ∧
      (∃ i j l, G.Triangle i j l) ∧ ∀ i j l, G.Triangle i j l → N*(G.degree i + G.degree j + G.degree l) ≤ T*n := by
  obtain ⟨G, he, _, hall⟩ := all_large n hn
  obtain ⟨H, h, hd, hs⟩ := trim G (n^2/4+1) (by omega)
  have hgt : n^2 < 4*H.edges := by omega
  refine ⟨H, h, hgt, has_triangle H hgt, ?_⟩
  intro i j l htri
  exact Nat.le_trans (Nat.mul_le_mul_left N (Nat.add_le_add
    (Nat.add_le_add (hd i) (hd j)) (hd l))) (hall i j l (hs i j l htri))


/-- At every sufficiently large order even one edge over the threshold suffices. -/
theorem below_cutoff (n : Nat) (hn : N*(11*10^61) ≤ n) :
    ∃ G : Graph n, G.edges = n^2/4+1 ∧ n^2 < 4*G.edges ∧
      (∃ i j k, G.Triangle i j k) ∧ ∀ i j k, G.Triangle i j k →
        10^42*(G.degree i + G.degree j + G.degree k) < cutoff*n := by
  obtain ⟨G, e, gt, tr, h⟩ := exactly_one_over n hn
  refine ⟨G, e, gt, tr, ?_⟩
  intro i j k htri
  have hn' : 0 < n := Nat.lt_of_lt_of_le (by decide) hn
  apply Nat.lt_of_mul_lt_mul_left (a := N)
  rw [Nat.mul_left_comm, Nat.mul_left_comm N cutoff, ← Nat.mul_assoc cutoff]
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (h i j k htri))
  rw [← Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right arithmetic.2.2.2.2.2 hn'

/- A matching lower certificate for the pattern, up to 10^(-60).
   In this section p is the A–B density (not a window width), a, b,
   m, z are normalized part sizes, and r is the normalized internal
   degree of the middle part. The targets for ABZ and ALR, less 1,
   are z+p(a+b) and a-(1-p)b+2r respectively. -/

def c : Rat := 463877226961325713927557956053212400040641326645711606424713/1000000000000000000000000000000000000000000000000000000000000
def gap (p a b : Rat) : Rat :=
  (3+p)*a^2 + (1+p)^2*b^2 + (4-p+p^2)*a*b - (3+p*c)*a -
    (4*c+(1-p)*(1-2*c))*b + (1-c+c^2)

private theorem square_nn (x : Rat) : 0 ≤ x^2 := by
  rcases (Rat.le_total (a := 0) (b := x)) with h|h
  · have hh := Rat.mul_nonneg h h
    grind
  · have hi : 0 ≤ -x := by grind
    have hh := Rat.mul_nonneg hi hi
    grind

/-- The quartic is a positive quadratic times a square plus an affine remainder.
The center is a rational approximation of the interior minimum. Both the
quadratic and remainder have positive endpoint values, and the quadratic
exceeds its chord by exactly (p - 108/1000) * (1 - p). -/
theorem determinant_nonneg (p : Rat) (h : 108/1000 ≤ p) (h1 : p ≤ 1) :
    0 ≤ -4*(2-p)^2*c^2+(16-24*p-16*p^2)*c-4+8*p+7*p^2+2*p^3-p^4 := by
  let a : Rat := 43512057219010134814071111467317872660559106327985584290262746234007/100000000000000000000000000000000000000000000000000000000000000000000
  let A : Rat := 194874491965505259162655146812361823485489579507091260243964489237914349879574451454608491050777324039290906021609820789365416390171853/8920000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  let B : Rat := 785499836913309992941432581870306129234148419719497626838417384763149879574451454608491050777324039290906021609820789365416390171853/8920000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  let C : Rat := 583148397365554781627128683551785762130131933782285737042528168610043796248369993118548635693052481983163564353542899831226478351390609629159751170475811337713264642813524050485558636057068794233513968590291151203/89200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  let D : Rat := 583148397312104079891871047547844782629879030488646839208508547906376195201254071165221098192191507726729321292597151211827367930684535265391479952875811337713264642813524050485558636057068794233513968590291151203/89200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  have u : 0 ≤ p - 108/1000 := by grind
  have v : 0 ≤ 1-p := by grind
  have id : -4*(2-p)^2*c^2+(16-24*p-16*p^2)*c-4+8*p+7*p^2+2*p^3-p^4 =
      (p-a)^2 * ((p-108/1000)*(1-p) + A*(p-108/1000) + B*(1-p)) +
      C*(p-108/1000) + D*(1-p) := by
    unfold a A B C D c
    grind
  rw [id]
  exact Rat.add_nonneg (Rat.add_nonneg
    (Rat.mul_nonneg (square_nn (p-a))
      (Rat.add_nonneg (Rat.add_nonneg (Rat.mul_nonneg u v)
        (Rat.mul_nonneg (by unfold A; grind) u))
        (Rat.mul_nonneg (by unfold B; grind) v)))
    (Rat.mul_nonneg (by unfold C; grind) u))
    (Rat.mul_nonneg (by unfold D; grind) v)

private theorem small_cancel {x y : Rat} (hx : 0 < x) (h : 0 ≤ x*y) : 0 ≤ y := by
  apply Rat.le_of_mul_le_mul_left _ hx
  simpa using h

/- Completing the square in a leaves a quadratic in b with
   coefficients U, V, H. These identities apply on both intervals. -/
private def smallU (p : Rat) := 4*(3+p)*(1-c+c^2) - (3+p*c)^2
private def smallV (p : Rat) := 2*(4-p+p^2)*(3+p*c) - 4*(3+p)*(4*c+(1-p)*(1-2*c))
private def smallH (p : Rat) := -4+36*p+11*p^2+6*p^3-p^4
private def smallQ (p b : Rat) := smallU p + smallV p*b + smallH p*b^2
private def smallD (p a b : Rat) := 2*(3+p)*a+(4-p+p^2)*b-(3+p*c)

private theorem small_square (p a b : Rat) :
    4*(3+p)*gap p a b = (smallD p a b)^2 + smallQ p b := by
  unfold gap smallD smallQ smallU smallV smallH
  grind

/- For p ≤ 0.108 the residual quadratic can have negative leading
   coefficient. Restrict it to the feasible interval before bounding it. -/
private theorem small_c_bounds : 46/100 ≤ c ∧ c ≤ 464/1000 := by
  unfold c
  grind

private theorem small_H_upper (p : Rat) (hp : 0 ≤ p) (hp' : p ≤ 108/1000) :
    smallH p ≤ 4/100 := by
  have h := Rat.mul_le_mul_of_nonneg_left hp' hp
  have h' := Rat.mul_le_mul_of_nonneg_left h hp
  have h'' := Rat.mul_nonneg (Rat.mul_nonneg hp hp) (Rat.mul_nonneg hp hp)
  unfold smallH
  grind

private theorem small_U_lower (p : Rat) (hp : 0 ≤ p) (hp' : p ≤ 108/1000) :
    1/100 ≤ smallU p := by
  have ⟨cl,cu⟩ := small_c_bounds
  have c2 : 0 ≤ c := by grind
  have h := Rat.mul_le_mul_of_nonneg_left cu c2
  have h' := Rat.mul_le_mul_of_nonneg_left hp' (square_nn c)
  have hl := square_nn (c - 46/100)
  have hv : 0 ≤ 4-10*c+4*c^2-p*c^2 := by grind
  have hvp := Rat.mul_nonneg hp hv
  have hs := square_nn (464/1000-c)
  have he : smallU p = 3*(1-2*c)^2+p*(4-10*c+4*c^2-p*c^2) := by
    unfold smallU
    grind
  grind

private theorem small_interval (p S : Rat) (hp : 0 ≤ p) (hp' : p ≤ 108/1000)
    (hS : (1-p)*S = 1-c) :
    0 < 2*(3+p)*S-(3+p*c) ∧
    2*(2*(3+p)*S-(3+p*c)) ≤ 2*(3+p)-(4-p+p^2) := by
  have ⟨cl,cu⟩ := small_c_bounds
  have hpos : 0 < 1-p := by grind
  have hs : 53/100 ≤ S := by
    apply Rat.le_of_mul_le_mul_left _ hpos
    grind
  have ht : S ≤ 61/100 := by
    apply Rat.le_of_mul_le_mul_left _ hpos
    grind
  have h1 := Rat.mul_le_mul_of_nonneg_left ht hp
  have h2 := Rat.mul_le_mul_of_nonneg_left hs hp
  have h3 := Rat.mul_le_mul_of_nonneg_left cu hp
  have h4 := Rat.mul_le_mul_of_nonneg_left cl hp
  have h5 := Rat.mul_le_mul_of_nonneg_left hp' hp
  grind

/-- Interpolate the residual quadratic from its value on the line of saturation. -/
private theorem small_interp (p B b : Rat) (hp : 0 ≤ p) (hp' : p ≤ 108/1000)
    (hB : 0 < B) (hB' : B ≤ 1/2) (hb : 0 ≤ b) (hb' : b ≤ B)
    (hq : 0 ≤ smallQ p B) : 0 ≤ smallQ p b := by
  have hbb := Rat.mul_le_mul_of_nonneg_left hB' hb
  have h1 := Rat.mul_le_mul_of_nonneg_right (small_H_upper p hp hp')
      (Rat.mul_nonneg hb (Rat.le_of_lt hB))
  have h2 := small_U_lower p hp hp'
  have ht : 0 ≤ smallU p - smallH p*(b*B) := by grind
  have h3 := Rat.mul_nonneg (show 0 ≤ B-b by grind) ht
  have h4 := Rat.mul_nonneg hb hq
  apply small_cancel hB
  have eq : B * smallQ p b =
      b * smallQ p B + (B-b)*(smallU p - smallH p*(b*B)) := by
    unfold smallQ
    grind
  rw [eq]
  exact Rat.add_nonneg h4 h3

private theorem small_side (p S a b B : Rat) (hp : 0 ≤ p)
    (hS : a+b ≤ S) (hB : smallD p (S-B) B = 0)
    (hD : 0 < 2*(3+p)-(4-p+p^2)) (hb' : B ≤ b)
    (hg : 0 ≤ gap p (S-b) b) : 0 ≤ gap p a b := by
  have hpos : 0 < 4*(3+p) := by grind
  have h1 := Rat.mul_le_mul_of_nonneg_left hb' (Rat.le_of_lt hD)
  have h2 := Rat.mul_le_mul_of_nonneg_left (show a ≤ S-b by grind)
    (show 0 ≤ 2*(3+p) by grind)
  have h3 : smallD p a b ≤ smallD p (S-b) b ∧ smallD p (S-b) b ≤ 0 := by
    unfold smallD at *
    grind
  have h4 := Rat.mul_nonneg
    (show 0 ≤ smallD p (S-b) b - smallD p a b by grind)
    (show 0 ≤ -smallD p (S-b) b - smallD p a b by grind)
  have h5 := Rat.mul_nonneg (Rat.le_of_lt hpos) hg
  apply small_cancel hpos
  rw [small_square] at h5 ⊢
  grind

/-- For small cross density, the minimum is controlled by the boundary and
    the residual quadratic obtained by completing the square in a. -/
theorem small_gap (p a b : Rat) (hp : 0 ≤ p) (hp' : p ≤ 108/1000)
    (hb : 0 ≤ b) (hs : (1-p)*(a+b) ≤ 1-c)
    (boundary : ∀ x y : Rat, (1-p)*(x+y) = 1-c → 0 ≤ gap p x y) : 0 ≤ gap p a b := by
  let S := (1-c)/(1-p)
  have ht : 0 < 1-p := by grind
  have hS : (1-p)*S = 1-c := by
    rw [Rat.mul_comm]
    exact Rat.div_mul_cancel (Rat.ne_of_gt ht)
  have hsb : a+b ≤ S := by
    apply Rat.le_of_mul_le_mul_left _ ht
    rw [hS]
    exact hs
  obtain ⟨hlo,hhi⟩ := small_interval p S hp hp' hS
  let D := 2*(3+p)-(4-p+p^2)
  let B := (2*(3+p)*S-(3+p*c))/D
  have hD : 0 < D := by unfold D; grind
  have hB : B*D = 2*(3+p)*S-(3+p*c) := Rat.div_mul_cancel (Rat.ne_of_gt hD)
  have hB0 : 0 < B := by
    apply Rat.lt_of_mul_lt_mul_right _ (Rat.le_of_lt hD)
    rw [Rat.zero_mul, hB]
    exact hlo
  have hB1 : B ≤ 1/2 := by
    apply Rat.le_of_mul_le_mul_right _ hD
    unfold D at *
    grind
  have hB2 : smallD p (S-B) B = 0 := by
    unfold smallD
    unfold D at hB
    grind
  have hbound : ∀ y : Rat, 0 ≤ gap p (S-y) y := by
    intro y
    apply boundary
    grind
  cases (Rat.le_total : b ≤ B ∨ B ≤ b) with
  | inl h =>
    have hpos : 0 < 4*(3+p) := by grind
    have hq : 0 ≤ smallQ p B := by
      have hq' := Rat.mul_nonneg (Rat.le_of_lt hpos) (hbound B)
      rw [small_square, hB2] at hq'
      grind
    apply small_cancel hpos
    rw [small_square]
    exact Rat.add_nonneg (square_nn _) (small_interp p B b hp hp' hB0 hB1 hb h hq)
  | inr h => exact small_side p S a b B hp hsb hB2 hD h (hbound b)

/-- When the determinant is positive, complete the two squares in a and b.
    The remaining term is the quartic checked by determinant_nonneg. -/
theorem large_gap (p a b : Rat) (hp : 108/1000 ≤ p) (hp' : p ≤ 1) :
    0 ≤ gap p a b := by
  have h0 : 0 ≤ p := by grind
  have h1 := Rat.mul_le_mul_of_nonneg_left hp h0
  have h2 := Rat.mul_le_mul_of_nonneg_left hp' (Rat.pow_nonneg (n := 3) h0)
  have h3 := Rat.pow_nonneg (n := 3) h0
  have hH : 0 < smallH p := by unfold smallH; grind
  have hA : 0 < 4*(3+p) := by grind
  have hh : 4*smallH p*smallU p - (smallV p)^2 =
      16*(3+p)*(-4*(2-p)^2*c^2+(16-24*p-16*p^2)*c-4+8*p+7*p^2+2*p^3-p^4) := by
    unfold smallH smallU smallV
    grind
  have hq : 0 ≤ smallQ p b := by
    apply small_cancel (show 0 < 4*smallH p by grind)
    have id : 4*smallH p*smallQ p b =
        (2*smallH p*b+smallV p)^2 + (4*smallH p*smallU p - (smallV p)^2) := by
      unfold smallQ
      grind
    rw [id, hh]
    exact Rat.add_nonneg (square_nn _) (Rat.mul_nonneg (by grind) (determinant_nonneg p hp hp'))
  apply small_cancel hA
  rw [small_square]
  exact Rat.add_nonneg (square_nn _) hq

private theorem quad_floor (x : Rat) : 0 ≤ 3*x^2 - (3+c)*x + 1 := by
  have hc : 0 ≤ 12 - (3+c)^2 := by decide +kernel
  have hs := square_nn (6*x - (3+c))
  have he : 12*(3*x^2 - (3+c)*x + 1) = (6*x - (3+c))^2 + (12 - (3+c)^2) := by grind
  grind

theorem boundary_gap (p x y : Rat) (hp : 0 ≤ p) (_hp' : p ≤ 1)
    (h : (1-p)*(x+y) = 1-c) : 0 ≤ gap p x y := by
  have hi : gap p x y = (3*(x+y)^2 - (3+c)*(x+y) + 1) + p*(x-y)^2 +
      ((1-p)*(x+y) - (1-c))*(c - (2+p)*y) := by unfold gap; grind
  rw [hi, h, Rat.sub_self, Rat.zero_mul, Rat.add_zero]
  exact Rat.add_nonneg (quad_floor (x+y)) (Rat.mul_nonneg hp (square_nn _))

/-- Moving all of Z into the middle while preserving the ALR cap. -/
private theorem cap_empty_z (p a b : Rat) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ c-a+(1-p)*b) :
    0 ≤ 1 - 4*(a*(1-a)-(1-p)*a*b) - (1-a-b)*(c-a+(1-p)*b) := by
  have hu : 0 ≤ 1-p := by grind
  by_cases h : 1 ≤ 5*a
  · have hd := Rat.add_nonneg (Rat.mul_nonneg hu (show 0 ≤ 5*a-1 from by grind)) hr
    have hq := quad_floor (1-a)
    have he : 1 - 4*(a*(1-a)-(1-p)*a*b) - (1-a-b)*(c-a+(1-p)*b) =
        (3*(1-a)^2 - (3+c)*(1-a) + 1) + b*((1-p)*(5*a-1) + (c-a+(1-p)*b)) := by grind
    rw [he]
    exact Rat.add_nonneg hq (Rat.mul_nonneg hb hd)
  · have hc : 0 ≤ 2-4*c ∧ 1 ≤ 5*c := by decide +kernel
    have h1 := Rat.mul_nonneg hc.1 (show 0 ≤ 1-a from by grind)
    have h2 := Rat.mul_nonneg (show 0 ≤ 1-5*a from by grind) (show 0 ≤ 1+5*a from by grind)
    have h3 := square_nn a
    have h4 := Rat.mul_nonneg hp (square_nn (1-5*a))
    have h5 := Rat.mul_nonneg hu (square_nn (2*b+5*a-1))
    have h6 := Rat.mul_nonneg hb (show 0 ≤ c-a from by grind)
    have he : 4*(1 - 4*(a*(1-a)-(1-p)*a*b) - (1-a-b)*(c-a+(1-p)*b)) =
        (2-4*c)*(1-a) + (1-5*a)*(1+5*a) + 12*a^2 + p*(1-5*a)^2 +
        (1-p)*(2*b+5*a-1)^2 + 4*(b*(c-a)) := by grind
    grind

theorem gap_nonneg (p a b : Rat) (hp : 0 ≤ p) (hp' : p ≤ 1) (hb : 0 ≤ b)
    (hs : (1-p)*(a+b) ≤ 1-c) : 0 ≤ gap p a b := by
  cases (Rat.le_total : p ≤ 108/1000 ∨ 108/1000 ≤ p) with
  | inl h => exact small_gap p a b hp h hb hs (fun x y => boundary_gap p x y hp hp')
  | inr h => exact large_gap p a b h hp'

/-- A degree-sum cap on both triangle types forces the density down to the
    Turán threshold or below. Eliminate r, then optimize linearly in z. -/
theorem family_lower (p a b m z r : Rat) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : 0 ≤ m) (hz : 0 ≤ z)
    (sum : a+b+m+z=1) (hE : 1 < 4*(a*(1-a)-(1-p)*a*b+b*z)+2*m*r) :
    c < max (z+p*(a+b)) (a-(1-p)*b+2*r) := by
  apply Rat.not_le.mp
  intro h
  have hZ : 0 ≤ c-p*(a+b)-z := by grind
  have hR : 0 ≤ c-a+(1-p)*b-2*r := by grind
  have hr := Rat.mul_nonneg hm hR
  by_cases hB : 4*b ≤ c-a+(1-p)*b
  · have hq := cap_empty_z p a b hp hp' ha hb (by grind)
    have hz' := Rat.mul_nonneg hz (Rat.le_iff_sub_nonneg _ _ |>.mp hB)
    have he : 1 - (4*(a*(1-a)-(1-p)*a*b+b*z)+2*m*r) =
        (1 - 4*(a*(1-a)-(1-p)*a*b) - (1-a-b)*(c-a+(1-p)*b)) +
        z*(c-a+(1-p)*b-4*b) + m*(c-a+(1-p)*b-2*r) := by grind
    grind
  · have hT : 0 ≤ 4*b-(c-a+(1-p)*b) := by grind
    by_cases hD : (1-p)*(a+b) ≤ 1-c
    · have hg := gap_nonneg p a b hp hp' hb hD
      have hz' := Rat.mul_nonneg hZ hT
      have he : 1 - (4*(a*(1-a)-(1-p)*a*b+b*z)+2*m*r) =
          gap p a b + (c-p*(a+b)-z)*(4*b-(c-a+(1-p)*b)) +
          m*(c-a+(1-p)*b-2*r) := by unfold gap; grind
      grind
    · have hq := quad_floor (a+b)
      have hs := Rat.mul_nonneg hp (square_nn (a-b))
      have hd := Rat.mul_nonneg (show 0 ≤ (1-p)*(a+b)-(1-c) from by grind) (Rat.add_nonneg ha hb)
      have ht := Rat.mul_nonneg hm hT
      have he : 1 - (4*(a*(1-a)-(1-p)*a*b+b*z)+2*m*r) =
          (3*(a+b)^2 - (3+c)*(a+b) + 1) + p*(a-b)^2 +
          ((1-p)*(a+b)-(1-c))*(a+b) + m*(4*b-(c-a+(1-p)*b)) +
          m*(c-a+(1-p)*b-2*r) := by grind
      grind

/-- If no ABZ triangle exists, only the ALR constraint is needed. -/
private theorem no_abz (p a b m z r : Rat) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : 0 ≤ m) (hz : 0 ≤ z) (hr : 0 ≤ r)
    (sum : a+b+m+z=1) (hE : 1 < 4*(a*(1-a)-(1-p)*a*b+b*z)+2*m*r)
    (absent : p=0 ∨ b=0 ∨ z=0) : c < a-(1-p)*b+2*r := by
  apply Rat.not_le.mp
  intro h
  have hR : 0 ≤ c-a+(1-p)*b-2*r := by grind
  have hq := cap_empty_z p a b hp hp' ha hb (by grind)
  have hm' := Rat.mul_nonneg hm hR
  have he : 1 - (4*(a*(1-a)-(1-p)*a*b+b*z)+2*m*r) =
      (1 - 4*(a*(1-a)-(1-p)*a*b) - (1-a-b)*(c-a+(1-p)*b)) +
      z*(c-a+(1-p)*b-4*b) + m*(c-a+(1-p)*b-2*r) := by grind
  by_cases hB : 4*b ≤ c-a+(1-p)*b
  · have hz' := Rat.mul_nonneg hz (Rat.le_iff_sub_nonneg _ _ |>.mp hB)
    grind
  · have hs := square_nn (2*(a+b)-1)
    have ht := Rat.mul_nonneg hm (show 0 ≤ 4*b-2*r from by grind)
    have hi : 1 - (4*(a*(1-a)-(1-p)*a*b+b*z)+2*m*r) =
        (2*(a+b)-1)^2 - 4*p*a*b + m*(4*b-2*r) := by grind
    by_cases hZ : z=0
    · rw [hZ, Rat.zero_mul] at he
      rw [hZ] at hE
      grind
    · have hs0 : 4*p*a*b=0 := by grind
      grind

/-- If no ALR triangle exists, only the ABZ constraint is needed. -/
private theorem no_alr (p a b m z : Rat) (hp : 0 ≤ p)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : 0 ≤ m)
    (sum : a+b+m+z=1) (hE : 1 < 4*(a*(1-a)-(1-p)*a*b+b*z)) :
    c < z+p*(a+b) := by
  apply Rat.not_le.mp
  intro h
  have hd : 0 ≤ m-(1-c-(1-p)*(a+b)) := by grind
  have h1 := Rat.mul_nonneg hb hd
  have h2 := Rat.mul_nonneg hp (square_nn b)
  by_cases hs : a+b ≤ 1-c
  · have h3 := Rat.mul_nonneg hb (show 0 ≤ 1-c-(a+b) from by grind)
    have h4 := square_nn (2*(a+b)-1)
    have hi : 1 - 4*(a*(1-a)-(1-p)*a*b+b*z) =
        (2*(a+b)-1)^2 + 4*(b*(m-(1-c-(1-p)*(a+b)))) + 4*(p*b^2) + 4*(b*(1-c-(a+b))) := by grind
    grind
  · have h3 := quad_floor (a+b)
    have h4 := Rat.mul_nonneg hp (square_nn (a-b))
    by_cases ht : 3*b ≤ a
    · have h6 := Rat.mul_nonneg (show 0 ≤ a+b-(1-c) from by grind) (show 0 ≤ a-3*b from by grind)
      have hi : 1 - 4*(a*(1-a)-(1-p)*a*b+b*z) =
          (3*(a+b)^2-(3+c)*(a+b)+1) + 4*(b*(m-(1-c-(1-p)*(a+b)))) +
          4*(p*b^2) + (a+b-(1-c))*(a-3*b) := by grind
      grind
    · have h6 := Rat.mul_nonneg hm (show 0 ≤ 3*b-a from by grind)
      have h7 := Rat.mul_nonneg hd (Rat.add_nonneg ha hb)
      have hi : 1 - 4*(a*(1-a)-(1-p)*a*b+b*z) =
          (3*(a+b)^2-(3+c)*(a+b)+1) + p*(a-b)^2 +
          m*(3*b-a) + (m-(1-c-(1-p)*(a+b)))*(a+b) := by grind
      grind

private theorem realized_bound (p a b m z r : Rat) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : 0 ≤ m) (hz : 0 ≤ z) (hr : 0 ≤ r)
    (sum : a+b+m+z=1) (hE : 1 < 4*(a*(1-a)-(1-p)*a*b+b*z)+2*m*r)
    (h : c < max (z+p*(a+b)) (a-(1-p)*b+2*r)) :
    (0 < p ∧ 0 < b ∧ 0 < z ∧ c < z+p*(a+b)) ∨ (0 < r ∧ c < a-(1-p)*b+2*r) := by
  by_cases hR : r=0
  · rw [hR, Rat.mul_zero, Rat.add_zero] at hE
    have h1 : 0 < p ∧ 0 < b := by
      have h2 := square_nn (2*(a+b)-1)
      have h3 := Rat.mul_nonneg hb hm
      have hi : 1 - 4*(a*(1-a)-(1-p)*a*b+b*z) =
          (2*(a+b)-1)^2 - 4*p*a*b + 4*(b*m) := by grind
      have h4 : 0 < 4*p*a*b := by grind
      have h5 : 4*p*a*b ≠ 0 := Rat.ne_of_gt h4
      grind
    have hZ : 0 < z := by
      have h2 := square_nn (2*a-1)
      have h3 := Rat.mul_nonneg (Rat.mul_nonneg (show 0 ≤ 1-p from by grind) ha) hb
      have hi : 1 - 4*(a*(1-a)-(1-p)*a*b+b*z) =
          (2*a-1)^2 + 4*((1-p)*a*b) - 4*b*z := by grind
      have h4 : 0 < 4*b*z := by grind
      have h5 : 4*b*z ≠ 0 := Rat.ne_of_gt h4
      grind
    exact Or.inl ⟨h1.1, h1.2, hZ, no_alr p a b m z hp ha hb hm sum hE⟩
  · by_cases hA : p=0 ∨ b=0 ∨ z=0
    · exact Or.inr ⟨by grind, no_abz p a b m z r hp hp' ha hb hm hz hr sum hE hA⟩
    · grind

namespace Charge

/- Rational sums over the weighted types outside the independent part. -/
def sum {n : Nat} (f : Fin n → Rat) : Rat := (List.ofFn f).sum

variable {n : Nat}

theorem sum_zero (n : Nat) : sum (fun _ : Fin n => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold sum at *
    simp [List.ofFn_succ, ih, Rat.zero_add]

theorem sum_succ (f : Fin (n+1) → Rat) :
    sum f = f 0 + sum (fun i : Fin n => f i.succ) := by
  simp [sum, List.ofFn_succ]

theorem sum_mono {f g : Fin n → Rat} (h : ∀ i, f i ≤ g i) : sum f ≤ sum g := by
  induction n with
  | zero => exact Rat.le_refl
  | succ n ih =>
    rw [sum_succ, sum_succ g]
    have h₁ := h 0
    have h₂ := ih (f := fun i => f i.succ) (g := fun i => g i.succ) (fun i => h i.succ)
    grind

theorem sum_add (f g : Fin n → Rat) :
    sum (fun i => f i + g i) = sum f + sum g := by
  induction n with
  | zero => simp only [sum, List.ofFn_zero, List.sum_nil]; grind
  | succ n ih =>
    rw [sum_succ, sum_succ f, sum_succ g, ih (fun i => f i.succ) (fun i => g i.succ)]
    grind

theorem sum_sub (f g : Fin n → Rat) :
    sum (fun i => f i - g i) = sum f - sum g := by
  induction n with
  | zero => simp only [sum, List.ofFn_zero, List.sum_nil]; grind
  | succ n ih =>
    rw [sum_succ, sum_succ f, sum_succ g, ih (fun i => f i.succ) (fun i => g i.succ)]
    grind

theorem sum_mul (c : Rat) (f : Fin n → Rat) :
    sum (fun i => c * f i) = c * sum f := by
  induction n with
  | zero => exact (Rat.mul_zero c).symm
  | succ n ih =>
    rw [sum_succ, sum_succ f, ih (fun i => f i.succ), Rat.mul_add]

theorem sum_mul_right (f : Fin n → Rat) (c : Rat) :
    sum (fun i => f i * c) = sum f * c := by
  simp only [Rat.mul_comm _ c, sum_mul]

theorem sum_swap {m : Nat} (f : Fin n → Fin m → Rat) :
    sum (fun i => sum (f i)) = sum (fun j => sum (fun i => f i j)) := by
  induction n with
  | zero => exact (sum_zero m).symm
  | succ n ih =>
    rw [sum_succ, ih (fun i => f i.succ)]
    simp only [sum_succ (n := n), sum_add]

structure Kernel (n : Nat) where
  w : Fin n → Rat
  x : Fin n → Rat
  d : Fin n → Fin n → Rat
  hw : ∀ i, 0 ≤ w i
  hx : ∀ i, 0 ≤ x i
  hd : ∀ i j, 0 ≤ d i j
  hd1 : ∀ i j, d i j ≤ 1
  symm : ∀ i j, d i j = d j i

namespace Kernel
variable (G : Kernel n)

def t (i : Fin n) := sum fun j => G.d i j * G.w j
def X := sum fun i => G.w i * G.x i
def u (r : Rat) (i : Fin n) := G.t i - G.x i - r
def cap (r : Rat) : Prop := ∀ i j, 0 < G.d i j → G.u r i + G.u r j ≤ 0

theorem t_nonneg (i : Fin n) : 0 ≤ G.t i := by
  rw [← sum_zero n]
  exact sum_mono (fun j => Rat.mul_nonneg (G.hd i j) (G.hw j))

/-- A signed charge that sums to at most zero across each edge has
    nonpositive total when weighted by mass times internal degree. -/
theorem dissipate (f : Fin n → Rat)
    (hc : ∀ i j, 0 < G.d i j → f i + f j ≤ 0) :
    (sum fun i => G.w i * f i * G.t i) ≤ 0 := by
  let F := fun i j => G.w i * f i * (G.d i j * G.w j)
  have edge (i j : Fin n) : F i j + F j i ≤ 0 := by
    unfold F
    by_cases h : 0 < G.d i j
    · have ha := Rat.mul_le_mul_of_nonneg_left (hc i j h)
        (Rat.mul_nonneg (G.hw i) (Rat.mul_nonneg (G.hd i j) (G.hw j)))
      rw [G.symm j i]
      grind
    · have hn := G.hd i j
      have he : G.d i j = 0 := by grind
      rw [G.symm j i, he]
      grind
  have aux : (sum fun i => sum fun j => F i j + F j i) ≤ 0 := by
    rw [← sum_zero n]
    apply sum_mono
    intro i
    rw [← sum_zero n]
    exact sum_mono (edge i)
  simp only [sum_add] at aux
  rw [← sum_swap F] at aux
  unfold F at aux
  simp only [sum_mul] at aux
  unfold t
  grind

/-- When r is nonpositive, every edge has some endpoint with t ≤ x. -/
theorem nonpos (r : Rat) (hr : r ≤ 0) (hc : G.cap r) :
    (sum fun i => G.w i * G.t i) ≤ 2*G.X := by
  let f := fun i => if 0 < G.u r i then (1 : Rat) else -1
  have hd := G.dissipate f (by
    intro i j hij
    have h := hc i j hij
    unfold f
    split <;> split <;> grind)
  have aux : (sum fun i => G.w i * G.t i) ≤
      sum (fun i => G.w i * f i * G.t i + 2*(G.w i * G.x i)) := by
    apply sum_mono
    intro i
    have h : G.t i ≤ f i * G.t i + 2*G.x i := by
      have hx := G.hx i
      unfold f u
      split <;> grind
    have hw := Rat.mul_le_mul_of_nonneg_left h (G.hw i)
    grind
  rw [sum_add, sum_mul] at aux
  unfold X
  grind

/- Clip (r+U)u to the interval [−rU,rU]. Clipping is odd and monotone. -/
def clip (l v : Rat) := if v < -l then -l else if l < v then l else v

theorem clip_pair {l v w : Rat} (hl : 0 ≤ l) (h : v+w ≤ 0) :
    clip l v + clip l w ≤ 0 := by
  unfold clip
  split <;> split <;> grind

theorem point (r U v x t d : Rat) (hr : 0 < r) (hU : 0 < U)
    (hv : v ≤ U) (hx : 0 ≤ x) (ht : v = t-x-r) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (he : 0 < d → v + U ≤ 0) :
    (r*(r+U))*v ≤ clip (r*U) ((r+U)*v)*t + (r*U)*x - (2*r*U^2)*d := by
  rw [show t = r+v+x by grind]
  clear ht t
  have hr0 := Rat.le_of_lt hr
  have hU0 := Rat.le_of_lt hU
  have h₂ := Rat.mul_nonneg hU0 hU0
  by_cases h : 0 < d
  · have h₁ := he h
    have h₃ := Rat.mul_le_mul_of_nonneg_left h₁ (Rat.add_nonneg hr0 hU0)
    have h₄ := Rat.mul_pos hU hU
    have h₅ := Rat.mul_le_mul_of_nonneg_left h₁
      (Rat.mul_nonneg hr0 (show 0 ≤ r+2*U by grind))
    have h₆ := Rat.mul_le_mul_of_nonneg_left hd' (Rat.mul_nonneg hr0 h₂)
    have hh : (r+U)*v < -(r*U) := by grind
    rw [clip, ite_eq_left hh]
    grind
  · have hz : d = 0 := by grind
    rw [hz, Rat.mul_zero]
    unfold clip
    split
    · next h₁ =>
      have h₃ : v ≤ 0 := by
        by_cases hv' : 0 ≤ v
        · have h₄ := Rat.mul_nonneg (Rat.add_nonneg hr0 hU0) hv'
          have h₅ := Rat.mul_nonneg hr0 hU0
          grind
        · grind
      have h₄ := Rat.mul_le_mul_of_nonneg_left h₃ hU0
      have h₅ := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt h₁) hr0
      have h₆ := Rat.mul_le_mul_of_nonneg_left h₄ hr0
      grind
    · next h₁ =>
      split
      · have h₃ := Rat.mul_le_mul_of_nonneg_left hv (Rat.mul_nonneg hr0 hr0)
        have h₄ := Rat.mul_nonneg (Rat.mul_nonneg hr0 hU0) hx
        grind
      · have h₃ := Rat.mul_nonneg (show 0 ≤ (r+U)*v+r*U by grind) hx
        have h₄ : 0 ≤ v*v := by
          by_cases hv' : 0 ≤ v
          · exact Rat.mul_nonneg hv' hv'
          · have hm : 0 ≤ -v := by grind
            have h' := Rat.mul_nonneg hm hm
            grind
        have h₅ := Rat.mul_nonneg (Rat.add_nonneg hr0 hU0) h₄
        grind

theorem deficit (r U : Rat) (hc : G.cap r) (k : Fin n) (hk : G.u r k = U) :
    G.t k * (U-r) ≤ G.X := by
  unfold X t
  rw [← sum_mul_right]
  apply sum_mono
  intro j
  have hx := G.hx j
  have hd := G.hd k j
  have hw := G.hw j
  by_cases h : 0 < G.d k j
  · have he := hc k j h
    rw [hk, u] at he
    have ht := G.t_nonneg j
    have hj : U-r ≤ G.x j := by grind
    have hh := Rat.mul_le_mul_of_nonneg_left hj hd
    have hm := Rat.mul_le_mul_of_nonneg_right (G.hd1 k j) hx
    have ha := Rat.mul_le_mul_of_nonneg_left (show G.d k j * (U-r) ≤ G.x j by grind) hw
    grind
  · have hz : G.d k j = 0 := by grind
    rw [hz, Rat.zero_mul, Rat.zero_mul]
    exact Rat.mul_nonneg hw hx

theorem charge (r U : Rat) (hr : 0 < r) (hU : 0 < U) (hc : G.cap r)
    (hmax : ∀ i, G.u r i ≤ U) (hi : ∃ i, G.u r i = U) :
    (sum fun i => G.w i * G.u r i) ≤ G.X*(U/(r+U)) - 2*U^2 ∧ (r+U)*(U-r) ≤ G.X := by
  obtain ⟨k,hk⟩ := hi
  have hr0 := Rat.le_of_lt hr
  have hU0 := Rat.le_of_lt hU
  have hu : 0 < r+U := by grind
  have htk : r+U ≤ G.t k := by
    have ha := G.hx k
    unfold u at hk
    grind
  constructor
  · let f := fun i => clip (r*U) ((r+U) * G.u r i)
    have hd := G.dissipate f (by
      intro i j hij
      apply clip_pair (Rat.mul_nonneg hr0 hU0)
      have h := Rat.mul_le_mul_of_nonneg_left (hc i j hij) (Rat.le_of_lt hu)
      rw [Rat.mul_add, Rat.mul_zero] at h
      exact h)
    have hs : (sum fun i => (r*(r+U))*(G.w i * G.u r i)) ≤
        sum (fun i => G.w i * f i * G.t i + (r*U)*(G.w i * G.x i)
          - (2*r*U^2)*(G.d k i * G.w i)) := by
      apply sum_mono
      intro i
      have he (h : 0 < G.d k i) : G.u r i + U ≤ 0 := by
        have h₁ := hc k i h
        rw [hk, Rat.add_comm] at h₁
        exact h₁
      have h := Rat.mul_le_mul_of_nonneg_left (point r U (G.u r i) (G.x i)
        (G.t i) (G.d k i) hr hU (hmax i) (G.hx i) rfl (G.hd k i) (G.hd1 k i) he) (G.hw i)
      unfold f
      grind
    rw [sum_mul, sum_sub, sum_add, sum_mul, sum_mul] at hs
    change r*(r+U)*(sum fun i => G.w i * G.u r i) ≤
      (sum fun i => G.w i * f i * G.t i) + r*U*G.X - (2*r*U^2)*G.t k at hs
    have ht := Rat.mul_le_mul_of_nonneg_left htk
      (Rat.mul_nonneg hr0 (Rat.pow_nonneg (n := 2) hU0))
    apply Rat.le_of_mul_le_mul_left _ (Rat.mul_pos hr hu)
    have he : r*(r+U)*(G.X*(U/(r+U))) = r*U*G.X := by
      rw [show r*(r+U)*(G.X*(U/(r+U))) = r*G.X*(U/(r+U)*(r+U)) by grind,
        Rat.div_mul_cancel (Rat.ne_of_gt hu)]
      grind
    grind
  · by_cases h : 0 ≤ U-r
    · exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right htk h) (G.deficit r U hc k hk)
    · have hh := Rat.mul_le_mul_of_nonneg_left (show U-r ≤ 0 by grind) (Rat.le_of_lt hu)
      have hx : 0 ≤ G.X := by
        rw [← sum_zero n]
        exact sum_mono fun i => Rat.mul_nonneg (G.hw i) (G.hx i)
      grind


/-- The empty family and an entirely nonpositive family both use U = 0. -/
theorem max_or_nonpos (f : Fin n → Rat) :
    (∀ i, f i ≤ 0) ∨ (∃ k, 0 < f k ∧ ∀ i, f i ≤ f k) := by
  induction n with
  | zero => exact Or.inl fun i => Fin.elim0 i
  | succ n ih =>
    rcases ih (fun i => f i.succ) with h | ⟨k,hk,hm⟩
    · by_cases h₀ : 0 < f 0
      · refine Or.inr ⟨0, h₀, ?_⟩
        intro i
        cases i using Fin.cases with
        | zero => exact Rat.le_refl
        | succ j => exact Rat.le_trans (h j) (Rat.le_of_lt h₀)
      · left
        intro i
        cases i using Fin.cases with
        | zero => grind
        | succ j => exact h j
    · by_cases h₀ : f 0 ≤ f k.succ
      · refine Or.inr ⟨k.succ, hk, ?_⟩
        intro i
        cases i using Fin.cases with
        | zero => exact h₀
        | succ j => exact hm j
      · have h₁ : f k.succ ≤ f 0 := by grind
        refine Or.inr ⟨0, by grind, ?_⟩
        intro i
        cases i using Fin.cases with
        | zero => exact Rat.le_refl
        | succ j => exact Rat.le_trans (hm j) h₁

theorem decompose (r : Rat) :
    (sum fun i => G.w i * G.t i) =
    G.X + sum G.w * r + (sum fun i => G.w i * G.u r i) := by
  have eq : (fun i => G.w i * G.u r i) =
      (fun i => G.w i * G.t i - G.w i * G.x i - G.w i * r) := by
    funext i
    unfold u
    grind
  rw [eq, sum_sub, sum_sub, sum_mul_right]
  unfold X
  grind

/-- Compress an arbitrary finite weighted support to one positive variable
    r and one nonnegative extremal deviation U. -/
theorem reduce (a s r : Rat) (hw : sum G.w = 1-a) (hx : G.X = a*(1-a-s))
    (hc : G.cap r) (he : 1 < 4*a*s+2*(sum fun i => G.w i * G.t i)) :
    ∃ U : Rat, 0 < r ∧ 0 ≤ U ∧
      1 < 4*a*s+2*(G.X + (1-a)*r + G.X*(U/(r+U)) - 2*U^2) ∧
      (r+U)*(U-r) ≤ G.X := by
  have hr : 0 < r := by
    by_cases h : 0 < r
    · exact h
    have ht := G.nonpos r (by grind) hc
    have hsq : 0 ≤ (2*a-1)*(2*a-1) := by
      by_cases h₁ : 0 ≤ 2*a-1
      · exact Rat.mul_nonneg h₁ h₁
      · have h₂ : 0 ≤ 1-2*a := by grind
        have h₃ := Rat.mul_nonneg h₂ h₂
        grind
    grind
  rw [G.decompose r, hw] at he
  rcases max_or_nonpos (G.u r) with h | ⟨k, hk, hm⟩
  · refine ⟨0,hr,Rat.le_refl,?_,?_⟩
    · have hu : (sum fun i => G.w i * G.u r i) ≤ 0 := by
        rw [← sum_zero n]
        apply sum_mono
        intro i
        have h₁ := Rat.mul_le_mul_of_nonneg_left (h i) (G.hw i)
        rw [Rat.mul_zero] at h₁
        exact h₁
      have hz : (0 : Rat) / (r+0) = 0 := by
        change 0 * (r+0)⁻¹ = (0 : Rat)
        exact Rat.zero_mul _
      rw [hz]
      grind
    · have hX : 0 ≤ G.X := by
        rw [← sum_zero n]
        exact sum_mono fun i => Rat.mul_nonneg (G.hw i) (G.hx i)
      have h₁ := Rat.mul_nonneg (Rat.le_of_lt hr) (Rat.le_of_lt hr)
      grind
  · obtain ⟨hu,hz⟩ := G.charge r (G.u r k) hr hk hc hm ⟨k,rfl⟩
    exact ⟨G.u r k, hr, Rat.le_of_lt hk, by grind, hz⟩

end Kernel
end Charge


/- Collapse of the outside degree distribution. The variables s and a
   are the common degree and the mass of an independent class.
   No partition of its complement into middle and outer parts is given. -/

private theorem charged_gap (a s r U : Rat) (ha : 0 ≤ a)
    (hs : 1/2 ≤ s) (has : a+s ≤ 1) (hc : s+2*(a+r) = 1+c)
    (hr : 0 < r) (hu : 0 ≤ U) :
    4*a*s+2*(a*(1-a-s) + (1-a)*r + a*(1-a-s)*(U/(r+U)) - 2*U^2) ≤ 1 := by
  let b := r+U
  have hb : 0 < b := by unfold b; grind
  let p := 1-(1-a-s)/b
  have he : (1-p)*b = 1-a-s := by
    unfold p
    rw [show 1-(1-(1-a-s)/b) = (1-a-s)/b by grind]
    exact Rat.div_mul_cancel (Rat.ne_of_gt hb)
  have es : s = 1-a-(1-p)*b := by grind
  have ec : c = a-(1-p)*b+2*r := by grind
  have et : a*(1-a-s)*(U/(r+U)) = a*(1-p)*U := by
    have ee : U/b*b = U := Rat.div_mul_cancel (Rat.ne_of_gt hb)
    change a*(1-a-s)*(U/b) = _
    rw [← he, ← Rat.mul_assoc, Rat.mul_assoc _ b, Rat.mul_comm b, ee]
  rw [et]
  by_cases h : 0 ≤ p
  · have hp : p ≤ 1 := by
      apply Rat.le_of_mul_le_mul_right _ hb
      grind
    have hcc := small_c_bounds
    have hbound : (1-p)*(a+b) ≤ 1-c := by
      have h₀ := Rat.mul_nonneg h ha
      grind
    have hg := gap_nonneg p a b h hp (Rat.le_of_lt hb) hbound
    have id : 1 - (4*a*s+2*(a*(1-a-s)+(1-a)*r+a*(1-p)*U-2*U^2)) = gap p a b := by
      unfold gap
      rw [es, ec]
      unfold b
      grind
    grind
  · have hcc := small_c_bounds
    have h₁ := Rat.mul_nonneg (show 0 ≤ 1-2*a by grind) (show 0 ≤ 1-2*(a+r) by grind)
    have h₂ := Rat.mul_nonneg (Rat.mul_nonneg ha (show 0 ≤ -p by grind)) (Rat.le_of_lt hr)
    have h₃ := square_nn U
    have id : 1 - (4*a*s+2*(a*(1-a-s)+(1-a)*r+a*(1-p)*U-2*U^2)) =
        (1-2*a)*(1-2*(a+r)) + 4*U^2 + 2*(a*(-p)*r) := by
      rw [es]
      unfold b
      grind
    grind

/-- For an independent class of uniform degree s ≥ 1/2, some outside
    edge has endpoint sum exceeding 1+c-s. Whenever every such edge
    has a common neighbor in the class, this gives a heavy triangle. -/
theorem outside_edge {n : Nat} (G : Charge.Kernel n) (a s : Rat)
    (ha : 0 ≤ a) (hs : 1/2 ≤ s) (has : a+s ≤ 1)
    (hw : Charge.sum G.w = 1-a) (hx : G.X = a*(1-a-s))
    (he : 1 < 4*a*s+2*(Charge.sum fun i => G.w i * G.t i)) :
    ∃ i j, 0 < G.d i j ∧
      1+c < s + (a-G.x i+G.t i) + (a-G.x j+G.t j) := by
  apply Classical.byContradiction
  intro h
  let r := (1+c-s)/2-a
  have hc : s+2*(a+r) = 1+c := by unfold r; grind
  have hcap : G.cap r := by
    intro i j hij
    have hno : ¬1+c < s + (a-G.x i+G.t i) + (a-G.x j+G.t j) :=
      fun hlt => h ⟨i,j,hij,hlt⟩
    unfold Charge.Kernel.u
    grind
  obtain ⟨U,hr,hu,hh,_⟩ := G.reduce a s r hw hx hcap he
  rw [hx] at hh
  exact Rat.not_le.mpr hh (charged_gap a s r U ha hs has hc hr hu)

/- Weighted averaging on an arbitrary finite rectangular array. -/
namespace Averaging

export Erdos1033NextV2.Charge (sum sum_zero sum_mono sum_add sum_swap)
variable {m n : Nat}

theorem sum_congr {f g : Fin n → Rat} (h : ∀ i, f i = g i) :
    sum f = sum g := congrArg sum (funext h)

theorem sum_nonneg {f : Fin n → Rat} (h : ∀ i, 0 ≤ f i) : 0 ≤ sum f := by
  rw [← sum_zero n]
  exact sum_mono h

theorem mul_sum (c : Rat) (f : Fin n → Rat) : c * sum f = sum (fun i => c * f i) :=
  (Charge.sum_mul c f).symm

theorem sum_mul (f : Fin n → Rat) (c : Rat) : sum f * c = sum (fun i => f i * c) :=
  (Charge.sum_mul_right f c).symm

theorem sum_product (f : Fin m → Rat) (g : Fin n → Rat) :
    sum f * sum g = sum (fun i => sum (fun j => f i * g j)) := by
  rw [sum_mul]
  exact sum_congr fun i => mul_sum _ _

private theorem product_nonneg (x : Rat) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  · have h' : 0 ≤ -x := by grind
    have a := Rat.mul_nonneg h' h'
    grind

/-- Weighted Cauchy inequality by summing the two-point square. -/
theorem weighted_square (u f : Fin m → Rat) (hu : ∀ i, 0 ≤ u i) :
    sum (fun i => u i * f i) * sum (fun i => u i * f i) ≤
      sum u * sum (fun i => u i * f i * f i) := by
  have H :
      sum (fun i => u i * f i) * sum (fun i => u i * f i) +
      sum (fun i => u i * f i) * sum (fun i => u i * f i) ≤
      sum u * sum (fun i => u i * f i * f i) +
      sum (fun i => u i * f i * f i) * sum u := by
    simp only [sum_product, ← sum_add]
    apply sum_mono
    intro i
    apply sum_mono
    intro j
    have h := Rat.mul_nonneg (Rat.mul_nonneg (hu i) (hu j)) (product_nonneg (f i - f j))
    grind
  grind

def row (v : Fin n → Rat) (t : Fin m → Fin n → Rat) (i : Fin m) :=
  sum fun j => v j * t i j

def col (u : Fin m → Rat) (t : Fin m → Fin n → Rat) (j : Fin n) :=
  sum fun i => u i * t i j

def mass (u : Fin m → Rat) (v : Fin n → Rat) (t : Fin m → Fin n → Rat) :=
  sum fun i => u i * row v t i

theorem mass_col (u : Fin m → Rat) (v : Fin n → Rat) (t : Fin m → Fin n → Rat) :
    mass u v t = sum (fun j => v j * col u t j) := by
  simp only [mass, row, col, mul_sum]
  rw [sum_swap (fun i j => u i * (v j * t i j))]
  apply sum_congr
  intro j
  apply sum_congr
  intro i
  grind

theorem mass_le (u : Fin m → Rat) (v : Fin n → Rat) (t : Fin m → Fin n → Rat)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j) (ht : ∀ i j, t i j ≤ 1) :
    mass u v t ≤ sum u * sum v := by
  rw [sum_mul]
  apply sum_mono
  intro i
  apply Rat.mul_le_mul_of_nonneg_left _ (hu i)
  apply sum_mono
  intro j
  simpa only [Rat.mul_one] using Rat.mul_le_mul_of_nonneg_left (ht i j) (hv j)


theorem mass_nonneg (u : Fin m → Rat) (v : Fin n → Rat) (t : Fin m → Fin n → Rat)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j) (ht : ∀ i j, 0 ≤ t i j) :
    0 ≤ mass u v t :=
  sum_nonneg fun i => Rat.mul_nonneg (hu i)
    (sum_nonneg fun j => Rat.mul_nonneg (hv j) (ht i j))

theorem weighted_cap (u : Fin m → Rat) (v : Fin n → Rat) (t : Fin m → Fin n → Rat)
    (K : Rat) (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j) (ht : ∀ i j, 0 ≤ t i j)
    (cap : ∀ i j, 0 < t i j → row v t i + col u t j ≤ K) :
    sum (fun i => u i * row v t i * row v t i) +
    sum (fun j => v j * col u t j * col u t j) ≤ mass u v t * K := by
  let e (i : Fin m) (j : Fin n) := u i * (v j * t i j)
  have left (f : Fin m → Rat) :
      sum (fun i => u i * row v t i * f i) =
      sum (fun i => sum (fun j => e i j * f i)) := by
    apply sum_congr
    intro i
    rw [← sum_mul, ← mul_sum]
    rfl
  have right :
      sum (fun j => v j * col u t j * col u t j) =
      sum (fun i => sum (fun j => e i j * col u t j)) := by
    rw [sum_swap (fun i j => e i j * col u t j)]
    apply sum_congr
    intro j
    rw [← sum_mul]
    unfold col
    rw [mul_sum (v j)]
    apply congrArg (fun x => x * sum (fun i => u i * t i j))
    apply sum_congr
    intro i
    unfold e
    grind
  unfold mass
  rw [sum_mul, left, right, left (fun _ => K), ← sum_add]
  apply sum_mono
  intro i
  rw [← sum_add]
  apply sum_mono
  intro j
  by_cases h : 0 < t i j
  · rw [← Rat.mul_add]
    exact Rat.mul_le_mul_of_nonneg_left (cap i j h)
      (Rat.mul_nonneg (hu i) (Rat.mul_nonneg (hv j) (ht i j)))
  · have hz := Rat.le_antisymm (Rat.not_lt.mp h) (ht i j)
    simp [e, hz, Rat.zero_add]

/-- Average row and column degrees cannot exceed the cap on occupied pairs. -/
theorem averaged (u : Fin m → Rat) (v : Fin n → Rat) (t : Fin m → Fin n → Rat)
    (K : Rat) (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j) (ht : ∀ i j, 0 ≤ t i j)
    (hw : 0 < mass u v t) (cap : ∀ i j, 0 < t i j → row v t i + col u t j ≤ K) :
    mass u v t * (sum u + sum v) ≤ K * sum u * sum v := by
  have h₁ := Rat.mul_le_mul_of_nonneg_right (weighted_square u (row v t) hu) (sum_nonneg hv)
  have h₂ := Rat.mul_le_mul_of_nonneg_right (weighted_square v (col u t) hv) (sum_nonneg hu)
  rw [← mass_col] at h₂
  have h₃ := Rat.mul_le_mul_of_nonneg_right (weighted_cap u v t K hu hv ht cap)
    (Rat.mul_nonneg (sum_nonneg hu) (sum_nonneg hv))
  apply Rat.le_of_mul_le_mul_left _ hw
  unfold mass at *
  grind

/-- Averaging the A-side of an AMM cap also works when its AB rows differ. -/
theorem row_bound (u : Fin m → Rat) (v : Fin n → Rat) (t : Fin m → Fin n → Rat)
    (hu : ∀ i, 0 ≤ u i) (p a b C : Rat) (au : a = sum u) (ha : 0 < a)
    (ab : p*a*b = mass u v t) (cap : ∀ i, row v t i ≤ C) : p*b ≤ C := by
  have h : mass u v t ≤ sum u * C := by
    rw [sum_mul]
    exact sum_mono fun i => Rat.mul_le_mul_of_nonneg_left (cap i) (hu i)
  rw [← ab, ← au] at h
  apply Rat.le_of_mul_le_mul_left _ ha
  grind

/-- The two scalar caps follow from the local ones for arbitrary AB and
    symmetric MM arrays. No regularity or bipartition of M is needed. -/
theorem reduction {l : Nat} (u : Fin m → Rat) (v : Fin n → Rat) (w : Fin l → Rat)
    (t : Fin m → Fin n → Rat) (d : Fin l → Fin l → Rat) (p a b y z r c : Rat)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j) (hw : ∀ j, 0 ≤ w j)
    (ht : ∀ i j, 0 ≤ t i j) (hd : ∀ j k, 0 ≤ d j k) (hs : ∀ j k, d j k = d k j)
    (au : a = sum u) (bv : b = sum v) (yw : y = sum w)
    (ha : 0 < a) (hb : 0 < b) (hy : 0 < y) (total : a+b+y+z=1)
    (ab : p*a*b=mass u v t) (mm : y*r=mass w w d)
    (abz : ∀ i j, 0 < t i j → row v t i + col u t j + 1 + z ≤ 1+c)
    (amm : ∀ i j k, 0 < d j k → row v t i + 2*a + y + z + row w d j + row w d k ≤ 1+c) :
    (0 < p → z+p*(a+b) ≤ c) ∧ (0 < r → a-(1-p)*b+2*r ≤ c) := by
  constructor
  · intro hp
    have pos : 0 < mass u v t := by
      rw [← ab]
      exact Rat.mul_pos (Rat.mul_pos hp ha) hb
    have cap : ∀ i j, 0 < t i j → row v t i + col u t j ≤ c-z := by
      intro i j hij
      have h := abz i j hij
      grind
    have h := averaged u v t (c-z) hu hv ht pos cap
    rw [← ab, ← au, ← bv] at h
    apply Rat.le_of_mul_le_mul_left _ (Rat.mul_pos ha hb)
    grind
  · intro hr
    have pos : 0 < mass w w d := by
      rw [← mm]
      exact Rat.mul_pos hy hr
    have cap : ∀ j k, 0 < d j k → row w d j + col w d k ≤ c-a+(1-p)*b := by
      intro j k hjk
      have sym : col w d k = row w d k := by
        apply sum_congr
        intro i
        rw [hs i k]
      rw [sym]
      have h := row_bound u v t hu p a b
        (1+c-(2*a+y+z+row w d j+row w d k)) au ha ab (by
          intro i
          have g := amm i j k hjk
          grind)
      grind
    have h := averaged w w d (c-a+(1-p)*b) hw hw hd pos cap
    rw [← mm, ← yw] at h
    apply Rat.le_of_mul_le_mul_left _ (Rat.mul_pos hy hy)
    grind

end Averaging

namespace Averaging

/-- A, B and M may have arbitrarily many weighted types. Z sees A and B,
    A sees all M, and the two arrays specify the remaining edges. In
    particular d may be irregular, asymmetric in its part sizes, or
    contain triangles. Even ignoring MMM triangles the stated strict
    lower bound holds on an actual positive entry of AB or MM. -/
theorem rich_floor {m n l : Nat} (u : Fin m → Rat) (v : Fin n → Rat) (w : Fin l → Rat)
    (t : Fin m → Fin n → Rat) (d : Fin l → Fin l → Rat) (a b y z : Rat)
    (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j) (hw : ∀ j, 0 < w j)
    (ht : ∀ i j, 0 ≤ t i j) (ht1 : ∀ i j, t i j ≤ 1)
    (hd : ∀ j k, 0 ≤ d j k) (hs : ∀ j k, d j k = d k j)
    (au : a = sum u) (bv : b = sum v) (yw : y = sum w)
    (ha : 0 < a) (hb : 0 < b) (hy : 0 < y) (hz : 0 < z) (tot : a+b+y+z=1)
    (he : 1 < 4*(a*(y+z)+mass u v t+b*z)+2*mass w w d) :
    (∃ i j, 0 < t i j ∧ 1+c < row v t i + col u t j + 1 + z) ∨
    (∃ i j k, 0 < d j k ∧ 1+c < row v t i + 2*a + y + z + row w d j + row w d k) := by
  let p := mass u v t / (a*b)
  let r := mass w w d / y
  have hab := Rat.mul_pos ha hb
  have ab : p*a*b = mass u v t := by
    rw [Rat.mul_assoc]
    exact Rat.div_mul_cancel (Rat.ne_of_gt hab)
  have mm : y*r = mass w w d := by
    rw [Rat.mul_comm]
    exact Rat.div_mul_cancel (Rat.ne_of_gt hy)
  have u0 := fun i => Rat.le_of_lt (hu i)
  have v0 := fun i => Rat.le_of_lt (hv i)
  have w0 := fun i => Rat.le_of_lt (hw i)
  have hp : 0 ≤ p := by
    apply Rat.le_of_mul_le_mul_right _ hab
    rw [Rat.zero_mul, ← Rat.mul_assoc, ab]
    exact mass_nonneg u v t u0 v0 ht
  have hp' : p ≤ 1 := by
    apply Rat.le_of_mul_le_mul_right _ hab
    rw [Rat.one_mul, ← Rat.mul_assoc, ab, au, bv]
    exact mass_le u v t u0 v0 ht1
  have hr : 0 ≤ r := by
    apply Rat.le_of_mul_le_mul_left _ hy
    rw [Rat.mul_zero, mm]
    exact mass_nonneg w w d w0 w0 hd
  have hE : 1 < 4*(a*(1-a)-(1-p)*a*b+b*z)+2*y*r := by
    rw [← ab, ← mm] at he
    grind
  have h := family_lower p a b y z r hp hp' (Rat.le_of_lt ha) (Rat.le_of_lt hb)
    (Rat.le_of_lt hy) (Rat.le_of_lt hz) tot hE
  apply Classical.byContradiction
  intro hn
  have h₁ := reduction u v w t d p a b y z r c u0 v0 w0 ht hd hs au bv yw ha hb hy tot ab mm
    (fun i j hij => Rat.not_lt.mp fun hlt => hn (.inl ⟨i,j,hij,hlt⟩))
    (fun i j k hjk => Rat.not_lt.mp fun hlt => hn (.inr ⟨i,j,k,hjk,hlt⟩))
  rcases realized_bound p a b y z r hp hp' (Rat.le_of_lt ha) (Rat.le_of_lt hb)
      (Rat.le_of_lt hy) (Rat.le_of_lt hz) hr tot hE h with ⟨hP,_,_,hT⟩|⟨hR,hT⟩
  · exact Rat.not_le.mpr hT (h₁.1 hP)
  · exact Rat.not_le.mpr hT (h₁.2 hR)

end Averaging

/- Comparison at exactly the same order. The old five-part construction
   can already go strictly below this seven-part witness. We include the
   original five-part definitions so that this check is standalone. -/
namespace Five
/- Parts A and B meet with density p/k. The middle part splits into
   two equal halves L and R with cross density q/h. Z meets A and B.
   I consists of optional isolated vertices for unrestricted orders. -/

inductive Part where
  | A | B | L | R | Z | I

structure Pattern where
  k : Nat
  p : Nat
  h : Nat
  q : Nat
  a : Nat
  b : Nat
  m : Nat
  z : Nat
  pk : p ≤ k
  qh : q ≤ h

namespace Pattern
open Part
variable (P : Pattern)

def x := P.k * P.a
def y := P.k * P.b
def w := P.h * P.m
def order := P.x + P.y + P.w + P.w + P.z

def part (i : Nat) : Part :=
  if i < P.x then A
  else if i < P.x + P.y then B
  else if i < P.x + P.y + P.w then L
  else if i < P.x + P.y + P.w + P.w then R
  else if i < P.order then Z
  else I

def link (s : Nat) : Part → Part → Bool
  | A, B | B, A => window P.k P.p s
  | L, R | R, L => window P.h P.q s
  | A, L | A, R | A, Z | B, Z | L, A | R, A | Z, A | Z, B => true
  | _, _ => false

def graph (r : Nat) : Graph (P.order + r) where
  adj i j := P.link (i.val + j.val) (P.part i.val) (P.part j.val)
  symm i j := by
    rw [Nat.add_comm i.val j.val]
    cases P.part i.val <;> cases P.part j.val <;> rfl
  loopless i := by cases P.part i.val <;> rfl

def deg : Part → Nat
  | A => P.p * P.b + P.w + P.w + P.z
  | B => P.p * P.a + P.z
  | L | R => P.x + P.q * P.m
  | Z => P.x + P.y
  | I => 0

theorem blocks (r : Nat) (f : Nat → Part → Nat) :
    (total fun j : Fin (P.order + r) => f j.val (P.part j.val)) =
      block P.x (fun j => f j A) +
      block P.y (fun j => f (P.x+j) B) +
      block P.w (fun j => f (P.x+P.y+j) L) +
      block P.w (fun j => f (P.x+P.y+P.w+j) R) +
      block P.z (fun j => f (P.x+P.y+P.w+P.w+j) Z) +
      block r (fun j => f (P.order+j) I) := by
  change block (P.order+r) (fun i => f i (P.part i)) = _
  unfold order
  rw [block_add, block_add, block_add, block_add, block_add]
  have add {a b c d : Nat} (h : a = c) (g : b = d) : a+b = c+d := by rw [h, g]
  repeat' apply add
  all_goals apply block_congr; intro j hj
  all_goals
    unfold part order
    repeat' split
    all_goals first | rfl | omega

theorem degree (r : Nat) (i : Fin (P.order+r)) :
    (P.graph r).degree i = P.deg (P.part i.val) := by
  change (total fun j : Fin (P.order+r) =>
    (P.link (i.val+j.val) (P.part i.val) (P.part j.val)).toNat) = _
  rw [P.blocks r (fun j t => (P.link (i.val+j) (P.part i.val) t).toNat)]
  cases P.part i.val <;>
    simp only [link, deg, Bool.toNat_true, Bool.toNat_false, block_const,
      ← Nat.add_assoc, Nat.mul_zero, Nat.mul_one, Nat.zero_add, Nat.add_zero] <;>
    simp only [x, y, w, window_count _ _ _ _ P.pk, window_count _ _ _ _ P.qh] <;> omega

def volume :=
  P.x * P.deg A + P.y * P.deg B + P.w * P.deg L + P.w * P.deg R + P.z * P.deg Z

theorem edge_count (r : Nat) : 2 * (P.graph r).edges = P.volume := by
  rw [← Graph.handshake]
  have hd : (P.graph r).degree = fun i => P.deg (P.part i.val) := funext (P.degree r)
  rw [hd, P.blocks r (fun _ t => P.deg t)]
  simp only [block_const, volume, deg, Nat.mul_zero, Nat.add_zero]

def abz := P.deg A + P.deg B + P.deg Z
def alr := P.deg A + P.deg L + P.deg R

theorem triangle_types (u v w : Part) (s t l : Nat)
    (huv : P.link s u v = true) (hvw : P.link t v w = true) (huw : P.link l u w = true) :
    P.deg u + P.deg v + P.deg w = P.abz ∨ P.deg u + P.deg v + P.deg w = P.alr := by
  unfold abz alr
  cases u <;> cases v <;> simp only [link, Bool.false_eq_true] at huv <;> try contradiction
  all_goals
    cases w <;> simp only [link, Bool.false_eq_true] at hvw huw <;> try contradiction
    all_goals omega

theorem triangle (r : Nat) (i j l : Fin (P.order+r)) (h : (P.graph r).Triangle i j l) :
    let G := P.graph r
    G.degree i + G.degree j + G.degree l = P.abz ∨
    G.degree i + G.degree j + G.degree l = P.alr := by
  dsimp only
  rw [P.degree, P.degree, P.degree]
  exact P.triangle_types _ _ _ (i.val+j.val) (j.val+l.val) (i.val+l.val) h.1 h.2.1 h.2.2

theorem attain_abz (r : Nat) (hx : 0 < P.x) (hy : 0 < P.y) (hz : 0 < P.z)
    (hp : 0 < P.p) :
    ∃ i j l, (P.graph r).Triangle i j l ∧
      (P.graph r).degree i + (P.graph r).degree j + (P.graph r).degree l = P.abz := by
  let z₀ := P.x + P.y + P.w + P.w
  have ha : P.part 0 = A := by simp [part, hx]
  have hb : P.part P.x = B := by simp [part, Nat.lt_add_of_pos_right hy]
  have hc : P.part z₀ = Z := by
    unfold part order z₀
    repeat' split
    all_goals first | rfl | omega
  refine ⟨⟨0, by unfold order; omega⟩, ⟨P.x, by unfold order; omega⟩,
    ⟨z₀, by unfold order z₀; omega⟩, ?_⟩
  constructor
  · simp only [Graph.Triangle, graph, ha, hb, hc, link, window, Nat.zero_add]
    simp [x, Nat.mul_mod_right, hp]
  · simp only [degree, ha, hb, hc, abz]

theorem attain_alr (r : Nat) (hx : 0 < P.x) (hw : 0 < P.w) (hq : 0 < P.q) :
    ∃ i j l, (P.graph r).Triangle i j l ∧
      (P.graph r).degree i + (P.graph r).degree j + (P.graph r).degree l = P.alr := by
  let l₀ := P.x + P.y
  let r₀ := l₀ + P.w
  have hpos := Nat.lt_of_lt_of_le hq P.qh
  have hm : 0 < P.m := Nat.pos_of_mul_pos_left hw
  have hh : P.h ≤ P.w := Nat.le_mul_of_pos_right P.h hm
  obtain ⟨d, hd, he⟩ : ∃ d : Nat, d < P.w ∧ (l₀ + r₀ + d) % P.h = 0 := by
    by_cases h : (l₀+r₀) % P.h = 0
    · exact ⟨0, hw, h⟩
    · have hlt := Nat.mod_lt (l₀+r₀) hpos
      refine ⟨P.h - (l₀+r₀) % P.h, by omega, ?_⟩
      have id : l₀ + r₀ + (P.h - (l₀+r₀) % P.h) =
          P.h * ((l₀+r₀) / P.h + 1) := by
        rw [Nat.mul_succ]
        have := Nat.div_add_mod (l₀+r₀) P.h
        omega
      rw [id, Nat.mul_mod_right]
  have ha : P.part 0 = A := by simp [part, hx]
  have hl : P.part l₀ = L := by
    unfold part order l₀
    repeat' split
    all_goals first | rfl | omega
  have hr : P.part (r₀+d) = R := by
    unfold part order r₀ l₀
    repeat' split
    all_goals first | rfl | omega
  refine ⟨⟨0, by unfold order; omega⟩, ⟨l₀, by unfold order l₀; omega⟩,
    ⟨r₀+d, by unfold order r₀ l₀; omega⟩, ?_, ?_⟩
  · simp only [Graph.Triangle, graph, ha, hl, hr, link, window, ← Nat.add_assoc, he]
    simp [hq]
  · simp only [degree, ha, hl, hr, alr]

end Pattern

private theorem mul_difference (a b c : Rat) : (a-b)*c = a*c-b*c := by grind

private theorem trans_lt_le {a b c : Rat} (h : a < b) (g : b ≤ c) : a < c := by grind

private theorem unscale {x y n : Rat} (hn : 0 < n) (h : x*n = y*n) : x = y := by
  have e := congrArg (fun z => z/n) h
  simpa only [Rat.mul_div_cancel (Rat.ne_of_gt hn)] using e

private theorem clear_scale (p a b m z r n : Rat) :
    (4*(a*(1-a)-(1-p)*a*b+b*z)+2*m*r)*n^2 =
      4*((a*n)*(n-(a*n))-(a*n)*(b*n)+(p*(a*n))*(b*n)+(b*n)*(z*n))+
      2*(m*n)*(r*n) := by grind

private theorem positive_x (P : Pattern) (he : P.order^2 < 2*P.volume) : 0 < P.x := by
  by_cases hx : P.x=0
  · have h0 : P.p * P.a = 0 := Nat.eq_zero_of_le_zero (Nat.le_trans
      (Nat.mul_le_mul_right P.a P.pk) (Nat.le_of_eq hx))
    have hr : P.w * (P.q * P.m) ≤ P.w * P.w :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right P.m P.qh)
    have hy : 4*(P.y*P.z) ≤ (P.y+P.z)^2 := by
      rcases Nat.le_total P.y P.z with h|h
      · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
        rw [hd]
        grind
      · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
        rw [hd]
        grind
    simp only [Pattern.order, Pattern.volume, Pattern.deg, hx, h0, Nat.zero_mul, Nat.zero_add] at he
    have hi : (P.y+P.w+P.w+P.z)^2 =
        (P.y+P.z)^2 + 4*(P.w*P.w) + 4*P.w*(P.y+P.z) := by grind
    rw [hi, Nat.mul_comm P.z P.y] at he
    omega
  · omega

private theorem integer_lower {s n : Nat} (h : (1+c)*(n : Rat) < s) :
    1463877226961325713927557956053212400040641326645711606424713 * n < 1000000000000000000000000000000000000000000000000000000000000 * s := by
  apply Rat.natCast_lt_natCast.mp
  simp only [Rat.natCast_mul, Rat.natCast_ofNat]
  have hc : (1000000000000000000000000000000000000000000000000000000000000 : Rat)*(1+c) = 1463877226961325713927557956053212400040641326645711606424713 := by decide +kernel
  rw [← hc, Rat.mul_assoc]
  exact Rat.mul_lt_mul_of_pos_left h (by decide +kernel)

/-- Even if a part is empty, some actual triangle witnesses the family lower bound. -/
theorem pattern_attained (P : Pattern)
    (he : P.order^2 < 2*P.volume) :
    ∃ i j l, (P.graph 0).Triangle i j l ∧
      1463877226961325713927557956053212400040641326645711606424713 * P.order < 1000000000000000000000000000000000000000000000000000000000000 *
      ((P.graph 0).degree i + (P.graph 0).degree j + (P.graph 0).degree l) := by
  have hx := positive_x P he
  have hk : 0 < P.k := Nat.pos_of_mul_pos_right hx
  have hn : 0 < P.order := by unfold Pattern.order; omega
  let n : Rat := P.order
  let p : Rat := (P.p : Rat)/P.k
  let a : Rat := (P.x : Rat)/n
  let b : Rat := (P.y : Rat)/n
  let m : Rat := (P.w+P.w : Rat)/n
  let z : Rat := (P.z : Rat)/n
  let r : Rat := ((P.q : Rat)*P.m)/n
  have hn' : 0 < n := Rat.natCast_pos.mpr hn
  have hk' : 0 < (P.k : Rat) := Rat.natCast_pos.mpr hk
  have hp : 0 ≤ p := Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr hk'))
  have hp' : p ≤ 1 := by
    apply Rat.le_of_mul_le_mul_right _ hk'
    rw [Rat.one_mul, show p*P.k = P.p from Rat.div_mul_cancel (Rat.ne_of_gt hk')]
    exact Rat.natCast_le_natCast.mpr P.pk
  have hn0 := Rat.ne_of_gt hn'
  have ax : a*n = P.x := Rat.div_mul_cancel hn0
  have by' : b*n = P.y := Rat.div_mul_cancel hn0
  have mw : m*n = (P.w : Rat)+P.w := Rat.div_mul_cancel hn0
  have zz : z*n = P.z := Rat.div_mul_cancel hn0
  have rr : r*n = (P.q : Rat)*P.m := Rat.div_mul_cancel hn0
  have px : p*P.x = (P.p : Rat)*P.a := by
    rw [Pattern.x, Rat.natCast_mul, ← Rat.mul_assoc, show p*P.k = P.p from Rat.div_mul_cancel (Rat.ne_of_gt hk')]
  have py : p*P.y = (P.p : Rat)*P.b := by
    rw [Pattern.y, Rat.natCast_mul, ← Rat.mul_assoc, show p*P.k = P.p from Rat.div_mul_cancel (Rat.ne_of_gt hk')]
  have sum : a+b+m+z=1 := by
    apply unscale hn'
    rw [Rat.add_mul, Rat.add_mul, Rat.add_mul, ax, by', mw, zz, Rat.one_mul]
    simp only [n, Pattern.order, Rat.natCast_add, Rat.add_assoc]
  have energy : 1 < 4*(a*(1-a)-(1-p)*a*b+b*z)+2*m*r := by
    apply (Rat.mul_lt_mul_right (Rat.pow_pos (n := 2) hn')).mp
    rw [Rat.one_mul, clear_scale, ax, by', mw, zz, rr, px]
    have e : (P.order : Rat)^2 < 2*P.volume := by
      simpa only [Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_ofNat] using Rat.natCast_lt_natCast.mpr he
    refine trans_lt_le e ?_
    suffices 2*(P.volume : Rat) =
        4*((P.x : Rat)*(n-P.x)-(P.x : Rat)*P.y+((P.p : Rat)*P.a)*P.y+(P.y : Rat)*P.z)+
        2*((P.w : Rat)+P.w)*((P.q : Rat)*P.m) by rw [this]; exact Rat.le_refl
    simp only [n, Pattern.volume, Pattern.deg, Pattern.order, Pattern.x, Pattern.y,
      Rat.natCast_mul, Rat.natCast_add]
    grind
  have za : (1 + (z+p*(a+b)))*n = P.abz := by
    rw [Rat.add_mul, Rat.one_mul, Rat.add_mul, zz, Rat.mul_assoc p, Rat.add_mul, ax, by', Rat.mul_add, px, py]
    simp only [n, Pattern.order, Pattern.abz, Pattern.deg, Rat.natCast_mul, Rat.natCast_add]
    grind
  have lr : (1 + (a-(1-p)*b+2*r))*n = P.alr := by
    rw [Rat.add_mul, Rat.one_mul, Rat.add_mul, Rat.mul_assoc 2, rr, mul_difference, ax, Rat.mul_assoc, by',
      mul_difference, Rat.one_mul, py]
    simp only [n, Pattern.order, Pattern.alr, Pattern.deg, Rat.natCast_mul, Rat.natCast_add]
    grind
  have hi := Rat.le_of_lt (Rat.inv_pos.mpr hn')
  have ha : 0 ≤ a := Rat.mul_nonneg Rat.natCast_nonneg hi
  have hb : 0 ≤ b := Rat.mul_nonneg Rat.natCast_nonneg hi
  have hm : 0 ≤ m := Rat.mul_nonneg (Rat.add_nonneg Rat.natCast_nonneg Rat.natCast_nonneg) hi
  have hz : 0 ≤ z := Rat.mul_nonneg Rat.natCast_nonneg hi
  have hr : 0 ≤ r := Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg) hi
  have h := family_lower p a b m z r hp hp' ha hb hm hz sum energy
  rcases realized_bound p a b m z r hp hp' ha hb hm hz hr sum energy h with
      ⟨hP, hB, hZ, hT⟩ | ⟨hR, hT⟩
  · have hpp : 0 < P.p := Rat.natCast_pos.mp (by
      rw [← show p*P.k = P.p from Rat.div_mul_cancel (Rat.ne_of_gt hk')]
      exact Rat.mul_pos hP hk')
    have hyy : 0 < P.y := Rat.natCast_pos.mp (by rw [← by']; exact Rat.mul_pos hB hn')
    have hzz : 0 < P.z := Rat.natCast_pos.mp (by rw [← zz]; exact Rat.mul_pos hZ hn')
    obtain ⟨i, j, l, ht, hd⟩ := P.attain_abz 0 hx hyy hzz hpp
    refine ⟨i, j, l, ht, ?_⟩
    rw [hd]
    apply integer_lower
    rw [← za]
    exact Rat.mul_lt_mul_of_pos_right (Rat.add_lt_add_left.mpr hT) hn'
  · have hrm : 0 < P.q*P.m := Rat.natCast_pos.mp (by
      rw [Rat.natCast_mul, ← rr]
      exact Rat.mul_pos hR hn')
    have hw : 0 < P.w := Nat.lt_of_lt_of_le hrm (Nat.mul_le_mul_right _ P.qh)
    obtain ⟨i, j, l, ht, hd⟩ := P.attain_alr 0 hx hw (Nat.pos_of_mul_pos_right hrm)
    refine ⟨i, j, l, ht, ?_⟩
    rw [hd]
    apply integer_lower
    rw [← lr]
    exact Rat.mul_lt_mul_of_pos_right (Rat.add_lt_add_left.mpr hT) hn'

theorem pattern_lower (P : Pattern)
    (he : P.order^2 < 2*P.volume) :
    1463877226961325713927557956053212400040641326645711606424713 * P.order < 1000000000000000000000000000000000000000000000000000000000000 * max P.abz P.alr := by
  obtain ⟨i, j, l, ht, hd⟩ := pattern_attained P he
  rcases P.triangle 0 i j l ht with h|h <;> rw [h] at hd <;> omega


/-- The lower end of the interval is witnessed by a triangle of every
    unpadded pattern above the threshold. There is no positivity condition
    on the individual part sizes or window widths. -/
theorem family_floor (P : Pattern) (he : P.order^2 < 4*(P.graph 0).edges) :
    ∃ i j l, (P.graph 0).Triangle i j l ∧
      1463877226961325713927557956053212400040641326645711606424713 * P.order <
        10^60 * ((P.graph 0).degree i + (P.graph 0).degree j + (P.graph 0).degree l) := by
  apply pattern_attained
  rw [← P.edge_count 0, ← Nat.mul_assoc]
  exact he

def tighter : Pattern where
  k := best.k
  p := best.p
  a := best.a
  b := best.b
  h := 9*best.h + 30480
  q := 120*best.q - 30480
  m := 1
  z := best.z - 60960
  pk := best.pk
  qh := by decide

/-- Both witnesses are in the same 60-place interval. The five-part
    comparison saves another 60960 in degree sum at fixed order. -/
theorem comparison :
    tighter.order = N ∧ tighter.order^2 < 4*(tighter.graph 0).edges ∧
    (∃ i j k, (tighter.graph 0).Triangle i j k) ∧
    lower*N < 10^60*(T-60960) ∧ T-60960 < T ∧
    ∀ i j k, (tighter.graph 0).Triangle i j k →
      (tighter.graph 0).degree i + (tighter.graph 0).degree j +
      (tighter.graph 0).degree k = T-60960 := by
  have he : tighter.order^2 < 2*tighter.volume := by decide
  have ht : tighter.order^2 < 4*(tighter.graph 0).edges := by
    rw [show (4 : Nat) = 2*2 by decide, Nat.mul_assoc 2 2, tighter.edge_count]
    exact he
  refine ⟨by decide, ht, has_triangle (tighter.graph 0) ht, by decide, by decide, ?_⟩
  intro i j k h
  rcases tighter.triangle 0 i j k h with e|e <;> rw [e] <;> decide

end Five

/- A direct comparison for the whole positive seven-part family.
   Replace the middle by two equal halves. The number of edges,
   both active sums, and the order stay the same. -/
namespace Seven.Params
open Part

def collapse (P : Seven.Params) : Five.Pattern where
  k := P.k
  p := P.p
  h := 9*P.h
  q := 120*P.q
  a := P.a
  b := P.b
  m := P.m
  z := P.z
  pk := P.pk
  qh := by have := P.qh; omega

theorem collapse_counts (P : Seven.Params) :
    P.collapse.order = P.order ∧ P.collapse.volume = P.volume ∧
    P.collapse.abz = P.abz ∧ P.collapse.alr = P.amm := by
  simp only [Five.Pattern.order, Five.Pattern.volume, Five.Pattern.abz, Five.Pattern.alr,
    Five.Pattern.deg, Five.Pattern.x, Five.Pattern.y, Five.Pattern.w, collapse,
    order, volume, abz, amm, deg, mid, l, r, u, v, x, y]
  grind

theorem attain_abz (P : Seven.Params) (hx : 0 < P.x) (hy : 0 < P.y)
    (hz : 0 < P.z) (hp : 0 < P.p) :
    ∃ i j k, (P.graph 0).Triangle i j k ∧
      (P.graph 0).degree i + (P.graph 0).degree j + (P.graph 0).degree k = P.abz := by
  let b₀ := P.mid+P.x
  let z₀ := b₀+P.y
  have hk : 0 < P.k := Nat.lt_of_lt_of_le hp P.pk
  have hky : P.k ≤ P.y := Nat.le_mul_of_pos_right _ (Nat.pos_of_mul_pos_left hy)
  obtain ⟨d,hd,he⟩ : ∃ d : Nat, d < P.y ∧ (P.mid+b₀+d) % P.k = 0 := by
    by_cases h : (P.mid+b₀) % P.k = 0
    · exact ⟨0,hy,h⟩
    · have := Nat.mod_lt (P.mid+b₀) hk
      refine ⟨P.k - (P.mid+b₀) % P.k, by omega, ?_⟩
      have id : P.mid+b₀+(P.k-(P.mid+b₀)%P.k) = P.k*((P.mid+b₀)/P.k+1) := by
        rw [Nat.mul_succ]
        have := Nat.div_add_mod (P.mid+b₀) P.k
        omega
      rw [id, Nat.mul_mod_right]
  have ha : P.part P.mid = A := by
    unfold part order mid
    repeat' split
    all_goals first | rfl | omega
  have hb : P.part (b₀+d) = B := by
    unfold part order b₀ mid
    repeat' split
    all_goals first | rfl | omega
  have hz₀ : P.part z₀ = Z := by
    unfold part order z₀ b₀ mid
    repeat' split
    all_goals first | rfl | omega
  refine ⟨⟨P.mid, by unfold order; omega⟩, ⟨b₀+d, by unfold order b₀; omega⟩,
    ⟨z₀, by unfold order z₀ b₀; omega⟩, ?_⟩
  simp only [degree]
  simp only [Graph.Triangle, graph, ha, hb, hz₀, link, window, ← Nat.add_assoc, he, abz]
  simp [hp]

/-- Every triangle sum of the collapsed graph already occurs in the original.
    This also transfers any cap, without rounding or changing the order. -/
theorem no_gain (P : Seven.Params) (hx : 0 < P.x) (hy : 0 < P.y)
    (hz : 0 < P.z) (hp : 0 < P.p) (hm : 0 < P.m) (hq : 0 < P.q) :
    P.collapse.order = P.order ∧ (P.collapse.graph 0).edges = (P.graph 0).edges ∧
    ∀ i j k, (P.collapse.graph 0).Triangle i j k →
      ∃ u v w, (P.graph 0).Triangle u v w ∧
        (P.graph 0).degree u + (P.graph 0).degree v + (P.graph 0).degree w =
        (P.collapse.graph 0).degree i + (P.collapse.graph 0).degree j +
        (P.collapse.graph 0).degree k := by
  obtain ⟨hn,hv,h₁,h₂⟩ := P.collapse_counts
  refine ⟨hn, ?_, ?_⟩
  · rw [← P.collapse.edge_count 0, ← P.edge_count 0] at hv
    omega
  · intro i j k h
    rcases P.collapse.triangle 0 i j k h with e|e
    · rw [e, h₁]
      exact P.attain_abz hx hy hz hp
    · rw [e, h₂]
      obtain ⟨u,v,w,_,ht,_,_,hs,_⟩ := P.clique 0 hx hm hq
      exact ⟨u,v,w,ht,hs⟩

end Seven.Params


end Erdos1033NextV2

/- Dependency audit of all theorems, including private helpers. -/
#print axioms Erdos1033NextV2.total_empty
#print axioms Erdos1033NextV2.total_step
#print axioms Erdos1033NextV2.total_const
#print axioms Erdos1033NextV2.total_add
#print axioms Erdos1033NextV2.total_swap
#print axioms Erdos1033NextV2.Graph.handshake
#print axioms Erdos1033NextV2.block_add
#print axioms Erdos1033NextV2.block_congr
#print axioms Erdos1033NextV2.block_const
#print axioms Erdos1033NextV2.window_period
#print axioms Erdos1033NextV2.window_count
#print axioms Erdos1033NextV2.Seven.Params.blocks
#print axioms Erdos1033NextV2.Seven.Params.degree
#print axioms Erdos1033NextV2.Seven.Params.edge_count
#print axioms Erdos1033NextV2.Seven.Params.triangle_types
#print axioms Erdos1033NextV2.Seven.Params.triangle
#print axioms Erdos1033NextV2.Seven.Params.clique
#print axioms Erdos1033NextV2.Seven.Params.scale_order
#print axioms Erdos1033NextV2.Seven.Params.scale_degree
#print axioms Erdos1033NextV2.Seven.Params.scale_volume
#print axioms Erdos1033NextV2.realization
#print axioms Erdos1033NextV2.quota
#print axioms Erdos1033NextV2.total_mono
#print axioms Erdos1033NextV2.trim
#print axioms Erdos1033NextV2.max_on_fin
#print axioms Erdos1033NextV2.total_scale
#print axioms Erdos1033NextV2.mantel_quad
#print axioms Erdos1033NextV2.has_triangle
#print axioms Erdos1033NextV2.arithmetic
#print axioms Erdos1033NextV2.padded
#print axioms Erdos1033NextV2.sharp_multiples
#print axioms Erdos1033NextV2.padding_margin
#print axioms Erdos1033NextV2.all_large
#print axioms Erdos1033NextV2.exactly_one_over
#print axioms Erdos1033NextV2.below_cutoff
#print axioms Erdos1033NextV2.square_nn
#print axioms Erdos1033NextV2.determinant_nonneg
#print axioms Erdos1033NextV2.small_cancel
#print axioms Erdos1033NextV2.small_square
#print axioms Erdos1033NextV2.small_c_bounds
#print axioms Erdos1033NextV2.small_H_upper
#print axioms Erdos1033NextV2.small_U_lower
#print axioms Erdos1033NextV2.small_interval
#print axioms Erdos1033NextV2.small_interp
#print axioms Erdos1033NextV2.small_side
#print axioms Erdos1033NextV2.small_gap
#print axioms Erdos1033NextV2.large_gap
#print axioms Erdos1033NextV2.quad_floor
#print axioms Erdos1033NextV2.boundary_gap
#print axioms Erdos1033NextV2.cap_empty_z
#print axioms Erdos1033NextV2.gap_nonneg
#print axioms Erdos1033NextV2.family_lower
#print axioms Erdos1033NextV2.no_abz
#print axioms Erdos1033NextV2.no_alr
#print axioms Erdos1033NextV2.realized_bound
#print axioms Erdos1033NextV2.Charge.sum_zero
#print axioms Erdos1033NextV2.Charge.sum_succ
#print axioms Erdos1033NextV2.Charge.sum_mono
#print axioms Erdos1033NextV2.Charge.sum_add
#print axioms Erdos1033NextV2.Charge.sum_sub
#print axioms Erdos1033NextV2.Charge.sum_mul
#print axioms Erdos1033NextV2.Charge.sum_mul_right
#print axioms Erdos1033NextV2.Charge.sum_swap
#print axioms Erdos1033NextV2.Charge.Kernel.t_nonneg
#print axioms Erdos1033NextV2.Charge.Kernel.dissipate
#print axioms Erdos1033NextV2.Charge.Kernel.nonpos
#print axioms Erdos1033NextV2.Charge.Kernel.clip_pair
#print axioms Erdos1033NextV2.Charge.Kernel.point
#print axioms Erdos1033NextV2.Charge.Kernel.deficit
#print axioms Erdos1033NextV2.Charge.Kernel.charge
#print axioms Erdos1033NextV2.Charge.Kernel.max_or_nonpos
#print axioms Erdos1033NextV2.Charge.Kernel.decompose
#print axioms Erdos1033NextV2.Charge.Kernel.reduce
#print axioms Erdos1033NextV2.charged_gap
#print axioms Erdos1033NextV2.outside_edge
#print axioms Erdos1033NextV2.Averaging.sum_congr
#print axioms Erdos1033NextV2.Averaging.sum_nonneg
#print axioms Erdos1033NextV2.Averaging.mul_sum
#print axioms Erdos1033NextV2.Averaging.sum_mul
#print axioms Erdos1033NextV2.Averaging.sum_product
#print axioms Erdos1033NextV2.Averaging.product_nonneg
#print axioms Erdos1033NextV2.Averaging.weighted_square
#print axioms Erdos1033NextV2.Averaging.mass_col
#print axioms Erdos1033NextV2.Averaging.mass_le
#print axioms Erdos1033NextV2.Averaging.mass_nonneg
#print axioms Erdos1033NextV2.Averaging.weighted_cap
#print axioms Erdos1033NextV2.Averaging.averaged
#print axioms Erdos1033NextV2.Averaging.row_bound
#print axioms Erdos1033NextV2.Averaging.reduction
#print axioms Erdos1033NextV2.Averaging.rich_floor
#print axioms Erdos1033NextV2.Five.Pattern.blocks
#print axioms Erdos1033NextV2.Five.Pattern.degree
#print axioms Erdos1033NextV2.Five.Pattern.edge_count
#print axioms Erdos1033NextV2.Five.Pattern.triangle_types
#print axioms Erdos1033NextV2.Five.Pattern.triangle
#print axioms Erdos1033NextV2.Five.Pattern.attain_abz
#print axioms Erdos1033NextV2.Five.Pattern.attain_alr
#print axioms Erdos1033NextV2.Five.mul_difference
#print axioms Erdos1033NextV2.Five.trans_lt_le
#print axioms Erdos1033NextV2.Five.unscale
#print axioms Erdos1033NextV2.Five.clear_scale
#print axioms Erdos1033NextV2.Five.positive_x
#print axioms Erdos1033NextV2.Five.integer_lower
#print axioms Erdos1033NextV2.Five.pattern_attained
#print axioms Erdos1033NextV2.Five.pattern_lower
#print axioms Erdos1033NextV2.Five.family_floor
#print axioms Erdos1033NextV2.Five.comparison
#print axioms Erdos1033NextV2.Seven.Params.collapse_counts
#print axioms Erdos1033NextV2.Seven.Params.attain_abz
#print axioms Erdos1033NextV2.Seven.Params.no_gain
