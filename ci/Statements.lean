import Erdos1033Sharp
import Erdos1033Next
import Erdos1033NextV2

/- These independent signatures fix the hypotheses, graph predicates, strict
   inequalities and witnesses required of the public results. The numerical
   checks bind their definitions to the integers in the reports. -/
set_option autoImplicit false

namespace Claims.Sharp
open Erdos1033Sharp

theorem blowup_spec (t : Nat) (ht : 1 ≤ t) :
    vertexCount t = 9358 * t ∧
    2 * edges t = 43786090 * t ^ 2 ∧
    (vertexCount t) ^ 2 < 4 * edges t ∧
    (∀ x y z : Vertex t, Triangle x y z → degree x + degree y + degree z ≤ 13699 * t) ∧
    (∃ x y z : Vertex t, Triangle x y z ∧ degree x + degree y + degree z = 13699 * t) :=
  Erdos1033Sharp.blowup_spec t ht

theorem degree_eq {t : Nat} (x : Vertex t) : degree x = t * Dtab x.base.val :=
  Erdos1033Sharp.degree_eq x

theorem beats_Z25701942 :
    13699 * 1248 < 1827 * 9358 :=
  Erdos1033Sharp.beats_Z25701942

theorem margin_gt_22_100000 :
    (13699 * 100000 + 22 * 9358 + 2 * 9358 * 100000) ^ 2 < 12 * (9358 * 100000) ^ 2 :=
  Erdos1033Sharp.margin_gt_22_100000

end Claims.Sharp

namespace Claims.Next
open Erdos1033Next

theorem certificate :
    N = 9999999999999999999999999999738195172919 ∧
    T = 14638772269613257139275579560148873876134 ∧
    excess = 47520954800897667173450383791013354447 ∧
    best.order = N ∧ best.volume = 2*E ∧ 4*E = N^2 + excess ∧
    best.abz = T ∧ best.alr = T ∧
    13699*N = 9358*T + 369100959139690659126472540373940955409 := by decide

theorem compact :
    ∃ G : Graph 2824, 4*G.edges = 2824^2 + 4 ∧ (∃ i j l, G.Triangle i j l) ∧
      (∀ i j l, G.Triangle i j l → G.degree i + G.degree j + G.degree l = 4134) ∧
      4134 * 9358 < 13699 * 2824 :=
  Erdos1033Next.compact

theorem one_extra_edge :
    ∃ G : Graph 3682, 4*G.edges = 3682^2 + 4 ∧ (∃ i j l, G.Triangle i j l) ∧
      (∀ i j l, G.Triangle i j l → G.degree i + G.degree j + G.degree l = 5390) ∧
      5390 * 9358 < 13699 * 3682 :=
  Erdos1033Next.one_extra_edge

theorem sharp_multiples (t : Nat) (ht : 0 < t) :
    ∃ G : Graph (N*t), 4*G.edges = (N*t)^2 + excess*t^2 ∧
      (N*t)^2 < 4*G.edges ∧ (∃ i j l, G.Triangle i j l) ∧
      ∀ i j l, G.Triangle i j l → G.degree i + G.degree j + G.degree l = T*t :=
  Erdos1033Next.sharp_multiples t ht

theorem exactly_one_over (n : Nat) (hn : N*(7*10^42) ≤ n) :
    ∃ G : Graph n, G.edges = n^2/4+1 ∧ n^2 < 4*G.edges ∧
      (∃ i j l, G.Triangle i j l) ∧ ∀ i j l, G.Triangle i j l → N*(G.degree i + G.degree j + G.degree l) ≤ T*n :=
  Erdos1033Next.exactly_one_over n hn

theorem below_threshold (n : Nat) (hn : N*(7*10^42) ≤ n) :
    ∃ G : Graph n, G.edges = n^2/4+1 ∧ n^2 < 4*G.edges ∧
      (∃ i j l, G.Triangle i j l) ∧ ∀ i j l, G.Triangle i j l →
        (10^9*(G.degree i + G.degree j + G.degree l + 2*n) + 224388*n)^2 <
        12*(10^9*n)^2 :=
  Erdos1033Next.below_threshold n hn

theorem family_interval :
    let L := 146387722696132571392755795605321240004064
    best.order^2 < 4*(best.graph 0).edges ∧
    (∀ i j l, (best.graph 0).Triangle i j l →
      10^41 * ((best.graph 0).degree i + (best.graph 0).degree j + (best.graph 0).degree l)
        < (L+1)*best.order) ∧
    (∀ P : Pattern, P.order^2 < 4*(P.graph 0).edges →
      ∃ i j l, (P.graph 0).Triangle i j l ∧
        L * P.order < 10^41 * ((P.graph 0).degree i + (P.graph 0).degree j +
          (P.graph 0).degree l)) :=
  Erdos1033Next.family_interval

end Claims.Next

namespace Claims.NextV2
open Erdos1033NextV2

theorem certificate :
    N = 10^66 + 4 ∧
    T = 1463877226961325713927557956053212400040641326645711606424713950010 ∧
    F = 1396845253631090271707540512274858315754856561511337255819952255560 ∧
    excess = 28189118587973613537225676420099973600841316735006928640027951588817424 ∧
    lower = 1463877226961325713927557956053212400040641326645711606424713 ∧
    cutoff = 1463877226961325713927557956053212400040642 ∧
    best.order = N ∧ best.volume = 2*E ∧ 4*E = N^2 + excess ∧
    best.abz = T ∧ best.amm = T ∧ best.mmm = F ∧
    cutoff*N = 10^42*T + 673354288393575286049995855508907845302855710231824212849600162568 ∧
    lower*N < 10^60*(T-60960) ∧ 10^60*T < (lower+1)*N ∧ (lower+1)*10^42 < cutoff*10^60 ∧
    2*Five.tighter.volume = N^2 +
      38518854491275533765868535130751435518193811411585716372706767843664 := by decide

theorem sharp_multiples (t : Nat) (ht : 0 < t) :
    ∃ G : Graph (N*t), 4*G.edges = (N*t)^2 + excess*t^2 ∧
      (N*t)^2 < 4*G.edges ∧
      (∃ i j k w, G.Triangle i j k ∧ G.Triangle j k w ∧ G.adj i w = true ∧
        G.degree i + G.degree j + G.degree k = T*t ∧
        G.degree j + G.degree k + G.degree w = F*t ∧ F*t < T*t) ∧
      ∀ i j k, G.Triangle i j k → G.degree i + G.degree j + G.degree k ≤ T*t ∧
        10^42*(G.degree i + G.degree j + G.degree k) < cutoff*(N*t) :=
  Erdos1033NextV2.sharp_multiples t ht

theorem below_cutoff (n : Nat) (hn : N*(11*10^61) ≤ n) :
    ∃ G : Graph n, G.edges = n^2/4+1 ∧ n^2 < 4*G.edges ∧
      (∃ i j k, G.Triangle i j k) ∧ ∀ i j k, G.Triangle i j k →
        10^42*(G.degree i + G.degree j + G.degree k) < cutoff*n :=
  Erdos1033NextV2.below_cutoff n hn

open Five in
theorem family_floor (P : Pattern) (he : P.order^2 < 4*(P.graph 0).edges) :
    ∃ i j l, (P.graph 0).Triangle i j l ∧
      1463877226961325713927557956053212400040641326645711606424713 * P.order <
        10^60 * ((P.graph 0).degree i + (P.graph 0).degree j + (P.graph 0).degree l) :=
  Erdos1033NextV2.Five.family_floor P he

open Five in
theorem comparison :
    tighter.order = N ∧ tighter.order^2 < 4*(tighter.graph 0).edges ∧
    (∃ i j k, (tighter.graph 0).Triangle i j k) ∧
    lower*N < 10^60*(T-60960) ∧ T-60960 < T ∧
    ∀ i j k, (tighter.graph 0).Triangle i j k →
      (tighter.graph 0).degree i + (tighter.graph 0).degree j +
      (tighter.graph 0).degree k = T-60960 :=
  Erdos1033NextV2.Five.comparison

theorem no_gain (P : Seven.Params) (hx : 0 < P.x) (hy : 0 < P.y)
    (hz : 0 < P.z) (hp : 0 < P.p) (hm : 0 < P.m) (hq : 0 < P.q) :
    P.collapse.order = P.order ∧ (P.collapse.graph 0).edges = (P.graph 0).edges ∧
    ∀ i j k, (P.collapse.graph 0).Triangle i j k →
      ∃ u v w, (P.graph 0).Triangle u v w ∧
        (P.graph 0).degree u + (P.graph 0).degree v + (P.graph 0).degree w =
        (P.collapse.graph 0).degree i + (P.collapse.graph 0).degree j +
        (P.collapse.graph 0).degree k :=
  Erdos1033NextV2.Seven.Params.no_gain P hx hy hz hp hm hq

theorem outside_edge {n : Nat} (G : Charge.Kernel n) (a s : Rat)
    (ha : 0 ≤ a) (hs : 1/2 ≤ s) (has : a+s ≤ 1)
    (hw : Charge.sum G.w = 1-a) (hx : G.X = a*(1-a-s))
    (he : 1 < 4*a*s+2*(Charge.sum fun i => G.w i * G.t i)) :
    ∃ i j, 0 < G.d i j ∧
      1+c < s + (a-G.x i+G.t i) + (a-G.x j+G.t j) :=
  Erdos1033NextV2.outside_edge G a s ha hs has hw hx he

open Averaging in
theorem rich_floor {m n l : Nat} (u : Fin m → Rat) (v : Fin n → Rat) (w : Fin l → Rat)
    (t : Fin m → Fin n → Rat) (d : Fin l → Fin l → Rat) (a b y z : Rat)
    (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j) (hw : ∀ j, 0 < w j)
    (ht : ∀ i j, 0 ≤ t i j) (ht1 : ∀ i j, t i j ≤ 1)
    (hd : ∀ j k, 0 ≤ d j k) (hs : ∀ j k, d j k = d k j)
    (au : a = sum u) (bv : b = sum v) (yw : y = sum w)
    (ha : 0 < a) (hb : 0 < b) (hy : 0 < y) (hz : 0 < z) (tot : a+b+y+z=1)
    (he : 1 < 4*(a*(y+z)+mass u v t+b*z)+2*mass w w d) :
    (∃ i j, 0 < t i j ∧ 1+c < row v t i + col u t j + 1 + z) ∨
    (∃ i j k, 0 < d j k ∧ 1+c < row v t i + 2*a + y + z + row w d j + row w d k) :=
  Erdos1033NextV2.Averaging.rich_floor u v w t d a b y z hu hv hw ht ht1 hd hs au bv yw ha hb hy hz tot he

end Claims.NextV2
