import WireOrbitEstimate
import WireSupportBounds

open Finset

namespace FourierEndpoint.WireNetwork.OrbitCover

open PartialMatch LocalBlock

variable {G X Y J K : Type} [Group G] [Fintype G] [Fintype X] [Fintype Y]
    [Fintype J] [Field K] [DecidableEq K] [Fintype K] {p d : ℕ} [ExpChar K p]
    {a n i j r s : ℕ}

theorem support_mean {P : X → Y → Prop} (U : Orbit G X) (V : Orbit G Y)
    (act : ∀ g x y, P (U.perm g x) (V.perm g y) ↔ P x y)
    (ha : ContainsCube a P) (hp : 1 ≤ p) (hc : Fintype.card K = p^d)
    {Q : Matrix X J K} {A : Matrix J Y K} (h : ∀ x y, (Q*A) x y ≠ 0 ↔ P x y) :
    ((2:ℝ)^a)^((Real.sqrt 5 - 2)/2) * ((Fintype.card X:ℝ)*Fintype.card Y)^(d*(p-1)) ≤
      ((↑(∑ x, nnz (Q x)):ℝ) * ↑(∑ y, nnz (A.transpose y)))^(d*(p-1)) := by
  refine mean U V act Q A h _ ?_
  intro m _ I _ L R l u hm hl hr
  obtain ⟨f,g,hg⟩ := copies_cube ha m
  let B := L.submatrix f id
  let C := R.submatrix id g
  have he (x y) : (B*C) x y ≠ 0 ↔ ∀ i, y i = 0 ∨ x i = 0 :=
    (hm (f x) (g y)).trans (hg x y)
  have e := SupportLift.disjointness_support hp hc he (fun x => hl (f x)) (fun y => hr (g y))
  rwa [pow_mul (2:ℝ) a m,← Real.rpow_natCast_mul (by positivity),mul_comm (m:ℝ),
    Real.rpow_mul_natCast (by positivity)] at e

theorem disjoint_support_mean (hi : i+j ≤ n) (hp : 1 ≤ p) (hc : Fintype.card K = p^d)
    {Q : Matrix (Slice n i) J K} {A : Matrix J (Slice n j) K}
    (h : ∀ x y, (Q*A) x y ≠ 0 ↔ Avoids x y) :
    ((2:ℝ)^disjointSize n i j)^((Real.sqrt 5 - 2)/2) *
      ((Fintype.card (Slice n i):ℝ)*Fintype.card (Slice n j))^(d*(p-1)) ≤
      ((↑(∑ x, nnz (Q x)):ℝ) * ↑(∑ y, nnz (A.transpose y)))^(d*(p-1)) := by
  refine support_mean (slices n i) (slices n j) ?_ (disjoint_local hi) hp hc h
  intro g x y
  exact disjoint_map _

theorem match_support_mean (hi : s ≤ i) (hr : r+i ≤ n) (hp : 1 ≤ p)
    (hc : Fintype.card K = p^d)
    {Q : Matrix (Slice n i) J K} {A : Matrix J (Pattern n r s) K}
    (h : ∀ x y, (Q*A) x y ≠ 0 ↔ Agrees x y) :
    ((2:ℝ)^matchSize n i r s)^((Real.sqrt 5 - 2)/2) *
      ((Fintype.card (Slice n i):ℝ)*Fintype.card (Pattern n r s))^(d*(p-1)) ≤
      ((↑(∑ x, nnz (Q x)):ℝ) * ↑(∑ y, nnz (A.transpose y)))^(d*(p-1)) :=
  support_mean (slices n i) (patterns n r s) move_agrees (match_local hi hr) hp hc h

end FourierEndpoint.WireNetwork.OrbitCover
