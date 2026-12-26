import WireSupportLift
import WireQueryAny

namespace FourierEndpoint.WireNetwork.SupportLift

open Spectral PartialMatch

variable {K J : Type} [Field K] [DecidableEq K] [Fintype K] [Fintype J]
  {p r n a k t u : ℕ} [ExpChar K p]

theorem disjointness_support (hp : 1 ≤ p) (hc : Fintype.card K = p^r)
    {Q : Matrix (Bits n) J K} {A : Matrix J (Bits n) K}
    (hs : ∀ x y, (Q*A) x y ≠ 0 ↔ ∀ i, y i = 0 ∨ x i = 0)
    (ht : ∀ x, nnz (Q x) ≤ t) (hu : ∀ y, nnz (A.transpose y) ≤ u) :
    ((2:ℝ)^n)^((Real.sqrt 5 - 2)/2) ≤ ((u:ℝ)*t)^(r*(p-1)) := by
  have hm (x y) : (if (Q*A) x y = 0 then 0 else 1) = disjointnessMatrix n K x y := by
    simp only [disjointnessMatrix,Matrix.of_apply,← hs x y, Ne,ite_not]
  obtain ⟨_,_,eq,hl,hr⟩ := from_support hp hc hm ht hu
  simpa only [Nat.cast_pow,mul_pow] using disjointness_degree_product_all eq hl hr

theorem partial_support (hp : 1 ≤ p) (hc : Fintype.card K = p^r)
    {Q : Matrix (Bits n) J K} {A : Matrix J (Query n k) K}
    (hs : ∀ x q, (Q*A) x q ≠ 0 ↔ ∀ i : ↥q.1.val, x i.val = q.2 i)
    (ht : ∀ x, nnz (Q x) ≤ t) (hu : ∀ q, nnz (A.transpose q) ≤ u)
    (ha : a ≤ n) (hk : k ≤ n) (h : a ≤ 2*k) :
    (4:ℝ)^(n-k) * (((2:ℝ)^a) ^ exponent 3)^3 ≤
      64 * ((4:ℝ)^(n-k) * 2^a + 5^a) * ((2:ℝ)^a*((u:ℝ)*t)^(r*(p-1)))^2 := by
  have hm (x q) : (if (Q*A) x q = 0 then 0 else 1) = table n k K x q := by
    simp only [table,Matrix.of_apply,← hs x q,Ne,ite_not]
  obtain ⟨_,_,eq,hl,hr⟩ := from_support hp hc hm ht hu
  refine (mask_bound_all eq hl hr ha hk h).trans_eq ?_
  push_cast
  ring

end FourierEndpoint.WireNetwork.SupportLift
