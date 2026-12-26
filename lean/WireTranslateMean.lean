import WireLocalCross
import Mathlib.Analysis.Real.Sqrt

open Finset

namespace FourierEndpoint.WireNetwork.LocalBlock

open Marked

variable {K J G X Y I O : Type} [Field K] [DecidableEq K] [Group G] [Fintype G]
    [Fintype J] [Fintype X] [Fintype Y] [Fintype I] [Fintype O] [Nonempty I] [Nonempty O]

theorem Orbit.mean_submatrix (A : Orbit G X) (Q : Matrix X J K) (f : I → X) :
    (∑ g, mean (Q.submatrix (A.perm g ∘ f) id)) = Fintype.card G * mean Q := by
  unfold mean
  rw [← sum_div]
  have h : (∑ g, (entries (Q.submatrix (A.perm g ∘ f) id):ℝ)) =
      Fintype.card I * (Fintype.card G * mean Q) := by
    change (∑ g, (↑(∑ x, nnz (Q (A.perm g (f x)))) : ℝ)) = _
    simp_rw [Nat.cast_sum]
    rw [sum_comm]
    simp only [A.sum_row,sum_const,card_univ,nsmul_eq_mul]
  rw [h,mul_div_cancel_left₀ _ (by positivity : (Fintype.card I : ℝ) ≠ 0)]
  rfl

theorem simultaneous_means (U : Orbit G X) (V : Orbit G Y)
    (Q : Matrix X J K) (A : Matrix J Y K) (f : I → X) (h : O → Y) :
    ∃ g : G, mean (Q.submatrix (U.perm g ∘ f) id) *
      mean (A.transpose.submatrix (V.perm g ∘ h) id) ≤ mean Q * mean A.transpose := by
  let a g := mean (Q.submatrix (U.perm g ∘ f) id)
  let b g := mean (A.transpose.submatrix (V.perm g ∘ h) id)
  by_contra! hc
  have hx : (∑ _ : G, Real.sqrt (mean Q * mean A.transpose)) <
      ∑ g, Real.sqrt (a g) * Real.sqrt (b g) := by
    apply sum_lt_sum_of_nonempty univ_nonempty
    intro g _
    rw [← Real.sqrt_mul (show 0 ≤ a g from mean_nonneg _)]
    exact Real.sqrt_lt_sqrt (mul_nonneg (mean_nonneg _) (mean_nonneg _)) (hc g)
  have hb := Real.sum_sqrt_mul_sqrt_le univ (f:=a) (g:=b)
    (fun _ => mean_nonneg _) (fun _ => mean_nonneg _)
  have t := hx.trans_le hb
  unfold a b at t
  rw [sum_const,card_univ,nsmul_eq_mul,U.mean_submatrix,V.mean_submatrix,
      Real.sqrt_mul (mean_nonneg Q),Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by positivity)] at t
  have eq := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) (Fintype.card G))
  apply t.not_ge
  exact le_of_eq (by linear_combination Real.sqrt (mean Q) * Real.sqrt (mean A.transpose) * eq)

end FourierEndpoint.WireNetwork.LocalBlock
