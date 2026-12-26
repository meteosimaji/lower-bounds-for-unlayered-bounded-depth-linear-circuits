import WireMarked
import Mathlib.Algebra.MonoidAlgebra.Support

open Finset

namespace FourierEndpoint.WireNetwork.Marked

variable {d : ℕ} {K : Type} [Field K]

noncomputable def reciprocal (t : Tag d) : ℝ := (∏ h, (t h : ℝ))⁻¹

noncomputable def tagMass (x : MonoidAlgebra K (Tag d)) : ℝ :=
  ∑ t ∈ x.coeff.support, reciprocal t

theorem reciprocal_nonneg (t : Tag d) : 0 ≤ reciprocal t := by
  unfold reciprocal
  positivity

theorem reciprocal_mul (s t : Tag d) :
    reciprocal (s * t) = reciprocal s * reciprocal t := by
  simp [reciprocal,Pi.mul_apply,prod_mul_distrib,mul_comm]

theorem mass_zero : tagMass (0 : MonoidAlgebra K (Tag d)) = 0 := by
  simp [tagMass]

theorem mass_single (s : Tag d) (r : K) : tagMass (MonoidAlgebra.single s r) ≤ reciprocal s := by
  unfold tagMass
  rw [MonoidAlgebra.coeff_single]
  simpa only [sum_singleton] using sum_le_sum_of_subset_of_nonneg
    (f:=reciprocal) (Finsupp.support_single_subset (a:=s) (b:=r))
    (fun t _ _ => reciprocal_nonneg t)

theorem mass_add (x y : MonoidAlgebra K (Tag d)) :
    tagMass (x+y) ≤ tagMass x + tagMass y := by
  unfold tagMass
  rw [MonoidAlgebra.coeff_add,← sum_union_inter]
  refine le_trans (sum_le_sum_of_subset_of_nonneg Finsupp.support_add
      (fun t _ _ => reciprocal_nonneg t)) ?_
  exact le_add_of_nonneg_right (sum_nonneg fun t _ => reciprocal_nonneg t)

theorem mass_sum {α : Type*} (s : Finset α) (f : α → MonoidAlgebra K (Tag d)) :
    tagMass (∑ a ∈ s, f a) ≤ ∑ a ∈ s, tagMass (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mass_zero]
  | @insert a s h ih =>
    rw [sum_insert h, sum_insert h]
    exact (mass_add _ _).trans (add_le_add le_rfl ih)

theorem mass_shift {s : Tag d} (hs : ∀ h, 0 < s h) (r : K)
    (x : MonoidAlgebra K (Tag d)) :
    tagMass (MonoidAlgebra.single s r * x) ≤ reciprocal s * tagMass x := by
  have inj : Function.Injective (s * ·) := by
    intro a b h
    funext i
    exact Nat.eq_of_mul_eq_mul_left (hs i) (congrFun h i)
  unfold tagMass
  refine le_trans (sum_le_sum_of_subset_of_nonneg
    (MonoidAlgebra.support_coeff_single_mul_subset x r s) (fun t _ _ => reciprocal_nonneg t)) ?_
  rw [sum_image inj.injOn,mul_sum]
  exact le_of_eq (sum_congr rfl fun t _ => reciprocal_mul s t)

theorem tag_add {x y : MonoidAlgebra K (Tag d)} {t : Tag d}
    (h : t ∈ (x+y).coeff.support) : t ∈ x.coeff.support ∨ t ∈ y.coeff.support := by
  rw [MonoidAlgebra.coeff_add] at h
  exact mem_union.mp (Finsupp.support_add h)

theorem tag_sum {α : Type*} {s : Finset α} {f : α → MonoidAlgebra K (Tag d)}
    {t : Tag d} (h : t ∈ (∑ i ∈ s, f i).coeff.support) :
    ∃ i ∈ s, t ∈ (f i).coeff.support := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at h
  | @insert a s ha ih =>
    rw [sum_insert ha] at h
    rcases tag_add h with z | z
    · exact ⟨a, mem_insert_self _ _, z⟩
    · obtain ⟨j,hj,hf⟩ := ih z
      exact ⟨j,mem_insert_of_mem hj,hf⟩

theorem tag_single {s t : Tag d} {r : K}
    (h : t ∈ (MonoidAlgebra.single s r).coeff.support) : t = s ∧ r ≠ 0 := by
  rw [MonoidAlgebra.coeff_single] at h
  exact ⟨mem_singleton.mp (Finsupp.support_single_subset h),by rintro rfl; simp at h⟩

theorem tag_shift {s t : Tag d} {r : K} {x : MonoidAlgebra K (Tag d)}
    (h : t ∈ (MonoidAlgebra.single s r * x).coeff.support) :
    r ≠ 0 ∧ ∃ u ∈ x.coeff.support, s * u = t := by
  exact ⟨by rintro rfl; simp at h,
    mem_image.mp (MonoidAlgebra.support_coeff_single_mul_subset x r s h)⟩

end FourierEndpoint.WireNetwork.Marked
