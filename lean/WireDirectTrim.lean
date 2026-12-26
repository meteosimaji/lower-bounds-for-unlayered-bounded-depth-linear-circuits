import WireTwoVolume
import WireDegreeGram

open Finset

namespace FourierEndpoint.WireNetwork.Marked

variable {I O K J : Type} [Field K] [DecidableEq K]
    [Fintype I] [Fintype O] [Fintype J]

omit [DecidableEq K] [Fintype I] [Fintype O] in
theorem split_inner (Q : Matrix O J K) (A : Matrix J I K) [DecidableEq J]
    (s : Finset J) :
    Q*A = Q.submatrix id ((↑) : ↥sᶜ → J) * A.submatrix ((↑) : ↥sᶜ → J) id +
      Q.submatrix id ((↑) : s → J) * A.submatrix ((↑) : s → J) id := by
  ext o i
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.submatrix_apply, id_eq]
  rw [← sum_subtype sᶜ (p:=fun j => j ∈ sᶜ) (fun _ => Iff.rfl) (fun j => Q o j * A j i),
    ← sum_subtype s (p:=fun j => j ∈ s) (fun _ => Iff.rfl) (fun j => Q o j * A j i)]
  exact (sum_compl_add_sum s _).symm

theorem split_rows (A : Matrix J I K) [DecidableEq J] (s : Finset J) :
    entries (A.submatrix ((↑) : ↥sᶜ → J) id) + entries (A.submatrix ((↑) : s → J) id) =
      entries A := by
  change (∑ j : ↥sᶜ, nnz (A j.val)) + ∑ j : s, nnz (A j.val) = _
  rw [← sum_subtype sᶜ (p:=fun j => j ∈ sᶜ) (fun _ => Iff.rfl) (fun j => nnz (A j)),
    ← sum_subtype s (p:=fun j => j ∈ s) (fun _ => Iff.rfl) (fun j => nnz (A j))]
  exact sum_compl_add_sum _ _

theorem collapse (Q : Matrix O J K) (A : Matrix J I K)
    (hl : ∀ j, nnz (Q.transpose j) ≤ 1) : entries (Q*A) ≤ entries A := by
  classical
  have h := entries_weighted_pair Q A.transpose (fun _ => 1)
  rw [Matrix.transpose_transpose, Matrix.diagonal_one, Matrix.mul_one] at h
  refine h.trans (sum_le_sum fun j _ => ?_)
  simpa using Nat.mul_le_mul_right (nnz (A j)) (hl j)

theorem trim (D : Matrix O I K) (Q : Matrix O J K) (A : Matrix J I K) :
    ∃ (J' : Type) (_ : Fintype J') (D' : Matrix O I K) (Q' : Matrix O J' K)
        (A' : Matrix J' I K),
      (∀ j, 2 ≤ nnz (Q'.transpose j)) ∧ D' + Q'*A' = D + Q*A ∧
      entries D' + entries Q' + entries A' ≤ entries D + entries Q + entries A := by
  classical
  let s := univ.filter fun j => 2 ≤ nnz (Q.transpose j)
  let L := Q.submatrix id ((↑) : ↥sᶜ → J)
  let B := A.submatrix ((↑) : ↥sᶜ → J) id
  let R := Q.submatrix id ((↑) : s → J)
  let C := A.submatrix ((↑) : s → J) id
  have hl (j : ↥sᶜ) : nnz (L.transpose j) ≤ 1 := by
    have h := mem_compl.mp j.property
    simp only [s,mem_filter,mem_univ,true_and] at h
    exact Nat.le_of_lt_succ (not_le.mp h)
  have hq : entries R ≤ entries Q := by
    rw [← entries_transpose R, ← entries_transpose Q]
    exact (Nat.le_add_left _ _).trans (split_rows Q.transpose s).le
  have ha : entries B + entries C = entries A := split_rows A s
  have hc := (entries_add D (L*B)).trans (Nat.add_le_add_left (collapse L B hl) _)
  refine ⟨s,inferInstance,D+L*B,R,C,fun j => (mem_filter.mp j.property).2,?_,?_⟩
  · rw [split_inner Q A s, ← add_assoc]
  omega

end FourierEndpoint.WireNetwork.Marked
