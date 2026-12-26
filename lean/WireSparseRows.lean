import WireLargeSignals

open Finset Matrix

namespace FourierEndpoint.WireNetwork

variable {K I O : Type} [Field K] [DecidableEq K] [Fintype I] [Fintype O]

def RowUncertainty (M : Matrix O I K) : Prop :=
  ∀ c : O → K, c ≠ 0 → Fintype.card I ≤ nnz c * nnz (c ᵥ* M)

theorem row_uncertainty_of_subrank (M : Matrix O I K)
    (hr : ∀ (s : Finset O) (t : Finset I), s.card * t.card ≤ Fintype.card I *
      (M.submatrix ((↑) : s → O) ((↑) : t → I)).rank) : RowUncertainty M := by
  classical
  intro c hc
  let s := nz c
  let t := (nz (c ᵥ* M))ᶜ
  let A := M.submatrix ((↑) : s → O) ((↑) : t → I)
  have hl : A.rank < s.card := by
    by_contra! h
    have he : A.rank = Fintype.card s :=
      A.rank_le_card_height.antisymm (by rwa [Fintype.card_coe])
    have hi : LinearIndependent K A.row := by
      rw [linearIndependent_iff_card_eq_finrank_span,Set.finrank,
        ← Matrix.rank_eq_finrank_span_row,he]
    have hz : (fun o : s => c o.val) ᵥ* A = (0: ↥s → K) ᵥ* A := by
      rw [Matrix.zero_vecMul]
      ext i
      have h0 : (c ᵥ* M) i.val = 0 :=
        not_not.mp (mt (mem_nz ..).mpr (mem_compl.mp i.property))
      refine Eq.trans ?_ h0
      apply Fintype.sum_of_injective ((↑) : s → O) Subtype.val_injective
      · intro o ho
        have hn : o ∉ s := fun hs => ho ⟨⟨o,hs⟩,rfl⟩
        rw [not_not.mp (mt (mem_nz ..).mpr hn),zero_mul]
      · exact fun _ => rfl
    have heq := Matrix.vecMul_injective_iff.mpr hi hz
    apply hc
    ext o
    by_cases ho : o ∈ s
    · exact congrFun heq ⟨o,ho⟩
    exact not_not.mp (mt (mem_nz ..).mpr ho)
  have hs := hr s t
  have hu : t.card + nnz (c ᵥ* M) = Fintype.card I := by
    simp only [t,nnz,card_compl]
    exact Nat.sub_add_cancel (card_le_univ _)
  change s.card * t.card ≤ Fintype.card I * A.rank at hs
  change _ ≤ s.card * _
  nlinarith only [hs, Nat.mul_le_mul_left (Fintype.card I) (show A.rank+1 ≤ s.card from hl),
    congrArg (s.card * ·) hu]

namespace SparseRows

theorem nnz_sub (a b : I → K) : nnz (a-b) ≤ nnz a + nnz b := by
  classical
  refine (card_le_card ?_).trans (card_union_le (nz a) (nz b))
  intro i hi
  rw [mem_union,mem_nz,mem_nz]
  by_contra! h
  exact (mem_nz ..).mp hi (by rw [Pi.sub_apply,h.1,h.2,sub_zero])

theorem nnz_add (a b : I → K) : nnz (a+b) ≤ nnz a + nnz b := by
  have h := nnz_sub a (-b)
  simpa [nnz,nz] using h

theorem nnz_smul (c : K) (v : I → K) : nnz (c • v) ≤ nnz v := by
  apply card_le_card
  intro i hi
  exact (mem_nz ..).mpr fun h => (mem_nz ..).mp hi (by rw [Pi.smul_apply,h,smul_zero])

theorem nnz_single [DecidableEq O] (o : O) : nnz (Pi.single o (1:K)) = 1 := by
  have h : nz (Pi.single o (1:K)) = {o} := by
    ext i
    simp [mem_nz,Pi.single_apply]
  rw [nnz,h,card_singleton]

end SparseRows
end FourierEndpoint.WireNetwork
