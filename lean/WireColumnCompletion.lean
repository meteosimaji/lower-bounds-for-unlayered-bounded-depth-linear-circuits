import WireColumnBudget

open Finset

namespace FourierEndpoint.WireNetwork.Marked

variable {K I O J : Type} [Field K] [Fintype O] [Fintype J]

theorem complete_columns (D : Matrix O I K) (Q : Matrix O J K) :
    ∃ (E : Type) (_ : Fintype E) (V : Matrix O (J ⊕ E) K) (Y : Matrix (J ⊕ E) I K),
      Q.rank + Fintype.card E = Fintype.card O ∧
      (∀ o j, V o (.inl j) = Q o j) ∧ D = V * Y := by
  let U := Submodule.span K (Set.range Q.col)
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl U
  let E := Fin (Module.finrank K W)
  let B : E → (O → K) := W.subtype ∘ (Module.finBasis K W)
  have hB : Submodule.span K (Set.range B) = W := by
    rw [show B = W.subtype ∘ (Module.finBasis K W) from rfl,
      Set.range_comp, ← Submodule.map_span, Module.Basis.span_eq, Submodule.map_subtype_top]
  let f : J ⊕ E → O → K := Sum.elim Q.col B
  have hf : Set.range f = Set.range Q.col ∪ Set.range B := by
    ext u
    constructor
    · rintro ⟨j | e, rfl⟩
      · exact .inl (Set.mem_range_self j)
      · exact .inr (Set.mem_range_self e)
    rintro (⟨j, rfl⟩ | ⟨e, rfl⟩)
    · exact ⟨.inl j, rfl⟩
    · exact ⟨.inr e, rfl⟩
  have hx (i : I) : D.col i ∈ Submodule.span K (Set.range f) := by
    rw [hf, Submodule.span_union, hB, show Submodule.span K (Set.range Q.col) = U from rfl,
      hW.sup_eq_top]
    trivial
  choose v hv using fun i => (Submodule.mem_span_range_iff_exists_fun K).mp (hx i)
  refine ⟨E, inferInstance, Matrix.of fun o j => f j o, Matrix.of fun j i => v i j, ?_,
    fun _ _ => rfl, ?_⟩
  · rw [Matrix.rank_eq_finrank_span_cols, Fintype.card_fin,
      Submodule.finrank_add_eq_of_isCompl hW, Module.finrank_pi]
  ext o i
  have h := congrFun (hv i) o
  rw [Finset.sum_apply] at h
  simpa only [Matrix.mul_apply, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply,
    mul_comm] using h.symm

end FourierEndpoint.WireNetwork.Marked
