import WireMarkedRank

open Finset

namespace FourierEndpoint.WireNetwork.Marked

variable {K I O : Type} [Field K] [Fintype I]

theorem column_span (M : Matrix O I K) :
    ∃ (J : Type) (_ : Fintype J) (a : J → I) (V : Matrix J I K),
      Fintype.card J = M.rank ∧ (M.submatrix id a) * V = M := by
  classical
  obtain ⟨J,a,ha,he,hi⟩ := exists_linearIndependent' K M.col
  let := Fintype.ofInjective a ha
  have hc : Fintype.card J = M.rank := by
    rw [Matrix.rank_eq_finrank_span_cols,← he]
    exact (Module.finrank_eq_card_basis (Module.Basis.span hi)).symm
  have hx (i : I) : M.col i ∈ Submodule.span K (Set.range (M.col ∘ a)) := by
    rw [he]
    exact Submodule.subset_span (Set.mem_range_self i)
  choose v hv using fun i => (Submodule.mem_span_range_iff_exists_fun K).mp (hx i)
  refine ⟨J,inferInstance,a,Matrix.of (fun j i => v i j),hc,?_⟩
  ext o i
  have h := congrFun (hv i) o
  rw [Finset.sum_apply] at h
  simpa only [Matrix.mul_apply,Matrix.submatrix_apply,Matrix.of_apply,id_eq,
    Pi.smul_apply,Function.comp_apply,smul_eq_mul,Matrix.col_apply,mul_comm] using h

theorem rank_kronecker_le {I' O' : Type} [Fintype I']
    (M : Matrix O I K) (N : Matrix O' I' K) :
    (Matrix.kronecker M N).rank ≤ M.rank * N.rank := by
  obtain ⟨J,_,a,V,hc,hv⟩ := column_span M
  obtain ⟨L,_,b,W,hd,hw⟩ := column_span N
  nth_rw 1 [← hv,← hw]
  unfold Matrix.kronecker
  rw [Matrix.mul_kronecker_mul,← hc,← hd,← Fintype.card_prod]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)

end FourierEndpoint.WireNetwork.Marked
