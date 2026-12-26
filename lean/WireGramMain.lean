import WireGram
import WireSharpMain

namespace FourierEndpoint.WireNetwork

open Finset Spectral

variable {K I O J V W : Type} [Field K] [DecidableEq K] [Fintype I] [Fintype O] {d e : ℕ}

namespace Net

variable (G : Net K I O V d)

theorem lower_of_skip_rank_zero (U : Finset V) (h : Fin (d-1))
    (h0 : (G.skipMatrix U h).rank = 0) :
    (d : ℝ) * Phi K d (G.transfer U) ≤
      (G.wires U : ℝ) + ((d : ℝ) - 2) * ↑(min (Fintype.card I) (Fintype.card O)) := by
  classical
  have hd : 2 ≤ d := by have := h.isLt; omega
  exact (G.rank_error_lower hd U).trans (add_le_add le_rfl (G.skipCost_sum_le_of_zero U h h0))

variable [Fintype V] [DecidableEq I]

theorem series_lower [Fintype J] [Fintype W] (F : Net K J I W e) (z : I → K) :
    ((e : ℝ) + d) * Phi K (e+d) (G.transfer univ * Matrix.diagonal z * F.transfer univ) ≤
      (G.wires univ : ℝ) + F.wires univ +
        ((e : ℝ) + d - 2) * ↑(min (Fintype.card J) (Fintype.card O)) := by
  have := G.depth
  have := F.depth
  let h : Fin (e+d-1) := ⟨e-1, by omega⟩
  have bound := (G.series F z).lower_of_skip_rank_zero univ h
    (G.series_skip_rank F z univ h rfl)
  rw [series_transfer, Nat.cast_add] at bound
  exact bound.trans (add_le_add (by exact_mod_cast G.series_wires F z) le_rfl)

theorem gram_lower (z : I → K) :
    (d : ℝ) * Phi K (2*d) (G.transfer univ * Matrix.diagonal z * (G.transfer univ).transpose) ≤
      (G.wires univ : ℝ) + ((d : ℝ) - 1) * Fintype.card O := by
  have := G.depth
  let h : Fin (2*d-1) := ⟨d-1, by omega⟩
  have bound := (G.gramNet z).lower_of_skip_rank_zero univ h (G.gram_skip_rank z univ h rfl)
  rw [gram_transfer, Nat.cast_mul, Nat.cast_ofNat, min_self] at bound
  have wires : ((G.gramNet z).wires univ : ℝ) ≤ 2 * (G.wires univ : ℝ) := by
    exact_mod_cast G.gram_wires z
  linarith only [bound, wires]

omit [DecidableEq I] in
theorem gram_transpose_lower [DecidableEq O] (z : O → K) :
    (d : ℝ) * Phi K (2*d) ((G.transfer univ).transpose * Matrix.diagonal z * G.transfer univ) ≤
      (G.wires univ : ℝ) + ((d : ℝ) - 1) * Fintype.card I := by
  have bound := G.reversed.gram_lower z
  rwa [G.reversed_transfer, Matrix.transpose_transpose, G.reversed_wires] at bound

end Net

namespace Unleveled

variable [Fintype V] [DecidableEq I] (G : Unleveled K I O V)

theorem series_lower [Fintype J] [Fintype W] (F : Unleveled K J I W)
    (hg : G.DepthAtMost d) (hf : F.DepthAtMost e) {M : Matrix O I K} {N : Matrix I J K}
    (hm : G.Computes M) (hn : F.Computes N) (z : I → K) :
    ((e : ℝ) + d) * Phi K (e+d) (M * Matrix.diagonal z * N) ≤
      (G.wires : ℝ) + F.wires +
        ((e : ℝ) + d - 2) * ↑(min (Fintype.card J) (Fintype.card O)) := by
  classical
  have bound := (G.normalize hg).series_lower (F.normalize hf) z
  rw [G.normalize_transfer hg hm, F.normalize_transfer hf hn] at bound
  exact bound.trans (add_le_add (add_le_add (Nat.cast_le.mpr (G.normalize_wires hg))
    (Nat.cast_le.mpr (F.normalize_wires hf))) le_rfl)

theorem gram_lower (hg : G.DepthAtMost d) {M : Matrix O I K} (hm : G.Computes M) (z : I → K) :
    (d : ℝ) * Phi K (2*d) (M * Matrix.diagonal z * M.transpose) ≤
      (G.wires : ℝ) + ((d : ℝ) - 1) * Fintype.card O := by
  classical
  have bound := (G.normalize hg).gram_lower z
  rw [G.normalize_transfer hg hm] at bound
  exact bound.trans (add_le_add (Nat.cast_le.mpr (G.normalize_wires hg)) le_rfl)

omit [DecidableEq I] in
theorem gram_transpose_lower [DecidableEq O] (hg : G.DepthAtMost d)
    {M : Matrix O I K} (hm : G.Computes M) (z : O → K) :
    (d : ℝ) * Phi K (2*d) (M.transpose * Matrix.diagonal z * M) ≤
      (G.wires : ℝ) + ((d : ℝ) - 1) * Fintype.card I := by
  classical
  have bound := (G.normalize hg).gram_transpose_lower z
  rw [G.normalize_transfer hg hm] at bound
  exact bound.trans (add_le_add (Nat.cast_le.mpr (G.normalize_wires hg)) le_rfl)

end Unleveled

end FourierEndpoint.WireNetwork
