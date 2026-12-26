import WireSeparator
import WireGramMain

namespace FourierEndpoint.WireNetwork

open Finset Spectral

variable {K I O J V W : Type} [Field K] [DecidableEq K] [Fintype I] [Fintype O] {d e : ℕ}

namespace Net

variable (G : Net K I O V d)

theorem separator_rank_lower (hd : 2 ≤ d) {U B : Finset V} {L : V → Prop}
    (sep : G.Separates U B L) :
    (d : ℝ) * Phi K d (G.transfer U) ≤
      (G.wires U : ℝ) + ∑ h, (G.separatorCost U B h : ℝ) := by
  classical
  exact G.price_separator_rank hd _ (canonical_cap K hd) sep

theorem separator_lower (hd : 2 ≤ d) {U B : Finset V} {L : V → Prop}
    (sep : G.Separates U B L) :
    (d : ℝ) * Phi K d (G.transfer U) ≤ (G.wires U : ℝ) + ((d : ℝ)-2) * B.card := by
  classical
  exact G.price_separator hd _ (canonical_cap K hd) sep

variable [Fintype V] [DecidableEq I]

theorem series_support_lower [Fintype J] [Fintype W] (F : Net K J I W e) (z : I → K) :
    ((e : ℝ) + d) * Phi K (e+d) (G.transfer univ * Matrix.diagonal z * F.transfer univ) ≤
      (G.wires univ : ℝ) + F.wires univ +
        ((e : ℝ) + d - 2) * ↑(min (min (Fintype.card J) (Fintype.card O)) (nnz z)) := by
  rcases le_total (min (Fintype.card J) (Fintype.card O)) (nnz z) with le | le
  · rw [min_eq_left le]
    exact G.series_lower F z
  rw [min_eq_right le]
  have hp := G.depth
  have hq := F.depth
  have bound := (G.series F z).separator_lower (by omega) (G.series_separates F z univ)
  rw [series_transfer, Nat.cast_add, card_seriesCut] at bound
  exact bound.trans (add_le_add (by exact_mod_cast G.series_wires F z) le_rfl)

theorem gram_support_lower (z : I → K) :
    (d : ℝ) * Phi K (2*d) (G.transfer univ * Matrix.diagonal z * (G.transfer univ).transpose) ≤
      (G.wires univ : ℝ) + ((d : ℝ) - 1) * ↑(min (Fintype.card O) (nnz z)) := by
  have bound := G.series_support_lower G.reversed z
  rw [G.reversed_transfer, G.reversed_wires, min_self, ← two_mul d] at bound
  linarith only [bound]

omit [DecidableEq I] in
theorem gram_transpose_support_lower [DecidableEq O] (z : O → K) :
    (d : ℝ) * Phi K (2*d) ((G.transfer univ).transpose * Matrix.diagonal z * G.transfer univ) ≤
      (G.wires univ : ℝ) + ((d : ℝ) - 1) * ↑(min (Fintype.card I) (nnz z)) := by
  have bound := G.reversed.gram_support_lower z
  rwa [G.reversed_transfer, Matrix.transpose_transpose, G.reversed_wires] at bound

end Net

namespace Unleveled

variable [Fintype V] [DecidableEq I] (G : Unleveled K I O V)

theorem series_support_lower [Fintype J] [Fintype W] (F : Unleveled K J I W)
    (hg : G.DepthAtMost d) (hf : F.DepthAtMost e) {M : Matrix O I K} {N : Matrix I J K}
    (hm : G.Computes M) (hn : F.Computes N) (z : I → K) :
    ((e : ℝ) + d) * Phi K (e+d) (M * Matrix.diagonal z * N) ≤
      (G.wires : ℝ) + F.wires +
        ((e : ℝ) + d - 2) * ↑(min (min (Fintype.card J) (Fintype.card O)) (nnz z)) := by
  classical
  have bound := (G.normalize hg).series_support_lower (F.normalize hf) z
  rw [G.normalize_transfer hg hm, F.normalize_transfer hf hn] at bound
  exact bound.trans (add_le_add (add_le_add (Nat.cast_le.mpr (G.normalize_wires hg))
    (Nat.cast_le.mpr (F.normalize_wires hf))) le_rfl)

theorem gram_support_lower (hg : G.DepthAtMost d) {M : Matrix O I K}
    (hm : G.Computes M) (z : I → K) :
    (d : ℝ) * Phi K (2*d) (M * Matrix.diagonal z * M.transpose) ≤
      (G.wires : ℝ) + ((d : ℝ) - 1) * ↑(min (Fintype.card O) (nnz z)) := by
  classical
  have bound := (G.normalize hg).gram_support_lower z
  rw [G.normalize_transfer hg hm] at bound
  exact bound.trans (add_le_add (Nat.cast_le.mpr (G.normalize_wires hg)) le_rfl)

omit [DecidableEq I] in
theorem gram_transpose_support_lower [DecidableEq O] (hg : G.DepthAtMost d)
    {M : Matrix O I K} (hm : G.Computes M) (z : O → K) :
    (d : ℝ) * Phi K (2*d) (M.transpose * Matrix.diagonal z * M) ≤
      (G.wires : ℝ) + ((d : ℝ) - 1) * ↑(min (Fintype.card I) (nnz z)) := by
  classical
  have bound := (G.normalize hg).gram_transpose_support_lower z
  rw [G.normalize_transfer hg hm] at bound
  exact bound.trans (add_le_add (Nat.cast_le.mpr (G.normalize_wires hg)) le_rfl)

end Unleveled

end FourierEndpoint.WireNetwork
