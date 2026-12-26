import WireBinaryCost
import WireRowBudget

open Finset OAI.LinearAlgebra.FiniteFourier

namespace FourierEndpoint.WireNetwork

variable {I O V K : Type} {d : ℕ} [Field K] [DecidableEq K]
    [Fintype I] [Fintype V] [Fintype O]

namespace Net

variable (C : Net K I O V d)

theorem residual_active :
    (C.transfer univ - C.direct).rank ≤ C.activeCount := by
  let B := {C with direct := 0}
  have h : B.transfer univ = C.transfer univ - C.direct := by
    ext o i
    simp [B,transfer]
  have he : B.directRows = 0 := by simp [B,directRows,nnz,nz]
  have hr := B.rank_active
  rw [h,he,add_zero] at hr
  exact hr

theorem binary_residual (hn : ∀ o, 0 < nnz (C.transfer univ o)) :
    complexity (C.transfer univ) + Fintype.card O + (C.transfer univ - C.direct).rank ≤
      C.wires univ :=
  (Nat.add_le_add_left C.residual_active _).trans (C.binary_cost hn)

theorem binary_rank (hn : ∀ o, 0 < nnz (C.transfer univ o)) :
    complexity (C.transfer univ) + Fintype.card O + (C.transfer univ).rank ≤
      C.wires univ + C.direct.rank := by
  have h : (C.transfer univ - C.direct + C.direct).rank ≤
      (C.transfer univ - C.direct).rank + C.direct.rank := by
    rw [Matrix.rank,Matrix.mulVecLin_add]
    exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
      (Submodule.finrank_add_le_finrank_add_finrank _ _)
  rw [sub_add_cancel] at h
  have := C.binary_residual hn
  omega

end Net

namespace Unleveled

variable (G : Unleveled K I O V)

theorem binary_residual (hd : G.DepthAtMost d) {M : Matrix O I K} (hm : G.Computes M)
    (hn : ∀ o, 0 < nnz (M o)) :
    complexity M + Fintype.card O + (M - G.direct).rank ≤ G.wires := by
  rw [← G.fullLevels_transfer hd hm] at hn ⊢
  exact (G.fullLevels hd).binary_residual hn

theorem binary_rank (hd : G.DepthAtMost d) {M : Matrix O I K} (hm : G.Computes M)
    (hn : ∀ o, 0 < nnz (M o)) :
    complexity M + Fintype.card O + M.rank ≤ G.wires + G.direct.rank := by
  rw [← G.fullLevels_transfer hd hm] at hn ⊢
  exact (G.fullLevels hd).binary_rank hn

end Unleveled

end FourierEndpoint.WireNetwork
