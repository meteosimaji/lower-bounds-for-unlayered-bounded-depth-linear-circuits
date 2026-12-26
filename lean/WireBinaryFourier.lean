import WireBinaryRank
import WireFourierDistance

open Finset OAI.LinearAlgebra.FiniteFourier

namespace FourierEndpoint.WireNetwork

variable {G K V : Type} [Field K] [DecidableEq K] [AddCommGroup G] [Fintype G]
    [Fintype V] {d : ℕ}

theorem character_row_pos (χ : Character G K) : 0 < nnz (fourierMatrix G K χ) :=
  card_pos.mpr ⟨0,(mem_nz ..).mpr (character_nonzero χ _)⟩

theorem fourier_binary (h : Admissible G K)
    (C : Unleveled K G (Character G K) V) (hd : C.DepthAtMost d)
    (hm : C.Computes (fourierMatrix G K)) :
    complexity (fourierMatrix G K) + Fintype.card G + C.activeCount ≤ C.wires := by
  have hh := C.binary_cost hd hm character_row_pos
  rwa [card_character _ _ h] at hh

theorem fourier_binary_residual (h : Admissible G K)
    (C : Unleveled K G (Character G K) V) (hd : C.DepthAtMost d)
    (hm : C.Computes (fourierMatrix G K)) :
    complexity (fourierMatrix G K) + Fintype.card G +
      (fourierMatrix G K - C.direct).rank ≤ C.wires := by
  have hh := C.binary_residual hd hm character_row_pos
  rwa [card_character _ _ h] at hh

theorem fourier_binary_rank (h : Admissible G K)
    (C : Unleveled K G (Character G K) V) (hd : C.DepthAtMost d)
    (hm : C.Computes (fourierMatrix G K)) :
    complexity (fourierMatrix G K) + 2 * Fintype.card G ≤ C.wires + C.direct.rank := by
  have hh := C.binary_rank hd hm character_row_pos
  rw [card_character _ _ h,character_rank h] at hh
  rwa [two_mul,← add_assoc]

theorem fourier_binary_indirect (h : Admissible G K)
    (C : Unleveled K G (Character G K) V) (hd : C.DepthAtMost d)
    (hm : C.Computes (fourierMatrix G K)) (hz : C.direct = 0) :
    complexity (fourierMatrix G K) + 2 * Fintype.card G ≤ C.wires := by
  have hh := fourier_binary_rank h C hd hm
  rwa [hz,Matrix.rank_zero,add_zero] at hh

end FourierEndpoint.WireNetwork
