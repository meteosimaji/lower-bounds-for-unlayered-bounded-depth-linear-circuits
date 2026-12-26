import WireFrontierRate
import WireFourierRate

namespace FourierEndpoint.WireNetwork

open OAI.LinearAlgebra.FiniteFourier

variable {G K I O V : Type} [Field K] [DecidableEq K] [Fintype I] [Fintype O]
    [Fintype V] [AddCommGroup G] [Fintype G] {d q : ℕ}

theorem Unleveled.frontier_rate (C : Unleveled K I O V)
    (hd : C.DepthAtMost d) {M : Matrix O I K} (hm : C.Computes M)
    (hn : 5 ≤ Fintype.card I) (hq : (2*q+1)*(2*(q+1)) < Fintype.card I)
    (hc : Fintype.card I = Fintype.card O)
    (hf : ∀ o i, M o i ≠ 0) (hr : M.rank = Fintype.card I)
    (hs : RowDistance M 5) (ht : RowDistance M.transpose 5)
    (hu : RowUncertainty M) :
    (13*q+7) * Fintype.card I ≤ (3*q+2) * C.wires + 10*q+5 := by
  classical
  rw [← C.normalize_transfer hd hm] at hf hr hs ht hu
  refine ((C.normalize hd).frontier_rate hn hq hc hf hr hs ht hu).trans ?_
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (C.normalize_wires hd)) _) _

theorem character_uncertainty (h : Admissible G K) :
    RowUncertainty (fourierMatrix G K) :=
  row_uncertainty_of_subrank _ (character_subrank h)

theorem fourier_frontier (h : Admissible G K) (hn : 9 ≤ Fintype.card G)
    (hq : (2*q+1)*(2*(q+1)) < Fintype.card G)
    (C : Unleveled K G (Character G K) V) (hd : C.DepthAtMost d)
    (hm : C.Computes (fourierMatrix G K)) :
    (13*q+7) * Fintype.card G ≤ (3*q+2) * C.wires + 10*q+5 :=
  C.frontier_rate hd hm (by omega) hq (card_character G K h).symm character_nonzero
    (character_rank h) (character_distance (by omega))
    (character_distance_transpose h (by omega)) (character_uncertainty h)

theorem fourier_frontier_all (h : Admissible G K)
    (C : Unleveled K G (Character G K) V) (hd : C.DepthAtMost d)
    (hm : C.Computes (fourierMatrix G K)) :
    39 * Fintype.card G ≤ 9 * C.wires + 10 * (Fintype.card G).sqrt + 75 :=
  Net.frontier_round (fourier_rate_all h C hd hm)
    (fun _ hn hq => fourier_frontier h hn hq C hd hm)

end FourierEndpoint.WireNetwork
