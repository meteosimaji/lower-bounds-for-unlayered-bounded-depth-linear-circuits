import WireDistanceRate
import WireFourierRank

namespace FourierEndpoint.WireNetwork

open OAI.LinearAlgebra.FiniteFourier

variable {G K I O V : Type} [Field K] [DecidableEq K] [Fintype I] [Fintype O]
    [Fintype V] [AddCommGroup G] [Fintype G] {d : ℕ}

theorem Unleveled.distance_rate_half (C : Unleveled K I O V)
    (hd : C.DepthAtMost d) {M : Matrix O I K} (hm : C.Computes M)
    (hn : 13 ≤ Fintype.card I) (hc : Fintype.card I = Fintype.card O)
    (hf : ∀ o i, M o i ≠ 0) (hr : M.rank = Fintype.card I)
    (hs : RowDistance M ((Fintype.card I + 1)/2))
    (ht : RowDistance M.transpose 5) :
    25 * Fintype.card I ≤ 6 * C.wires + 28 := by
  classical
  rw [← C.normalize_transfer hd hm] at hf hr hs ht
  refine ((C.normalize hd).distance_rate_half hn hc hf hr hs ht).trans ?_
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (C.normalize_wires hd)) _

theorem fourier_rate (h : Admissible G K) (hn : 13 ≤ Fintype.card G)
    (C : Unleveled K G (Character G K) V) (hd : C.DepthAtMost d)
    (hm : C.Computes (fourierMatrix G K)) :
    25 * Fintype.card G ≤ 6 * C.wires + 28 :=
  C.distance_rate_half hd hm hn (card_character G K h).symm character_nonzero (character_rank h)
    (character_distance (by omega)) (character_distance_transpose h (by omega))

theorem fourier_rate_all (h : Admissible G K)
    (C : Unleveled K G (Character G K) V) (hd : C.DepthAtMost d)
    (hm : C.Computes (fourierMatrix G K)) :
    25 * Fintype.card G ≤ 6 * C.wires + 30 := by
  by_cases hn : 13 ≤ Fintype.card G
  · have := fourier_rate h hn C hd hm
    omega
  by_cases hl : 5 ≤ Fintype.card G
  · have := fourier_quadruple h hl C hd hm
    omega
  by_cases ht : 3 ≤ Fintype.card G
  · have := fourier_triple h ht C hd hm
    omega
  have hs := (fourier_small_exact h (by omega) hd.pos).2 ⟨V,inferInstance,C,hd,hm,rfl⟩
  interval_cases e : Fintype.card G <;> norm_num at hs ⊢
  omega

end FourierEndpoint.WireNetwork
