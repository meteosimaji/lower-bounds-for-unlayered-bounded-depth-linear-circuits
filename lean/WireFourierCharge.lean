import WireSparseMinor

namespace FourierEndpoint.WireNetwork

open Marked Spectral OAI.LinearAlgebra.FiniteFourier

theorem rank_charge {N r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (h : N^2 ≤ 4*r*s) :
    N/2 ≤ (5/4)*r + (1/5)*s := by
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith only [h,sq_nonneg (5/4*r - 1/5*s)]

variable {G K : Type} [AddCommGroup G] [Fintype G] [Field K] [DecidableEq K]

theorem rank_zero_charge (h : Admissible G K) (D M : Matrix (Character G K) G K)
    (he : D+M = fourierMatrix G K) (hz : M.rank = 0) : Fintype.card G ^ 2 ≤ entries D := by
  obtain ⟨b,hb,hc,hd⟩ := sparse_minor h D M he (show 1 ≤ Fintype.card G from Fintype.card_pos)
  rw [hz, mul_zero, one_mul] at hd
  rwa [show b = Fintype.card G by omega,one_mul,← pow_two] at hc

theorem character_charge (h : Admissible G K) (D M : Matrix (Character G K) G K) (he : D+M = fourierMatrix G K)
    (hN : 3 ≤ Fintype.card G ∨ 0 < M.rank) :
    (Fintype.card G:ℝ)/2 ≤ 5/4 * (M.rank:ℝ) + 1/5 * (entries D:ℝ) := by
  by_cases hl : 2 * M.rank ≤ Fintype.card G
  · by_cases hp : 0 < M.rank
    · exact rank_charge (by positivity) (by positivity) (by exact_mod_cast sparse_rigidity h D M he hp hl)
    have hc := rank_zero_charge h D M he (by omega)
    rw [pow_two] at hc
    have hn : (3:ℝ) ≤ Fintype.card G := by exact_mod_cast hN.resolve_right hp
    have ht : (Fintype.card G:ℝ)*Fintype.card G ≤ entries D := by exact_mod_cast hc
    nlinarith [Nat.cast_nonneg (α:=ℝ) M.rank]
  have hr : (Fintype.card G:ℝ) < 2 * (M.rank:ℝ) := by exact_mod_cast not_le.mp hl
  linarith [Nat.cast_nonneg (α:=ℝ) (entries D),Nat.cast_nonneg (α:=ℝ) M.rank]

theorem exponent_two_small :
    2 * (2:ℝ)^exponent 2 - 3/4 * 2 ≤ 4 := by
  have h : exponent 2 ≤ (4:ℝ)/3 := by
    norm_num [exponent]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hh : (2:ℝ)^exponent 2 ≤ 11/4 := by
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) h).trans ?_
    apply (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by decide : 3 ≠ 0)).mp
    rw [← Real.rpow_mul_natCast (by norm_num)]
    norm_num
  linarith

end FourierEndpoint.WireNetwork
