import WireFactorRefinement
import WireFourierCharge
import WireDepthTwoFactors

namespace FourierEndpoint.WireNetwork

open OAI.LinearAlgebra.FiniteFourier Spectral Marked

variable {G K J V : Type} [AddCommGroup G] [Fintype G] [Field K] [DecidableEq K]
    [Fintype J] [Fintype V]

theorem character_factors (h : Admissible G K) (hN : 2 ≤ Fintype.card G)
    (D : Matrix (Character G K) G K) (Q : Matrix (Character G K) J K) (A : Matrix J G K)
    (he : D + Q * A = fourierMatrix G K) :
    2 * (Fintype.card G:ℝ)^exponent 2 - 3/4 * (Fintype.card G:ℝ) ≤
      (entries D:ℝ) + entries Q + entries A := by
  obtain ⟨J',f,D',Q',A',hq,ht,hc⟩ := trim D Q A
  have ht' := ht.trans he
  suffices 2 * (Fintype.card G:ℝ)^exponent 2 - 3/4 * (Fintype.card G:ℝ) ≤
      (entries D':ℝ) + entries Q' + entries A' by
    exact this.trans (by exact_mod_cast hc)
  by_cases hcase : 3 ≤ Fintype.card G ∨ 0 < (Q'*A').rank
  · have hp := direct_rank_scaled D' Q' A' hq
    rw [ht',Phi_fourier h 2 (by decide),card_character _ _ h] at hp
    linarith only [hp,character_charge h _ _ ht' hcase]
  have hn : Fintype.card G = 2 := by omega
  have hd := rank_zero_charge h _ _ ht' (by omega)
  rw [hn] at hd ⊢
  push_cast
  have hl : (4:ℝ) ≤ entries D' := by exact_mod_cast hd
  refine exponent_two_small.trans ?_
  linarith [Nat.cast_nonneg (α:=ℝ) (entries Q'), Nat.cast_nonneg (α:=ℝ) (entries A')]

theorem Unleveled.fourier_two (h : Admissible G K) (hN : 2 ≤ Fintype.card G)
    (C : Unleveled K G (Character G K) V)
    (hc : C.DepthAtMost 2) (hm : C.Computes (fourierMatrix G K)) :
    2 * (Fintype.card G:ℝ)^exponent 2 - 3/4 * (Fintype.card G:ℝ) ≤ (C.wires:ℝ) := by
  obtain ⟨J',f,D,Q,A,he,hw⟩ := C.two_factors hc hm
  exact (character_factors h hN D Q A he).trans (by exact_mod_cast hw)

theorem Unleveled.walsh_two (h2 : (2 : K) ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    (C : Unleveled K (Fin n → ZMod 2) (Fin n → ZMod 2) V)
    (hc : C.DepthAtMost 2) (hm : C.Computes (walshMatrix n K)) :
    2 * ((2:ℝ)^n)^exponent 2 - 3/4 * (2:ℝ)^n ≤ (C.wires:ℝ) := by
  obtain ⟨J',f,D,Q,A,he,hw⟩ := C.two_factors hc hm
  let e := walshEquiv h2 n
  have hcard : Fintype.card (Fin n → ZMod 2) = 2^n := by simp
  have hN : 2 ≤ Fintype.card (Fin n → ZMod 2) := by
    rw [hcard]
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hn
  have het : D.submatrix e.symm id + Q.submatrix e.symm id * A =
      fourierMatrix (Fin n → ZMod 2) K := by
    ext x y
    change (D + Q*A) (e.symm x) y = _
    rw [he,walsh_eq_submatrix h2,Matrix.submatrix_apply]
    exact congrArg (fun a => fourierMatrix _ K a y) (e.apply_symm_apply x)
  have t := character_factors (walsh_admissible h2 n) hN _ _ _ het
  rw [hcard, reindex_entries, reindex_entries] at t
  push_cast at t
  exact t.trans (by exact_mod_cast hw)

end FourierEndpoint.WireNetwork
