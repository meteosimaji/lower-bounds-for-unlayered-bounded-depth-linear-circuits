import WireGraphGeometry

open Finset OAI.LinearAlgebra.FiniteFourier OAI.LinearAlgebra.SpectralBooks
open OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical NNReal

namespace FourierEndpoint.WireNetwork.WeightedGraph

noncomputable section

abbrev Point (K : Type) [Field K] :=
  normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Fin 4) K → _ → Prop)

variable {K X Z : Type} [Field K]

def value (φ : Point K) (T : Raw.{0} (Fin 4) K) : ℝ := φ.val (ofRaw T)

theorem value_nonneg (φ : Point K) (T : Raw.{0} (Fin 4) K) : 0 ≤ value φ T :=
  NNReal.coe_nonneg _

def Evaluates (P : SpectralPlacementPrices K Plane) (w : ℝ) (φ : Point K) : Prop :=
  ∀ T : Raw.{0} (Fin 4) K, P.price T (rectangleSites 1 w) =
    (1 + w) * Real.logb 2 (value φ T)

theorem choose_point (P : SpectralPlacementPrices K Plane) (hP : FourierPlaneLaws P)
    {w : ℝ} (hw : 0 ≤ w) : ∃ φ : Point K, Evaluates P w φ := by
  have hd := rectangle_diagonal_price P hP.flat (L := 1) zero_le_one hw
  rcases placed_price_normalized_or_collapsed P (rectangleSites 1 w) with
      collapsed | ⟨φ, c, _, eq⟩
  · rw [collapsed] at hd
    linarith
  have hv : φ.val (ofRaw (Raw.diagonal (Fin 4) K (Fin 2))) = (2 : ℝ≥0) := by
    rw [ofRaw_diagonal_eq_natCast, Fintype.card_fin]
    exact (map_natCast (normalizedSpectrum.toRingHom φ) 2).trans (by norm_num)
  rw [eq, rawLogPrice, hv, NNReal.coe_ofNat, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2),
    mul_one] at hd
  subst c
  exact ⟨φ, eq⟩

variable {P : SpectralPlacementPrices K Plane} {w : ℝ} {φ : Point K}

theorem Evaluates.upper (ev : Evaluates P w φ) (hw : 0 ≤ w) (T : Raw.{0} (Fin 4) K) :
    value φ T ≤ (2 : ℝ) ^ (P.price T (rectangleSites 1 w) / (1 + w)) := by
  have hp : 0 < 1 + w := by positivity
  rcases (value_nonneg φ T).eq_or_lt with hz | hz
  · rw [← hz]
    positivity
  rw [ev, mul_div_cancel_left₀ _ hp.ne', Real.rpow_logb (by norm_num : (0 : ℝ) < 2)
    (by norm_num) hz]

theorem triangle_ne (A : Type) [Fintype A] [Nonempty A] :
    (Raw.maskDiagonal K triangle A).coeff ≠ 0 := by
  let a := Classical.arbitrary A
  let v : ∀ i, MaskLeg triangle A i := fun _ _ => a
  have test : (Raw.maskDiagonal K triangle A).coeff v = 1 := by
    simp only [Raw.maskDiagonal, Crossing.basisTensor]
    rw [sum_eq_single_of_mem a (mem_univ _), ite_eq_left (show v = (fun _ _ => a) from rfl)]
    intro b _ hn
    exact ite_eq_right fun h => hn (congrFun (congrFun h 0) (by decide)).symm
  intro h
  rw [h] at test
  exact zero_ne_one test

theorem factor_pow {a b : ℝ} (ha : 0 < a) :
    (2 : ℝ) ^ (Real.logb 2 a * b) = a ^ b := by
  rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  rw [Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) ha]

theorem Evaluates.star (ev : Evaluates P w φ) (hP : FourierPlaneLaws P) (hw : 0 ≤ w)
    (A : Type) [Fintype A] :
    (Fintype.card A : ℝ) ^ alpha w ≤ value φ (Raw.maskDiagonal K triangle A) := by
  cases isEmpty_or_nonempty A with
  | inl ha =>
    rw [Fintype.card_eq_zero, Nat.cast_zero, Real.zero_rpow (alpha_pos hw).ne']
    exact value_nonneg _ _
  | inr ha =>
    have hp : 0 < 1 + w := by positivity
    have hd : 0 < (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos
    have hv : 0 < value φ (Raw.maskDiagonal K triangle A) := by
      exact_mod_cast zero_lt_one.trans_le (one_le_raw_spectralValue φ _ (triangle_ne A))
    have e := star_price P hP A hw
    rw [ev] at e
    have eq : Real.logb 2 (Fintype.card A) * alpha w =
        Real.logb 2 (value φ (Raw.maskDiagonal K triangle A)) := by
      rw [alpha, ← mul_div_assoc, mul_comm, ← e, mul_div_cancel_left₀ _ hp.ne']
    rw [← factor_pow hd, eq, Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) hv]

variable [Fintype X] [Fintype Z] (M : Matrix X Z K)

theorem stars_sum :
    value φ (stars M) = ∑ z, value φ (Raw.maskDiagonal K triangle (Neighbors M z)) := by
  have eq := ofRaw_sumBasis (I := Fin 4) (K := K) (A := branch M) (S := Neighbors M) (beam M)
  have h := congrArg (normalizedSpectrum.toRingHom φ) eq
  rw [map_sum] at h
  unfold value
  rw [← NNReal.coe_sum]
  exact congrArg (fun s : ℝ≥0 => (s : ℝ)) h

theorem Evaluates.stars_lower (ev : Evaluates P w φ) (hP : FourierPlaneLaws P) (hw : 0 ≤ w) :
    (∑ z, (Fintype.card (Neighbors M z) : ℝ) ^ alpha w) ≤ value φ (stars M) := by
  rw [stars_sum]
  exact sum_le_sum fun _ _ => ev.star hP hw _

end

end FourierEndpoint.WireNetwork.WeightedGraph
