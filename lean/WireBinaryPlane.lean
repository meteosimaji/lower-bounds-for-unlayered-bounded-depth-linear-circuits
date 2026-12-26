import WireBinaryCurve
import OAI.LinearAlgebra.FiniteFourier.CharacterSaturation
import OAI.LinearAlgebra.SpectralBooks.SpectralSublevels

namespace FourierEndpoint.WireNetwork.BinaryPhase

open OAI.LinearAlgebra.FiniteFourier OAI.LinearAlgebra.SpectralBooks
open OAI.LinearAlgebra.SpectralBooks.SiteTensor

variable {K : Type} [Field K] {a : K}

theorem seed_ne (a : K) : seed a ≠ 0 := by
  intro h
  have h₀ : (1 : K) = 0 := congrFun (congrFun h 0) 0
  exact one_ne_zero h₀

theorem swap_coeff_ne (ha : a ≠ 0) (ha' : a ≠ 1) : (swapRaw (weight a)).coeff ≠ 0 := by
  let z : ∀ i, phaseLeg (Fin 2) (Fin 2) i :=
    Fin.cases (0:Fin 2) (Fin.cases (0:Fin 2) (Fin.cases (0:Fin 2)
      (Fin.cases (0:Fin 2) (fun i => i.elim0))))
  intro h
  have h₀ := congrFun h z
  rw [swapRaw_coeff] at h₀
  change weightedSwapEntry (weight a) 0 0 0 0 = 0 at h₀
  simp [weightedSwapEntry,weight_ne ha ha'] at h₀

variable [Infinite K] (P : SpectralPlacementPrices K Plane)

theorem swap_bound (ha : a ≠ 0) (ha' : a ≠ 1) (A B U V C F : Plane) :
    P.price (swapRaw (weight a)) ![A,B,C,F] ≤
      fourierPhasePrice P (seed a) ![A,B,U,V] + fourierPhasePrice P (seed a) ![U,V,C,F] := by
  have h (t : K) : P.price (operatorRaw (inner a t)) ![A,B,C,F] ≤
      fourierPhasePrice P (seed a) ![A,B,U,V] + fourierPhasePrice P (seed a) ![U,V,C,F] :=
    twoPhase_price_le P _ _ _ _ _ _ _ _ (seed_ne a) (seed_ne a) _ _ _ _ _ _
  rcases placed_price_normalized_or_collapsed P ![A,B,C,F] with hc | ⟨φ,c,hc,he⟩
  · simpa only [hc] using h 1
  rw [he]
  refine logPrice_le_of_mem_closure φ (swap_closure ha) (swap_coeff_ne ha ha') hc.le ?_
  rintro _ ⟨t, -, rfl⟩ _
  have ht := h t
  rw [he] at ht
  exact ht

theorem rectangle_seed (hP : FourierPlaneLaws P) (ha : a ≠ 0) (ha' : a ≠ 1)
    {L W : ℝ} (hL : 0 ≤ L) :
    rectanglePrice (fourierPhasePrice P) (seed a) L W = L + Real.sqrt (L^2 + W^2) := by
  let m := Real.logb 2 (Fintype.card (Fin 2))
  have hm : m = 1 := by simp [m]
  let H := fourierPhasePrice P (seed a)
  let S := swapRaw (weight a)
  let w : Fin 2 × Fin 2 → Kˣ := fun k => Units.mk0 _ (weight_ne ha ha' k)
  have hc : PlaneCopying P := planeCopying_of_spectralPrices P
  have hcommon := phaseCommonLabel_le P hP.flat (seed a) rfl
  have hsub := hP.sublinear (phaseRaw (seed a))
  have ht := grouped_phase_semiperimeters
    (common_labels_le_at_center hsub.add_le (P.collapsed _) hcommon)
  have hf (p r : Plane) (hp : ‖p‖ = 1) (hr : ‖r‖ = 1) :
      IsNormalizedForce m H ![p,r,-((1 / 2 : ℝ) • (p+r)),-((1 / 2 : ℝ) • (p+r))] := by
    refine exact_swap_first_phase_force (by rw [hm]; norm_num : 0 < m)
      (hP.sublinear S) hsub hsub (spectralPrice_single_le_of_logCard_le P S ?_)
      (swap_bound P ha ha') ht.1 ht.2 hp hr (weightedSwap_diameter_lower_of_copying P hc w hp hr)
    intro i
    change Real.logb 2 (Fintype.card (phaseLeg (Fin 2) (Fin 2) i)) ≤ m
    fin_cases i <;> exact le_rfl
  rw [← mul_one (L + _), ← hm]
  apply rectanglePrice_eq_of_four_legs hL (rectanglePrice_le_of_common_labels hL hcommon)
  intro x
  have h := family_fourLeg_lowerBound m (fun _ : Unit => H) (x 0) (x 1) (x 2) (x 3)
    (by simp) (by simpa only [ciSup_const] using hf)
    (fun _ _ _ => fourierPhasePrice_longMove hc (seed a) _ _ _ _ _ _)
  have h₀ : (![x 0,x 1,x 2,x 3] : Fin 4 → Plane) = x := by funext i; fin_cases i <;> rfl
  simpa only [ciSup_const,h₀,dist_eq_norm] using h

end FourierEndpoint.WireNetwork.BinaryPhase
