import OAI.LinearAlgebra.FiniteFourier.PhaseContraction
import OAI.LinearAlgebra.SpectralBooks.ZariskiCurve

namespace FourierEndpoint.WireNetwork.BinaryPhase

open OAI.LinearAlgebra.FiniteFourier OAI.LinearAlgebra.SpectralBooks

variable {R : Type} [CommRing R] {K : Type} [Field K]

def seed (a : R) : Matrix (Fin 2) (Fin 2) R :=
  !![1, 1; 1, a]

def weight (a : R) (k : Fin 2 × Fin 2) : R :=
  if k.2 = 0 then if k.1 = 0 then a-1 else 1-a else a*(a-1)

theorem weight_ne {a : K} (ha : a ≠ 0) (ha' : a ≠ 1) (k : Fin 2 × Fin 2) :
    weight a k ≠ 0 := by
  unfold weight
  split_ifs
  · exact sub_ne_zero.mpr ha'
  · exact sub_ne_zero.mpr ha'.symm
  · exact mul_ne_zero ha (sub_ne_zero.mpr ha')

def curve (a t : R) (k i : Fin 2 × Fin 2) : R :=
  if i.1 = k.2 ∧ i.2 = k.1 then weight a k
  else if i.1 = 0 ∧ k.1 = 1 then
    if k.2 = 0 then (1-a)*t^2 else if i.2 = 0 then a*t^3 else (a-1)*t
  else 0

theorem curve_zero (a : K) (k i : Fin 2 × Fin 2) :
    curve a 0 k i = weightedSwapMatrix (weight a) k i := by
  simp [curve,weightedSwapMatrix,weightedSwapEntry]

theorem eval_curve (a t : K) (k i : Fin 2 × Fin 2) :
    (curve (Polynomial.C a) Polynomial.X k i).eval t = curve a t k i := by
  unfold curve weight
  split_ifs <;> simp

noncomputable def inner (a t : K) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K :=
  twoPhaseKernel (seed a) (seed a)
    !![1, a/t; 0, -1/t] !![1, 1/t^2; 0, -1/t^2]
    (seed a) (seed a⁻¹)
    !![a, -1; 0, t^2] !![1, -1; 0, t]

set_option maxHeartbeats 1600000 in
theorem inner_eq {a t : K} (ha : a ≠ 0) (ht : t ≠ 0) (k i : Fin 2 × Fin 2) :
    inner a t k i = curve a t k i := by
  rcases k with ⟨k,l⟩
  rcases i with ⟨i,j⟩
  rw [inner, twoPhaseKernel_apply]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
  fin_cases k <;> fin_cases l <;> fin_cases i <;> fin_cases j <;>
    simp [seed, curve, weight] <;> field_simp <;> ring

theorem swap_closure [Infinite K] {a : K} (ha : a ≠ 0) :
    (swapRaw (weight a)).coeff ∈ affineZariskiClosure
      {v | ∃ t : K, t ≠ 0 ∧ v = (operatorRaw (inner a t)).coeff} := by
  let p := fun z : ∀ i, phaseLeg (Fin 2) (Fin 2) i =>
    curve (Polynomial.C a) Polynomial.X (z 2,z 3) (z 0,z 1)
  have h : (swapRaw (weight a)).coeff = fun z => (p z).eval 0 := by
    funext z
    dsimp only [p]
    rw [eval_curve, curve_zero]
    rfl
  rw [h]
  apply polynomialCurve_zero_mem_affineZariskiClosure
  intro t ht
  refine ⟨t,ht,?_⟩
  funext z
  dsimp only [p]
  rw [eval_curve, ← inner_eq ha ht]
  rfl

end FourierEndpoint.WireNetwork.BinaryPhase
