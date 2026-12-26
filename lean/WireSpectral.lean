import WireTwo
import OAI.LinearAlgebra.FiniteFourier.CharacterSaturation
import OAI.LinearAlgebra.FiniteFourier.PhaseTensorValue
import OAI.LinearAlgebra.FiniteFourier.RectanglePoint
import OAI.LinearAlgebra.FiniteFourier.RectangleWidth
import OAI.LinearAlgebra.FiniteFourier.PhaseRegroup

/-! The rectangle prices of OpenAI's spectral plane satisfy every hypothesis of
`Net.price_deficit`. For a planar price system `P` with the Fourier laws we use the
rectangle of height one and width `w`; its value is `2 ^ (P_M(1,w) / (1+w))`.
Width `d-1` gives the depth-`d` price and width `d-2` its companion. -/
namespace FourierEndpoint.WireNetwork.Spectral

open OAI.LinearAlgebra.FiniteFourier OAI.LinearAlgebra.SpectralBooks
open OAI.LinearAlgebra.SpectralBooks.SiteTensor

noncomputable section

variable {K : Type} [Field K] (P : SpectralPlacementPrices K Plane)
variable {O I : Type} [Fintype O] [Fintype I]

/-- The value at the rectangle of height one and width `w`. -/
def price (w : ℝ) (M : Matrix O I K) : ℝ :=
  rectangleValue (fourierPhasePrice P) M (1/2) (w/2)

theorem price_zero (w : ℝ) : price P w (0 : Matrix O I K) = 0 := by
  simp [price, rectangleValue]

theorem price_pos (w : ℝ) {M : Matrix O I K} (hM : M ≠ 0) : 0 < price P w M := by
  unfold price rectangleValue
  simp only [hM, ↓reduceIte]
  positivity

theorem price_nonneg (w : ℝ) (M : Matrix O I K) : 0 ≤ price P w M := by
  by_cases hM : M = 0
  · rw [hM, price_zero]
  · exact (price_pos P w hM).le

theorem price_log (w : ℝ) (hw : 0 ≤ w) {M : Matrix O I K} (hM : M ≠ 0) :
    (1+w) * Real.logb 2 (price P w M) = rectanglePrice (fourierPhasePrice P) M 1 w := by
  have h := rectangleValue_log (fourierPhasePrice P) hM (s := 1/2) (c := w/2) (by positivity)
  rw [show 2*(1/2 : ℝ) = 1 by norm_num, show 2*(w/2) = w by ring,
    show 2*(w/2+1/2) = 1+w by ring] at h
  exact h

/-- The placement price of a fixed matrix is subadditive in the positions. -/
theorem placement_add (hP : FourierPlaneLaws P) (M : Matrix O I K) :
    ∀ x y, fourierPhasePrice P M (x+y) ≤ fourierPhasePrice P M x + fourierPhasePrice P M y :=
  fun x y ↦ (hP.sublinear (phaseRaw M)).add_le x y

open scoped Classical in
/-- Number of nonzero entries in the form used by the collapsed rectangle. -/
def supp (M : Matrix O I K) : ℕ := ∑ r, (Finset.univ.filter fun c ↦ M r c ≠ 0).card

theorem supp_pos {M : Matrix O I K} (hM : M ≠ 0) : 0 < supp M := by
  obtain ⟨r, c, h⟩ : ∃ r c, M r c ≠ 0 := by
    by_contra! h
    exact hM (Matrix.ext h)
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r))
  exact Finset.card_pos.mpr ⟨c, by simp [h]⟩

omit [Fintype O] in
theorem rank_pos {M : Matrix O I K} (hM : M ≠ 0) : 0 < M.rank := by
  by_contra! hz
  have hbot := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hz :
    Module.finrank K (LinearMap.range M.mulVecLin) = 0)
  have hlin := LinearMap.range_eq_bot.mp hbot
  apply hM
  classical
  ext o i
  have he : M.mulVecLin (Pi.single i 1) = 0 := by rw [hlin]; rfl
  simpa using congrFun he o

theorem price_width_zero {M : Matrix O I K} (hM : M ≠ 0) :
    price P 0 M = supp M := by
  have h := price_log P 0 le_rfl hM
  rw [fourierPhasePrice_width_zero P M zero_le_one, add_zero, one_mul, one_mul] at h
  have hs : (0 : ℝ) < supp M := by exact_mod_cast supp_pos hM
  calc price P 0 M = (2 : ℝ) ^ Real.logb 2 (price P 0 M) :=
        (Real.rpow_logb (by norm_num) (by norm_num) (price_pos P 0 hM)).symm
    _ = (2 : ℝ) ^ Real.logb 2 (supp M : ℝ) := by rw [h]; rfl
    _ = supp M := Real.rpow_logb (by norm_num) (by norm_num) hs

/-- Compare two positive reals through their binary logarithms. -/
theorem pow_le_of_logb {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ)
    (h : (n : ℝ) * Real.logb 2 a ≤ Real.logb 2 b) : a ^ n ≤ b := by
  rw [← Real.logb_pow] at h
  exact (Real.logb_le_logb (by norm_num) (pow_pos ha n) hb).mp h

theorem supp_add_le (A B : Matrix O I K) : supp (A + B) ≤ supp A + supp B := by
  classical
  simp only [supp, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro r _
  calc _ ≤ ((Finset.univ.filter fun c ↦ A r c ≠ 0) ∪
        (Finset.univ.filter fun c ↦ B r c ≠ 0)).card := by
        apply Finset.card_le_card
        intro c hc
        rw [Finset.mem_filter] at hc
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        by_contra h
        simp only [Finset.mem_univ, true_and, not_or, not_not] at h
        exact hc.2 (by rw [Matrix.add_apply, h.1, h.2, add_zero])
    _ ≤ _ := Finset.card_union_le _ _

variable [DecidableEq K]

theorem supp_vecMulVec (x : O → K) (y : I → K) :
    supp (Matrix.vecMulVec x y) = nnz x * nnz y := by
  classical
  have row (r : O) : (Finset.univ.filter fun c ↦ x r * y c ≠ 0).card =
      if x r ≠ 0 then (Finset.univ.filter fun c ↦ y c ≠ 0).card else 0 := by
    by_cases hr : x r = 0 <;> simp [hr]
  have total : (∑ r, (Finset.univ.filter fun c ↦ x r * y c ≠ 0).card) =
      (Finset.univ.filter fun r ↦ x r ≠ 0).card * (Finset.univ.filter fun c ↦ y c ≠ 0).card := by
    rw [Finset.sum_congr rfl fun r _ ↦ row r, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, smul_eq_mul]
  simp only [supp, nnz, nz, Matrix.vecMulVec_apply]
  convert total
  all_goals (ext; simp)

/-- The outer-product test: `price_{n-1}(x y^T)^n ≤ |x|₀ |y|₀`. -/
theorem price_outer (hP : FourierPlaneLaws P) (n : ℕ) (hn : 1 ≤ n) (w : ℝ)
    (hw : w = (n : ℝ) - 1) (x : O → K) (y : I → K) :
    price P w (Matrix.vecMulVec x y) ^ n ≤ (nnz x : ℝ) * nnz y := by
  set M := Matrix.vecMulVec x y
  by_cases hM : M = 0
  · rw [hM, price_zero, zero_pow (by omega)]
    positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hw0 : 0 ≤ w := by rw [hw]; linarith
  have hs : (0 : ℝ) < supp M := by exact_mod_cast supp_pos hM
  rw [← Nat.cast_mul, ← supp_vecMulVec]
  apply pow_le_of_logb (price_pos P w hM) hs
  have hlog := price_log P w hw0 hM
  have split := rectanglePrice_subadd (placement_add P hP M) 1 0 0 w
  rw [add_zero, zero_add, fourierPhasePrice_width_zero P M zero_le_one,
    fourierPhasePrice_height_zero P M hw0] at split
  have hr : M.rank = 1 := le_antisymm (Matrix.rank_vecMulVec_le x y) (rank_pos hM)
  rw [hr, Nat.cast_one, Real.logb_one, mul_zero, add_zero, one_mul] at split
  change _ ≤ Real.logb 2 (supp M : ℝ) at split
  have hn' : (n : ℝ) = 1 + w := by rw [hw]; ring
  rw [hn']
  linarith

/-- Interpolation between the widths `d-1` and `d-2` through the rank. -/
theorem price_interpolate (hP : FourierPlaneLaws P) (d : ℕ) (hd : 2 ≤ d) (M : Matrix O I K) :
    price P ((d : ℝ) - 1) M ^ d ≤ (M.rank : ℝ) * price P ((d : ℝ) - 2) M ^ (d-1) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  by_cases hM : M = 0
  · rw [hM, price_zero, zero_pow (by omega)]
    exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (price_nonneg P _ _) _)
  have hr : (0 : ℝ) < M.rank := by exact_mod_cast rank_pos hM
  have hψ := price_pos P ((d : ℝ) - 2) hM
  apply pow_le_of_logb (price_pos P _ hM) (mul_pos hr (pow_pos hψ _))
  rw [Real.logb_mul hr.ne' (pow_pos hψ _).ne', Real.logb_pow]
  have hφlog := price_log P ((d : ℝ) - 1) (by linarith) hM
  have hψlog := price_log P ((d : ℝ) - 2) (by linarith) hM
  have split := rectanglePrice_subadd (placement_add P hP M) 1 ((d : ℝ) - 2) 0 1
  rw [add_zero, show (d : ℝ) - 2 + 1 = (d : ℝ) - 1 by ring,
    fourierPhasePrice_height_zero P M zero_le_one, one_mul] at split
  rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  have e1 : (1 + ((d : ℝ) - 1)) = d := by ring
  have e2 : (1 + ((d : ℝ) - 2)) = (d : ℝ) - 1 := by ring
  rw [e1] at hφlog
  rw [e2] at hψlog
  linarith

omit [Fintype O] [Fintype I] [DecidableEq K] in
/-- A single spectral point realizes the positive-width price on every format. -/
theorem exists_point (hP : FourierPlaneLaws P) {w : ℝ} (hw : 0 < w) :
    ∃ χ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Fin 4) K → _ → Prop),
      ∀ (O I : Type) [Fintype O] [Fintype I] (M : Matrix O I K),
        phasePointValue χ M = price P w M := by
  obtain ⟨χ, hχ⟩ := exists_rectangle_point P (s := 1/2) (c := w/2) (by norm_num) (by positivity)
    (by rw [rectangle_diagonal_price P hP.flat (by norm_num) (by positivity)]; ring)
  exact ⟨χ, fun O I _ _ M ↦ hχ O I M⟩

/-- The width-`(n-1)` price is a unit price at depth `n`. -/
theorem unitPrice (hP : FourierPlaneLaws P) (n : ℕ) (hn : 1 ≤ n) (w : ℝ) (hw : w = (n : ℝ) - 1) :
    UnitPrice (price P w (O := O) (I := I)) n := by
  refine ⟨price_nonneg P w, price_zero P w, ?_, price_outer P hP n hn w hw⟩
  intro A B
  rcases (show w = 0 ∨ 0 < w by
      rw [hw]; have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      rcases this.eq_or_lt with h | h
      · left; linarith
      · right; linarith) with h0 | hpos
  · subst h0
    have value (M : Matrix O I K) : price P 0 M = supp M := by
      by_cases hM : M = 0
      · rw [hM, price_zero]; simp [supp]
      · exact price_width_zero P hM
    rw [value, value, value]
    exact_mod_cast supp_add_le A B
  · obtain ⟨χ, hχ⟩ := exists_point P hP hpos
    rw [← hχ, ← hχ, ← hχ]
    exact phasePointValue_add_le χ A B

/-- The depth-`d` spectral price as a price that is supermultiplicative under Kronecker
products, in every finite format. -/
def tensorPrice (hP : FourierPlaneLaws P) (d : ℕ) (hd : 2 ≤ d) : TensorPrice.{0,0} K ℝ d where
  value M := price P ((d : ℝ) - 1) M
  unit := unitPrice P hP d (by omega) _ rfl
  lower A B := by
    have hpos : (0 : ℝ) < (d : ℝ) - 1 := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    obtain ⟨χ, hχ⟩ := exists_point P hP hpos
    rw [← hχ, ← hχ, ← hχ, phasePointValue_kronecker]

@[simp] theorem tensorPrice_value (hP : FourierPlaneLaws P) (d : ℕ) (hd : 2 ≤ d)
    (M : Matrix O I K) : (tensorPrice P hP d hd).value M = price P ((d : ℝ) - 1) M := rfl

variable {G : Type} [AddCommGroup G] [Fintype G]

/-- The exponent `E_d = (1 + √(1+(d-1)²))/d`. -/
def exponent (d : ℕ) : ℝ := (1 + Real.sqrt (1 + ((d : ℝ) - 1)^2)) / d

omit [Fintype O] [Fintype I] [DecidableEq K] in
theorem price_fourier (hP : FourierPlaneLaws P) (h : Admissible G K) (d : ℕ) (hd : 1 ≤ d) :
    price P ((d : ℝ) - 1) (fourierMatrix G K) = (Fintype.card G : ℝ) ^ exponent d := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hlog := price_log P ((d : ℝ) - 1) (by linarith) (fourierMatrix_ne_zero G K)
  rw [fourier_rectanglePrice P hP h zero_le_one, one_pow,
    show 1 + ((d : ℝ) - 1) = d by ring] at hlog
  have hN : (0 : ℝ) < Fintype.card G := by
    have := (fourierMatrix_ne_zero G K)
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨0⟩
  have hv := price_pos P ((d : ℝ) - 1) (fourierMatrix_ne_zero G K)
  have key : Real.logb 2 (price P ((d : ℝ) - 1) (fourierMatrix G K)) =
      exponent d * Real.logb 2 (Fintype.card G) := by
    unfold exponent
    field_simp
    linarith
  rw [← Real.rpow_logb (b := 2) (by norm_num) (by norm_num) hv, key,
    mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hN]

end

end FourierEndpoint.WireNetwork.Spectral

namespace FourierEndpoint.WireNetwork.Net

open OAI.LinearAlgebra.FiniteFourier OAI.LinearAlgebra.SpectralBooks Spectral

variable {K : Type} [Field K] [DecidableEq K] {G : Type} [AddCommGroup G] [Fintype G]
  {V : Type*} [DecidableEq V] {d : ℕ}

/-- **Skipping layers.** Let `C` be a linear circuit of depth `d ≥ 2` whose wires may skip
levels, with terminal outputs, computing the character table of an admissible group of
order `N`. If `N (2d)^(d-1) ≤ δ^d N^(E_d)`, then `C` has at least `d (1-δ) N^(E_d)` wires.
The statement is relative to any spectral plane with the Fourier laws. -/
theorem fourier_skip_lower_of_plane (P : SpectralPlacementPrices K Plane)
    (hP : FourierPlaneLaws P) (h : Admissible G K) (hd : 2 ≤ d)
    (C : Net K G (Character G K) V d) (U : Finset V) (hM : C.transfer U = fourierMatrix G K)
    {δ : ℝ} (pos : 0 ≤ δ)
    (large : (Fintype.card G : ℝ) * (2 * (d : ℝ))^(d-1) ≤
      δ^d * (Fintype.card G : ℝ) ^ exponent d) :
    (d : ℝ) * (1-δ) * (Fintype.card G : ℝ) ^ exponent d ≤ (C.wires U : ℝ) := by
  have value : (tensorPrice P hP d hd).value (C.transfer U) = (Fintype.card G : ℝ) ^ exponent d := by
    rw [hM]
    exact price_fourier P hP h d (by omega)
  have card : (Fintype.card (Character G K) : ℝ) = Fintype.card G := by
    rw [card_character G K h]
  have q := unitPrice P hP (O := Character G K) (I := G) (d-1) (by omega) ((d : ℝ) - 2)
    (by rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]; ring)
  have main := C.price_deficit hd (tensorPrice P hP d hd) U q
    (fun M ↦ price_interpolate P hP d hd M) pos (by rw [card, value]; exact large)
  rwa [value] at main


/-- **Depth two with direct wires.** Every depth-two circuit computing the character
table, with direct wires counted once, has at least `2 N^(E_2) - N` wires. -/
theorem fourier_two_lower_of_plane (P : SpectralPlacementPrices K Plane)
    (hP : FourierPlaneLaws P) (h : Admissible G K)
    (C : Net K G (Character G K) V 2) (U : Finset V) (hM : C.transfer U = fourierMatrix G K) :
    2 * (Fintype.card G : ℝ) ^ exponent 2 - Fintype.card G ≤ (C.wires U : ℝ) := by
  have value : (tensorPrice P hP 2 le_rfl).value (C.transfer U) =
      (Fintype.card G : ℝ) ^ exponent 2 := by
    rw [hM]
    exact price_fourier P hP h 2 (by norm_num)
  have card : (Fintype.card (Character G K) : ℝ) = Fintype.card G := by
    rw [card_character G K h]
  have q := unitPrice P hP (O := Character G K) (I := G) 1 le_rfl (((2 : ℕ) : ℝ) - 2)
    (by norm_num)
  have main := C.price_two (tensorPrice P hP 2 le_rfl) U q
    (fun M ↦ by
      rw [tensorPrice_value]
      simpa only [show (2 : ℕ) - 1 = 1 from rfl, pow_one] using
        price_interpolate P hP 2 le_rfl M)
  rw [value, card] at main
  linarith

end FourierEndpoint.WireNetwork.Net
