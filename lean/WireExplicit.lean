import WireSpectral
import OAI.LinearAlgebra.FiniteFourier.BatchedGramValue

/-! Explicit forms of the skip-wire bound: the loss `δ_N`, the gap `E_d - 1 ≥ 1/(2d²)`,
the Walsh–Hadamard matrix over a field of characteristic other than two, and the
identity matrix, which shows that some largeness condition is needed. -/
namespace FourierEndpoint.WireNetwork.Spectral

open OAI.LinearAlgebra.FiniteFourier OAI.LinearAlgebra.SpectralBooks

noncomputable section

/-- The exponent exceeds one by at least `1/(2d²)`. -/
theorem exponent_gap (d : ℕ) (hd : 1 ≤ d) : 1 / (2 * (d : ℝ)^2) ≤ exponent d - 1 := by
  unfold exponent
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hpos : (0 : ℝ) < d := by linarith
  have key : (d : ℝ) - 1 + 1 / (2 * d) ≤ Real.sqrt (1 + ((d : ℝ) - 1)^2) := by
    refine le_trans (le_abs_self _) (Real.abs_le_sqrt ?_)
    have expand : ((d : ℝ) - 1 + 1 / (2 * d))^2 =
        ((d : ℝ) - 1)^2 + ((d : ℝ) - 1) / d + 1 / (4 * (d : ℝ)^2) := by
      field_simp
      ring
    rw [expand]
    have small : ((d : ℝ) - 1) / d + 1 / (4 * (d : ℝ)^2) ≤ 1 := by
      have e : ((d : ℝ) - 1) / d + 1 / (4 * (d : ℝ)^2) = 1 - (4 * d - 1) / (4 * (d : ℝ)^2) := by
        field_simp
        ring
      rw [e]
      have : 0 ≤ (4 * (d : ℝ) - 1) / (4 * (d : ℝ)^2) := by
        apply div_nonneg <;> nlinarith
      linarith
    linarith
  rw [div_sub_one hpos.ne', le_div_iff₀ hpos]
  have e : 1 / (2 * (d : ℝ)^2) * d = 1 / (2 * d) := by
    field_simp
  rw [e]
  linarith

/-- The relative loss in the bound for a character table of order `N`. -/
def delta (d : ℕ) (N : ℝ) : ℝ := (2 * (d : ℝ)) ^ (((d : ℝ) - 1) / d) * N ^ (-(exponent d - 1) / d)

theorem delta_nonneg (d : ℕ) (N : ℝ) (hN : 0 ≤ N) : 0 ≤ delta d N := by
  unfold delta
  apply mul_nonneg <;> apply Real.rpow_nonneg <;> positivity

/-- `δ_N` meets the largeness hypothesis with equality. -/
theorem delta_large (d : ℕ) (hd : 1 ≤ d) {N : ℝ} (hN : 0 < N) :
    N * (2 * (d : ℝ))^(d-1) ≤ delta d N ^ d * N ^ exponent d := by
  have hpos : (0 : ℝ) < d := by exact_mod_cast hd
  have h2 : (0 : ℝ) < 2 * d := by positivity
  have a : ((2 * (d : ℝ)) ^ (((d : ℝ) - 1) / d)) ^ d = (2 * (d : ℝ)) ^ (d - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h2.le,
      show ((d : ℝ) - 1) / d * d = ((d - 1 : ℕ) : ℝ) by
        rw [Nat.cast_sub hd, Nat.cast_one]; field_simp,
      Real.rpow_natCast]
  have b : (N ^ (-(exponent d - 1) / d)) ^ d * N ^ exponent d = N := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le, ← Real.rpow_add hN,
      show -(exponent d - 1) / d * d + exponent d = 1 by field_simp; ring, Real.rpow_one]
  apply le_of_eq
  calc N * (2 * (d : ℝ)) ^ (d - 1)
      = ((2 * (d : ℝ)) ^ (((d : ℝ) - 1) / d)) ^ d *
          ((N ^ (-(exponent d - 1) / d)) ^ d * N ^ exponent d) := by rw [a, b, mul_comm]
    _ = delta d N ^ d * N ^ exponent d := by unfold delta; rw [mul_pow]; ring

/-- An explicit upper bound for the loss, from which `δ_N → 0` whenever
`2d · N^(-1/(2d³)) → 0`, for instance when `d³ log(2d) = o(log N)`. -/
theorem delta_le (d : ℕ) (hd : 1 ≤ d) {N : ℝ} (hN : 1 ≤ N) :
    delta d N ≤ 2 * d * N ^ (-1 / (2 * (d : ℝ)^3)) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hpos : (0 : ℝ) < d := by linarith
  unfold delta
  apply mul_le_mul _ _ (Real.rpow_nonneg (by linarith) _) (by positivity)
  · calc (2 * (d : ℝ)) ^ (((d : ℝ) - 1) / d) ≤ (2 * (d : ℝ)) ^ (1 : ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_le (by linarith)
          rw [div_le_one hpos]
          linarith
      _ = 2 * d := Real.rpow_one _
  · apply Real.rpow_le_rpow_of_exponent_le hN
    have gap := exponent_gap d hd
    have e : -1 / (2 * (d : ℝ)^3) = -(1 / (2 * (d : ℝ)^2)) / d := by
      field_simp
    rw [e]
    exact div_le_div_of_nonneg_right (by linarith) hpos.le

variable {K : Type} [Field K] (P : SpectralPlacementPrices K Plane)

/-- Reindexing rows and columns does not change the price. -/
theorem price_submatrix {O I S D : Type} [Fintype O] [Fintype I] [Fintype S] [Fintype D]
    (w : ℝ) (M : Matrix O I K) (r : S ≃ O) (c : D ≃ I) :
    price P w (M.submatrix r c) = price P w M := by
  have zero : M.submatrix r c = 0 ↔ M = 0 := by
    constructor
    · intro h
      ext o i
      simpa using congrFun (congrFun h (r.symm o)) (c.symm i)
    · intro h
      rw [h]
      rfl
  unfold price rectangleValue rectanglePrice
  by_cases hM : M = 0
  · simp [hM]
  · have h1 : ¬ M.submatrix r c = 0 := zero.not.mpr hM
    simp only [h1, hM, ↓reduceIte, fourierPhasePrice_reindex]

/-- The support–rank bound `ρ_w(M)^(1+w) ≤ nnz(M) rank(M)^w` for integer widths. -/
theorem price_supp_rank (hP : FourierPlaneLaws P) {O I : Type} [Fintype O] [Fintype I]
    (w : ℕ) (M : Matrix O I K) :
    price P (w : ℝ) M ^ (w + 1) ≤ (supp M : ℝ) * (M.rank : ℝ) ^ w := by
  by_cases hM : M = 0
  · rw [hM, price_zero, zero_pow (by omega)]
    positivity
  have hs : (0 : ℝ) < supp M := by exact_mod_cast supp_pos hM
  have hr : (0 : ℝ) < M.rank := by exact_mod_cast rank_pos hM
  apply pow_le_of_logb (price_pos P _ hM) (mul_pos hs (pow_pos hr w))
  rw [Real.logb_mul hs.ne' (pow_pos hr w).ne', Real.logb_pow]
  have hlog := price_log P (w : ℝ) (Nat.cast_nonneg w) hM
  have split := rectanglePrice_subadd (placement_add P hP M) 1 0 0 (w : ℝ)
  rw [add_zero, zero_add, fourierPhasePrice_width_zero P M zero_le_one,
    fourierPhasePrice_height_zero P M (Nat.cast_nonneg w), one_mul] at split
  change _ ≤ Real.logb 2 (supp M : ℝ) + _ at split
  push_cast
  linarith

/-- The identity matrix of order `n` has price `n` at every positive width. -/
theorem price_identity (hP : FourierPlaneLaws P) {w : ℝ} (hw : 0 < w)
    (R : Type) [Fintype R] [DecidableEq R] :
    price P w (1 : Matrix R R K) = Fintype.card R := by
  obtain ⟨χ, hχ⟩ := exists_point P hP hw
  rw [← hχ, phasePointValue_identity]

section Walsh

/-- The Walsh–Hadamard matrix of order `2^n`, indexed by vectors over `ZMod 2`. -/
def walshMatrix (n : ℕ) (K : Type) [Field K] : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) K :=
  Matrix.of fun x y ↦ (-1 : K) ^ (∑ i, x i * y i).val

theorem neg_one_pow_val_add (u v : ZMod 2) :
    ((-1 : Kˣ) ^ (u + v).val) = (-1) ^ u.val * (-1) ^ v.val := by
  apply Units.ext
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
  rw [ZMod.val_add, ← neg_one_pow_eq_pow_mod_two, pow_add]

/-- The character `y ↦ (-1)^(x·y)`. -/
def walshCharacter (n : ℕ) (x : Fin n → ZMod 2) : Character (Fin n → ZMod 2) K where
  toFun y := (-1 : Kˣ) ^ (∑ i, x i * (Multiplicative.toAdd y) i).val
  map_one' := by simp
  map_mul' a b := by
    simp only [toAdd_mul, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    exact neg_one_pow_val_add _ _

theorem neg_one_ne_one_units (h2 : (2 : K) ≠ 0) : (-1 : Kˣ) ≠ 1 := by
  intro h
  apply h2
  have h' := congrArg Units.val h
  simp only [Units.val_neg, Units.val_one] at h'
  linear_combination -h'

theorem walshCharacter_injective (h2 : (2 : K) ≠ 0) (n : ℕ) :
    Function.Injective (walshCharacter (K := K) n) := by
  intro x x' hx
  funext i
  have h := DFunLike.congr_fun hx (Multiplicative.ofAdd (Pi.single i (1 : ZMod 2)))
  have sum (z : Fin n → ZMod 2) :
      ∑ j, z j * (Multiplicative.toAdd (Multiplicative.ofAdd
        (Pi.single i (1 : ZMod 2) : Fin n → ZMod 2))) j = z i := by
    simp [Pi.single_apply]
  change (-1 : Kˣ) ^ _ = (-1 : Kˣ) ^ _ at h
  rw [sum, sum] at h
  have ne := neg_one_ne_one_units h2
  revert h
  generalize x i = a
  generalize x' i = b
  fin_cases a <;> fin_cases b <;> intro h
  all_goals first
    | rfl
    | (exfalso; simp [ZMod.val] at h; first | exact ne h | exact ne h.symm)

theorem walsh_admissible (h2 : (2 : K) ≠ 0) (n : ℕ) : Admissible (Fin n → ZMod 2) K := by
  refine ⟨?_, ?_⟩
  · simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    exact pow_ne_zero _ h2
  · have hdvd : AddMonoid.exponent (Fin n → ZMod 2) ∣ 2 := by
      apply AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero.mpr
      intro g
      funext i
      simp only [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul, Nat.cast_ofNat]
      rw [show (2 : ZMod 2) = 0 from rfl, zero_mul]
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h | h
    · exact ⟨1, by rw [h]; exact IsPrimitiveRoot.one⟩
    · refine ⟨-1, ?_⟩
      rw [h]
      have := ringChar.charP K
      refine IsPrimitiveRoot.neg_one (ringChar K) fun hc ↦ h2 ?_
      have := (ringChar.spec K 2).mpr (by rw [hc])
      exact_mod_cast this

/-- The characters `y ↦ (-1)^(x·y)` enumerate all characters. -/
def walshEquiv (h2 : (2 : K) ≠ 0) (n : ℕ) : (Fin n → ZMod 2) ≃ Character (Fin n → ZMod 2) K :=
  Equiv.ofBijective (walshCharacter n) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨walshCharacter_injective h2 n, (card_character _ K (walsh_admissible h2 n)).symm⟩)

theorem walsh_eq_submatrix (h2 : (2 : K) ≠ 0) (n : ℕ) :
    walshMatrix n K = (fourierMatrix (Fin n → ZMod 2) K).submatrix (walshEquiv h2 n)
      (Equiv.refl _) := by
  ext x y
  simp [walshMatrix, fourierMatrix, walshEquiv, walshCharacter]

theorem price_walsh (hP : FourierPlaneLaws P) (h2 : (2 : K) ≠ 0) (n d : ℕ) (hd : 1 ≤ d) :
    price P ((d : ℝ) - 1) (walshMatrix n K) = ((2 ^ n : ℕ) : ℝ) ^ exponent d := by
  rw [walsh_eq_submatrix h2, price_submatrix, price_fourier P hP (walsh_admissible h2 n) d hd]
  simp [ZMod.card]

end Walsh

end

end FourierEndpoint.WireNetwork.Spectral

namespace FourierEndpoint.WireNetwork.Net

open OAI.LinearAlgebra.FiniteFourier OAI.LinearAlgebra.SpectralBooks Spectral

variable {K : Type} [Field K] [DecidableEq K] (P : SpectralPlacementPrices K Plane)
  {I O : Type} [Fintype I] [Fintype O] {V : Type*} [DecidableEq V] {d : ℕ}

/-- The skip-wire bound for any matrix whose depth-`d` price is known. -/
theorem skip_lower_of_value (hP : FourierPlaneLaws P) (hd : 2 ≤ d) (C : Net K I O V d)
    (U : Finset V) {v : ℝ} (hv : price P ((d : ℝ) - 1) (C.transfer U) = v) {δ : ℝ} (pos : 0 ≤ δ)
    (large : (Fintype.card O : ℝ) * (2 * (d : ℝ))^(d-1) ≤ δ^d * v) :
    (d : ℝ) * (1-δ) * v ≤ (C.wires U : ℝ) := by
  have q := unitPrice P hP (O := O) (I := I) (d-1) (by omega) ((d : ℝ) - 2)
    (by rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]; ring)
  have main := C.price_deficit hd (tensorPrice P hP d hd) U q
    (fun M ↦ price_interpolate P hP d hd M) pos (by rw [tensorPrice_value, hv]; exact large)
  rwa [tensorPrice_value, hv] at main

/-- The depth-two bound for any matrix whose depth-two price is known. -/
theorem two_lower_of_value (hP : FourierPlaneLaws P) (C : Net K I O V 2) (U : Finset V) {v : ℝ}
    (hv : price P ((2 : ℕ) - 1 : ℝ) (C.transfer U) = v) :
    2 * v - Fintype.card O ≤ (C.wires U : ℝ) := by
  have q := unitPrice P hP (O := O) (I := I) 1 le_rfl (((2 : ℕ) : ℝ) - 2) (by norm_num)
  have main := C.price_two (tensorPrice P hP 2 le_rfl) U q
    (fun M ↦ by
      rw [tensorPrice_value]
      simpa only [show (2 : ℕ) - 1 = 1 from rfl, pow_one] using
        price_interpolate P hP 2 le_rfl M)
  rw [tensorPrice_value, hv] at main
  linarith

variable {G : Type} [AddCommGroup G] [Fintype G]

/-- **Corollary (character tables).** `S ≥ d (1 - δ_N) N^(E_d)` with the explicit `δ_N`. -/
theorem fourier_skip_lower_explicit_of_plane (hP : FourierPlaneLaws P) (h : Admissible G K)
    (hd : 2 ≤ d) (C : Net K G (Character G K) V d) (U : Finset V)
    (hM : C.transfer U = fourierMatrix G K) :
    (d : ℝ) * (1 - delta d (Fintype.card G)) * (Fintype.card G : ℝ) ^ exponent d ≤
      (C.wires U : ℝ) := by
  have hN : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  apply skip_lower_of_value P hP hd C U (by rw [hM]; exact price_fourier P hP h d (by omega))
    (delta_nonneg d _ hN.le)
  rw [card_character G K h]
  exact delta_large d (by omega) hN

/-- **Corollary (Walsh–Hadamard).** Over a field of characteristic other than two. -/
theorem walsh_skip_lower_explicit_of_plane (hP : FourierPlaneLaws P) (h2 : (2 : K) ≠ 0) {n : ℕ}
    (hd : 2 ≤ d) (C : Net K (Fin n → ZMod 2) (Fin n → ZMod 2) V d) (U : Finset V)
    (hM : C.transfer U = walshMatrix n K) :
    (d : ℝ) * (1 - delta d (2 ^ n)) * ((2 : ℝ) ^ n) ^ exponent d ≤ (C.wires U : ℝ) := by
  have hN : (0 : ℝ) < 2 ^ n := by positivity
  have hv : price P ((d : ℝ) - 1) (C.transfer U) = ((2 : ℝ) ^ n) ^ exponent d := by
    rw [hM, price_walsh P hP h2 n d (by omega)]
    push_cast
    rfl
  apply skip_lower_of_value P hP hd C U hv (delta_nonneg d _ hN.le)
  have card : (Fintype.card (Fin n → ZMod 2) : ℝ) = 2 ^ n := by simp [ZMod.card]
  rw [card]
  exact delta_large d (by omega) hN

/-- **Depth two with direct wires**, Walsh–Hadamard: `S ≥ 2 · 2^(n E_2) - 2^n`. -/
theorem walsh_two_lower_of_plane (hP : FourierPlaneLaws P) (h2 : (2 : K) ≠ 0) {n : ℕ}
    (C : Net K (Fin n → ZMod 2) (Fin n → ZMod 2) V 2) (U : Finset V)
    (hM : C.transfer U = walshMatrix n K) :
    2 * ((2 : ℝ) ^ n) ^ exponent 2 - 2 ^ n ≤ (C.wires U : ℝ) := by
  have hv : price P ((2 : ℕ) - 1 : ℝ) (C.transfer U) = ((2 : ℝ) ^ n) ^ exponent 2 := by
    rw [hM, price_walsh P hP h2 n 2 (by norm_num)]
    push_cast
    rfl
  have := two_lower_of_value P hP C U hv
  have card : (Fintype.card (Fin n → ZMod 2) : ℝ) = 2 ^ n := by simp [ZMod.card]
  rwa [card] at this

omit [DecidableEq V] in
/-- A circuit whose only wires go from inputs straight to outputs. -/
def directNet (R : Type) [Fintype R] [DecidableEq R] (d : ℕ) (hd : 0 < d) :
    Net K R R Empty d where
  depth := hd
  forward := ⟨fun v ↦ v.elim, fun v ↦ v.elim, fun v ↦ v.elim, fun v ↦ v.elim, fun v ↦ v.elim⟩
  below v := v.elim
  sink := 0
  direct := 1

/-- **The largeness condition is needed.** For `d ≥ 2` the identity matrix has price `N`
but is computed with `N < d N` wires. -/
theorem identity_example (hP : FourierPlaneLaws P) (hd : 2 ≤ d) (R : Type) [Fintype R]
    [DecidableEq R] [Nonempty R] :
    (directNet (K := K) R d (by omega)).transfer ∅ = 1 ∧
      ((directNet (K := K) R d (by omega)).wires ∅ : ℝ) = Fintype.card R ∧
      ((directNet (K := K) R d (by omega)).wires ∅ : ℝ) <
        d * price P ((d : ℝ) - 1) (1 : Matrix R R K) := by
  have hw : ((directNet (K := K) R d (by omega)).wires ∅ : ℝ) = Fintype.card R := by
    have row (o : R) : nnz ((1 : Matrix R R K) o) = 1 := by
      have : nz ((1 : Matrix R R K) o) = {o} := by
        ext j
        simp [mem_nz, Matrix.one_apply, eq_comm]
      rw [nnz, this, Finset.card_singleton]
    simp [wires, inside, bypass, directNet, row]
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨Net.transfer_empty _, hw, ?_⟩
  rw [hw, price_identity P hP (by linarith) R]
  have : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos
  nlinarith

end FourierEndpoint.WireNetwork.Net
