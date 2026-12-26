import WireMain
import WireFirstSkipBridge
import WireFirstDeficit
import WireThree
import WireRelayPrice
import WireRelayExcess

/-! The first-skipped-level bound for the spectral price, without any hypothesis.
The depth-`d` price is `Φ_d` and the depth-`(d-1)` price used for the paths that
skip a level is `Φ_{d-1}`; the two are related by interpolation through the rank.
At depth two the bound is the direct-wire theorem `two_lower`. -/
namespace FourierEndpoint.WireNetwork.Net

open OAI.LinearAlgebra.FiniteFourier OAI.LinearAlgebra.SpectralBooks Spectral

variable {K : Type} [Field K] [DecidableEq K] {V : Type*} [DecidableEq V] {d : ℕ}

/-- A circuit of depth `d ≥ 2` with `N` outputs and `S` wires, whose
wires may skip levels, computing `M`, satisfies
`d Φ_d(M) ≤ S + (d-1)² (N S^(d-2))^(1/(d-1))`. -/
theorem first_lower {I O : Type} [Fintype I] [Fintype O] (hd : 2 ≤ d) (C : Net K I O V d)
    (U : Finset V) :
    (d : ℝ) * Phi K d (C.transfer U) ≤ (C.wires U : ℝ) +
      (((d-1 : ℕ) : ℝ)^2) *
        ((Fintype.card O : ℝ) * (C.wires U : ℝ)^(d-2)) ^ (1 / ((d-1 : ℕ) : ℝ)) := by
  rcases (show d = 2 ∨ 3 ≤ d by omega) with rfl | h3
  · have two := C.two_lower U
    rw [FourierEndpoint.FirstSkip.depth_two_error]
    push_cast
    linarith
  · have hd1 : 2 ≤ d - 1 := by omega
    have w : (((d-1 : ℕ) : ℝ) - 1) = (d : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      ring
    exact C.price_first_skip_complete h3
      (tensorPrice (canonicalPlane K) (canonicalPlane_laws K) d hd)
      (tensorPrice (canonicalPlane K) (canonicalPlane_laws K) (d-1) hd1) U
      (fun M => by
        rw [tensorPrice_value, tensorPrice_value, w]
        exact price_interpolate _ (canonicalPlane_laws K) d hd M)

/-- **Depth three, shared relays.** `3 Φ_3(M) ≤ S + |I| + N`. -/
theorem three_shared_lower {I O : Type} [Fintype I] [Fintype O] (C : Net K I O V 3)
    (U : Finset V) :
    3 * Phi K 3 (C.transfer U) ≤ (C.wires U : ℝ) + Fintype.card I + Fintype.card O := by
  classical
  exact C.price_three_shared (tensorPrice (canonicalPlane K) (canonicalPlane_laws K) 3 (by norm_num)) U


/-- **Relay chains, spectral price.** For `d ≥ 3`, with `S' = S + (d-2)(|I|+N)`,
`d Φ_d(M) ≤ S' + (d-3)(d-1) (N S'^(d-2))^(1/(d-1))`. -/
theorem relay_lower {I O : Type} [Fintype I] [Fintype O] (hd : 3 ≤ d) (C : Net K I O V d)
    (U : Finset V) :
    (d : ℝ) * Phi K d (C.transfer U) ≤
      ((C.wires U + (d-2) * (Fintype.card I + Fintype.card O) : ℕ) : ℝ) +
      ((d-3 : ℕ) : ℝ) * ((d-1 : ℕ) : ℝ) *
        ((Fintype.card O : ℝ) *
          ((C.wires U + (d-2) * (Fintype.card I + Fintype.card O) : ℕ) : ℝ)^(d-2)) ^
            (1 / ((d-1 : ℕ) : ℝ)) := by
  classical
  have hd' : 2 ≤ d := by omega
  have hd1 : 2 ≤ d - 1 := by omega
  have w : (((d-1 : ℕ) : ℝ) - 1) = (d : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    ring
  exact C.price_relay hd
    (tensorPrice (canonicalPlane K) (canonicalPlane_laws K) d hd')
    (tensorPrice (canonicalPlane K) (canonicalPlane_laws K) (d-1) hd1) U
    (fun M => by
      rw [tensorPrice_value, tensorPrice_value, w]
      exact price_interpolate _ (canonicalPlane_laws K) d hd' M)

/-- **Interior skips, spectral price.** For `d ≥ 3`,
`d Φ_d(M) ≤ S + (d-2)(|I|+N) + E`. -/
theorem interior_lower {I O : Type} [Fintype I] [Fintype O] [Fintype V] (hd : 3 ≤ d)
    (C : Net K I O V d) (U : Finset V) :
    (d : ℝ) * Phi K d (C.transfer U) ≤
      (C.wires U : ℝ) + ((d-2 : ℕ) : ℝ) * (Fintype.card I + Fintype.card O) +
        (C.interiorExcess U : ℝ) := by
  classical
  exact C.price_interior hd (tensorPrice (canonicalPlane K) (canonicalPlane_laws K) d (by omega)) U

/-- If the exact price is `N^E`,
the circuit has at least `d (1-δ) N^E` wires, with
`δ = (d-1)² d^(-1/(d-1)) N^(-(E-1)/(d-1))`. -/
theorem first_lower_relative {I O : Type} [Fintype I] [Fintype O] (hd : 2 ≤ d)
    (C : Net K I O V d) (U : Finset V) {E : ℝ} (hN : 0 < (Fintype.card O : ℝ))
    (hvalue : Phi K d (C.transfer U) = (Fintype.card O : ℝ) ^ E) :
    (d : ℝ) * (1 - FourierEndpoint.FirstSkip.delta d (Fintype.card O) E) *
      (Fintype.card O : ℝ) ^ E ≤ (C.wires U : ℝ) := by
  have main := C.first_lower hd U
  rw [hvalue] at main
  exact FourierEndpoint.FirstSkip.relative_complete d hd (Real.rpow_nonneg hN.le _)
    (Nat.cast_nonneg _) hN.le (FourierEndpoint.FirstSkip.delta_nonneg d hN.le) main
    (FourierEndpoint.FirstSkip.delta_large d hd hN).le

/-- The relative loss for an exact exponent `E_d` tends to zero:
`δ ≤ (d-1)² N^(-1/(2d²(d-1)))` for `N ≥ 1`. -/
theorem first_delta_le (hd : 2 ≤ d) {N : ℝ} (hN : 1 ≤ N) :
    FourierEndpoint.FirstSkip.delta d N (exponent d) ≤
      (((d-1 : ℕ) : ℝ)^2) * N ^ (-(1 / (2 * (d : ℝ)^2)) / ((d-1 : ℕ) : ℝ)) := by
  have hc : (0 : ℝ) < ((d-1 : ℕ) : ℝ) := by
    have : 1 ≤ d - 1 := by omega
    exact_mod_cast this
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hb : (d : ℝ) ^ (-1 / ((d-1 : ℕ) : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hd1 (div_nonpos_of_nonpos_of_nonneg (by norm_num) hc.le)
  have gap := exponent_gap d (by omega)
  have he : -(exponent d - 1) / ((d-1 : ℕ) : ℝ) ≤ -(1 / (2 * (d : ℝ)^2)) / ((d-1 : ℕ) : ℝ) := by
    rw [neg_div, neg_div]
    exact neg_le_neg (div_le_div_of_nonneg_right gap hc.le)
  have hn := Real.rpow_le_rpow_of_exponent_le hN he
  unfold FourierEndpoint.FirstSkip.delta
  calc (((d-1 : ℕ) : ℝ)^2) * (d : ℝ) ^ (-1 / ((d-1 : ℕ) : ℝ)) *
        N ^ (-(exponent d - 1) / ((d-1 : ℕ) : ℝ))
      ≤ (((d-1 : ℕ) : ℝ)^2) * 1 * N ^ (-(1 / (2 * (d : ℝ)^2)) / ((d-1 : ℕ) : ℝ)) := by
        gcongr
    _ = _ := by ring

variable {G : Type} [AddCommGroup G] [Fintype G]

/-- **Character tables.** For an admissible abelian group of order `N`,
`d N^(E_d) ≤ S + (d-1)² (N S^(d-2))^(1/(d-1))`. -/
theorem fourier_first_lower (h : Admissible G K) (hd : 2 ≤ d)
    (C : Net K G (Character G K) V d) (U : Finset V) (hM : C.transfer U = fourierMatrix G K) :
    (d : ℝ) * (Fintype.card G : ℝ) ^ exponent d ≤ (C.wires U : ℝ) +
      (((d-1 : ℕ) : ℝ)^2) *
        ((Fintype.card G : ℝ) * (C.wires U : ℝ)^(d-2)) ^ (1 / ((d-1 : ℕ) : ℝ)) := by
  have main := C.first_lower hd U
  rwa [hM, Phi_fourier h d (by omega), card_character G K h] at main

/-- **Character tables, relative form.** `S ≥ d (1-δ) N^(E_d)` with
`δ = (d-1)² d^(-1/(d-1)) N^(-(E_d-1)/(d-1))`. -/
theorem fourier_first_relative (h : Admissible G K) (hd : 2 ≤ d)
    (C : Net K G (Character G K) V d) (U : Finset V) (hM : C.transfer U = fourierMatrix G K) :
    (d : ℝ) * (1 - FourierEndpoint.FirstSkip.delta d (Fintype.card G) (exponent d)) *
      (Fintype.card G : ℝ) ^ exponent d ≤ (C.wires U : ℝ) := by
  have card : (Fintype.card (Character G K) : ℝ) = Fintype.card G := by
    rw [card_character G K h]
  have hN : 0 < (Fintype.card (Character G K) : ℝ) := by
    rw [card]
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨0⟩
  have main := C.first_lower_relative hd U hN (E := exponent d)
    (by rw [hM, Phi_fourier h d (by omega), card])
  rwa [card] at main

/-- **Walsh–Hadamard.** Over a field with `2 ≠ 0`, with `N = 2^n`,
`d N^(E_d) ≤ S + (d-1)² (N S^(d-2))^(1/(d-1))`. -/
theorem walsh_first_lower (h2 : (2 : K) ≠ 0) {n : ℕ} (hd : 2 ≤ d)
    (C : Net K (Fin n → ZMod 2) (Fin n → ZMod 2) V d) (U : Finset V)
    (hM : C.transfer U = walshMatrix n K) :
    (d : ℝ) * ((2 : ℝ) ^ n) ^ exponent d ≤ (C.wires U : ℝ) +
      (((d-1 : ℕ) : ℝ)^2) *
        (((2 : ℝ) ^ n) * (C.wires U : ℝ)^(d-2)) ^ (1 / ((d-1 : ℕ) : ℝ)) := by
  have main := C.first_lower hd U
  have card : (Fintype.card (Fin n → ZMod 2) : ℝ) = (2 : ℝ) ^ n := by
    simp [ZMod.card]
  rw [hM, Phi_walsh h2 n d (by omega), card] at main
  push_cast at main
  exact main

/-- **Walsh–Hadamard, relative form.** -/
theorem walsh_first_relative (h2 : (2 : K) ≠ 0) {n : ℕ} (hd : 2 ≤ d)
    (C : Net K (Fin n → ZMod 2) (Fin n → ZMod 2) V d) (U : Finset V)
    (hM : C.transfer U = walshMatrix n K) :
    (d : ℝ) * (1 - FourierEndpoint.FirstSkip.delta d ((2 : ℝ) ^ n) (exponent d)) *
      ((2 : ℝ) ^ n) ^ exponent d ≤ (C.wires U : ℝ) := by
  have card : (Fintype.card (Fin n → ZMod 2) : ℝ) = (2 : ℝ) ^ n := by
    simp [ZMod.card]
  have hN : 0 < (Fintype.card (Fin n → ZMod 2) : ℝ) := by
    rw [card]
    positivity
  have main := C.first_lower_relative hd U hN (E := exponent d)
    (by rw [hM, Phi_walsh h2 n d (by omega), card]; push_cast; rfl)
  rwa [card] at main

/-- **Character tables in depth three.** `S ≥ 3 N^(E_3) - 2N`. -/
theorem fourier_three_lower (h : Admissible G K) (C : Net K G (Character G K) V 3)
    (U : Finset V) (hM : C.transfer U = fourierMatrix G K) :
    3 * (Fintype.card G : ℝ) ^ exponent 3 - 2 * Fintype.card G ≤ (C.wires U : ℝ) := by
  have main := C.three_shared_lower U
  rw [hM, Phi_fourier h 3 (by norm_num), card_character G K h] at main
  linarith

/-- **Walsh–Hadamard in depth three.** `S ≥ 3 N^(E_3) - 2N` with `N = 2^n`. -/
theorem walsh_three_lower (h2 : (2 : K) ≠ 0) {n : ℕ}
    (C : Net K (Fin n → ZMod 2) (Fin n → ZMod 2) V 3) (U : Finset V)
    (hM : C.transfer U = walshMatrix n K) :
    3 * ((2 : ℝ) ^ n) ^ exponent 3 - 2 * (2 : ℝ) ^ n ≤ (C.wires U : ℝ) := by
  have main := C.three_shared_lower U
  have card : (Fintype.card (Fin n → ZMod 2) : ℝ) = (2 : ℝ) ^ n := by
    simp [ZMod.card]
  rw [hM, Phi_walsh h2 n 3 (by norm_num), card] at main
  push_cast at main
  linarith

end FourierEndpoint.WireNetwork.Net
