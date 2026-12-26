import WireRatio
import WireFirstMain

namespace FourierEndpoint.WireNetwork.Net

open OAI.LinearAlgebra.FiniteFourier OAI.LinearAlgebra.SpectralBooks Spectral Finset

variable {K : Type} [Field K] [DecidableEq K] {V : Type*} [DecidableEq V] {d : ℕ}
  {I O : Type} [Fintype I] [Fintype O]

theorem phi_step (hd : 2 ≤ d) (hd' : 2 ≤ d-1) (M : Matrix O I K) :
    (tensorPrice (canonicalPlane K) (canonicalPlane_laws K) d hd).value M ^ d ≤
      (M.rank : ℝ) *
      (tensorPrice (canonicalPlane K) (canonicalPlane_laws K) (d-1) hd').value M ^ (d-1) := by
  have w : (((d-1 : ℕ) : ℝ) - 1) = (d : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    ring
  rw [tensorPrice_value, tensorPrice_value, w]
  exact price_interpolate _ (canonicalPlane_laws K) d hd M

theorem two_min_lower (C : Net K I O V 2) (U : Finset V) :
    2 * Phi K 2 (C.transfer U) ≤ (C.wires U : ℝ) + ↑(min (Fintype.card I) (Fintype.card O)) := by
  have h := canonicalPlane_laws K
  have q := unitPrice (canonicalPlane K) h (O := O) (I := I) 1 le_rfl (((2 : ℕ) : ℝ) - 2)
    (by norm_num)
  exact C.price_two_min (tensorPrice (canonicalPlane K) h 2 le_rfl) U q
    (fun M => by
      rw [tensorPrice_value]
      simpa only [show (2 : ℕ) - 1 = 1 from rfl,pow_one] using price_interpolate _ h 2 le_rfl M)

theorem two_half_lower (C : Net K I O V 2) (U : Finset V) :
    2 * Phi K 2 (C.transfer U) ≤ (C.wires U : ℝ) +
      ((Fintype.card I : ℝ) + Fintype.card O) / 2 := by
  have l := (Nat.cast_le (α := ℝ)).mpr (min_le_left (Fintype.card I) (Fintype.card O))
  have r := (Nat.cast_le (α := ℝ)).mpr (min_le_right (Fintype.card I) (Fintype.card O))
  linarith [C.two_min_lower U]

theorem profile_lower [Fintype V] (hd : 3 ≤ d) (C : Net K I O V d) (U : Finset V) :
    (d : ℝ) * Phi K d (C.transfer U) ≤ (C.wires U : ℝ) +
      ((d-1 : ℕ) : ℝ) * ∑ j ∈ range (d-1), C.cutError U j := by
  exact C.price_cut_profile hd _ _ U (phi_step (by omega) (by omega))

theorem packed_lower (hd : 2 ≤ d) (C : Net K I O V d) (U : Finset V) :
    (d : ℝ) * Phi K d (C.transfer U) ≤ (C.wires U : ℝ) + cutFactor d (d-1) *
        (((min (Fintype.card I) (Fintype.card O) : ℕ) : ℝ) * (C.wires U : ℝ)^(d-2)) ^
          (1 / ((d-1 : ℕ) : ℝ)) := by
  rcases eq_or_lt_of_le hd with e|h
  · subst d
    norm_num [cutFactor,cutTerm]
    simpa only [Nat.cast_min] using C.two_min_lower U
  exact C.price_packed h _ _ U (phi_step hd (by omega))

theorem packed_relay_lower (hd : 3 ≤ d) (C : Net K I O V d) (U : Finset V) :
    (d : ℝ) * Phi K d (C.transfer U) ≤
      ((C.wires U + (Fintype.card I + Fintype.card O) : ℕ) : ℝ) +
      cutFactor d (d-3) *
        (((min (Fintype.card I) (Fintype.card O) : ℕ) : ℝ) *
          ((C.wires U + (Fintype.card I + Fintype.card O) : ℕ) : ℝ)^(d-2)) ^
            (1 / ((d-1 : ℕ) : ℝ)) := by
  classical
  exact C.price_packed_relay hd _ _ U (phi_step (by omega) (by omega))

theorem four_relay_lower (C : Net K I O V 4) (U : Finset V) :
    let T : ℝ := (C.wires U : ℝ) + ((Fintype.card I : ℝ) + Fintype.card O)
    4 * Phi K 4 (C.transfer U) ≤ T + 3 * ((1 : ℝ)/4)^(1/(3:ℝ)) *
      (((min (Fintype.card I) (Fintype.card O) : ℕ) : ℝ) * T^2)^(1/(3:ℝ)) := by
  have h := C.packed_relay_lower (by decide) U
  rw [show 4-3=1 from rfl,cutFactor_four_relay] at h
  norm_num at h ⊢
  exact h

theorem packed_value_ratio (hd : 2 ≤ d) (C : Net K I O V d) (U : Finset V)
    {P a : ℝ} (hP : 0 ≤ P) (hv : Phi K d (C.transfer U) = P) (had : a ≤ d)
    (test : cutFactor d (d-1)^(d-1)*↑(min (Fintype.card I) (Fintype.card O))*a^(d-2) ≤
      ((d:ℝ)-a)^(d-1)*P) :
    a*P ≤ (C.wires U : ℝ) := by
  have h := C.packed_lower hd U
  rw [hv] at h
  exact packed_ratio hd hP (Nat.cast_nonneg _) (Nat.cast_nonneg _) (cutFactor_nonneg _ _) h had test

theorem relay_value_ratio (hd : 3 ≤ d) (C : Net K I O V d) (U : Finset V)
    {P a : ℝ} (hP : 0 ≤ P) (hv : Phi K d (C.transfer U) = P) (had : a ≤ d)
    (test : cutFactor d (d-3)^(d-1)*↑(min (Fintype.card I) (Fintype.card O))*a^(d-2) ≤
      ((d:ℝ)-a)^(d-1)*P) :
    a*P - ((Fintype.card I:ℝ)+Fintype.card O) ≤ (C.wires U : ℝ) := by
  have h := C.packed_relay_lower hd U
  rw [hv, Nat.cast_add, Nat.cast_add] at h
  exact sub_le_iff_le_add.mpr
    (packed_ratio (by omega) hP (by positivity) (Nat.cast_nonneg _) (cutFactor_nonneg _ _) h had test)

end FourierEndpoint.WireNetwork.Net
