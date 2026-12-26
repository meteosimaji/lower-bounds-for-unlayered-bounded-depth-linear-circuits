import WireAllSizes
import WireJointMain

namespace FourierEndpoint.WireNetwork

open OAI.LinearAlgebra.FiniteFourier Spectral

theorem all_sizes_strict {d : ℕ} (hd : 2 ≤ d) {N S : ℝ} (hN : 1 < N)
    (h : (d:ℝ)*N^exponent d ≤ ((d:ℝ)-1)*S + N) :
    N^exponent d < S := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hp : 0 < (d:ℝ) := by linarith
  have he : 1 < exponent d := by
    have g := exponent_gap d (by omega)
    have hpos : 0 < 1/(2*(d:ℝ)^2) := by positivity
    linarith
  have hP : N < N^exponent d := by
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt hN he
  by_contra! hs
  linarith only [hP,h,mul_le_mul_of_nonneg_left hs (by linarith : 0 ≤ (d:ℝ)-1)]

namespace Net

variable {K : Type} [Field K] [DecidableEq K] {V : Type*} [DecidableEq V] {d : ℕ}
  {I O : Type} [Fintype I] [Fintype O]

theorem all_sizes_lower (hd : 2 ≤ d) (C : Net K I O V d) (U : Finset V) {c : ℝ}
    (hc : 1 ≤ c) (hc' : c ≤ d) (bound : ((d-1:ℕ):ℝ)^(d-1) ≤ c^d) :
    (d:ℝ)*Phi K d (C.transfer U) ≤ c*(C.wires U:ℝ) +
      ((d:ℝ)-c)*↑(min (Fintype.card I) (Fintype.card O)) := by
  exact C.price_all_sizes U hd (tensorPrice (canonicalPlane K) (canonicalPlane_laws K) d hd).unit
    hc hc' bound

theorem baseline_lower (hd : 2 ≤ d) (C : Net K I O V d) (U : Finset V) :
    Phi K d (C.transfer U) ≤ (C.wires U:ℝ) := by
  exact C.price_le U ((tensorPrice (canonicalPlane K) (canonicalPlane_laws K) d hd).unit.priced
    (by omega))

theorem all_sizes_simple (hd : 2 ≤ d) (C : Net K I O V d) (U : Finset V) :
    (d:ℝ)*Phi K d (C.transfer U) ≤ ((d:ℝ)-1)*(C.wires U : ℝ) +
      ↑(min (Fintype.card I) (Fintype.card O)) :=
  C.price_all_sizes_simple U hd (tensorPrice (canonicalPlane K) (canonicalPlane_laws K) d hd).unit

variable {G : Type} [AddCommGroup G] [Fintype G]

theorem fourier_all_sizes (h : Admissible G K) (hd : 2 ≤ d)
    (C : Net K G (Character G K) V d) (U : Finset V) (hM : C.transfer U = fourierMatrix G K) :
    (d:ℝ)*(Fintype.card G:ℝ)^exponent d ≤
      ((d:ℝ)-1)*(C.wires U:ℝ) + (Fintype.card G:ℝ) := by
  have bound := C.all_sizes_simple hd U
  rwa [hM,Phi_fourier h d (by omega),card_character G K h,min_self] at bound

theorem walsh_all_sizes (h2 : (2 : K) ≠ 0) {n : ℕ} (hd : 2 ≤ d)
    (C : Net K (Fin n → ZMod 2) (Fin n → ZMod 2) V d) (U : Finset V)
    (hM : C.transfer U = walshMatrix n K) :
    (d:ℝ)*((2:ℝ)^n)^exponent d ≤ ((d:ℝ)-1)*(C.wires U:ℝ) + (2:ℝ)^n := by
  have bound := C.all_sizes_simple hd U
  rw [hM,Phi_walsh h2 n d (by omega),min_self] at bound
  simpa only [Fintype.card_fun,Fintype.card_fin,ZMod.card,Nat.cast_pow,Nat.cast_ofNat] using bound

theorem fourier_strict (h : Admissible G K) (hd : 2 ≤ d) (hN : 1 < Fintype.card G)
    (C : Net K G (Character G K) V d) (U : Finset V) (hM : C.transfer U = fourierMatrix G K) :
    (Fintype.card G:ℝ)^exponent d < (C.wires U:ℝ) :=
  all_sizes_strict hd (by exact_mod_cast hN) (C.fourier_all_sizes h hd U hM)

theorem walsh_strict (h2 : (2 : K) ≠ 0) {n : ℕ} (hd : 2 ≤ d) (hn : 0 < n)
    (C : Net K (Fin n → ZMod 2) (Fin n → ZMod 2) V d) (U : Finset V)
    (hM : C.transfer U = walshMatrix n K) :
    ((2:ℝ)^n)^exponent d < (C.wires U:ℝ) :=
  all_sizes_strict hd (one_lt_pow₀ (by norm_num) hn.ne') (C.walsh_all_sizes h2 hd U hM)

end Net
end FourierEndpoint.WireNetwork
