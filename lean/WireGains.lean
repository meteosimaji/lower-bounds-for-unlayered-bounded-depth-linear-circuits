import WireFiniteRatios

namespace FourierEndpoint.WireNetwork.Net

open OAI.LinearAlgebra.FiniteFourier Spectral

variable {K : Type} [Field K] [DecidableEq K] {V : Type*} [DecidableEq V] {d : ℕ}
  {I O : Type} [Fintype I] [Fintype O]

theorem joint_gain (hd : 3 ≤ d) (C : Net K I O V d) (U : Finset V)
    {P r : ℝ} (hv : Phi K d (C.transfer U) = P) (hP : 0 ≤ P) (hr : 0 < r)
    (hR : (↑(min (Fintype.card I) (Fintype.card O)) : ℝ) = P*r^(d-1))
    (hx : ((d-1:ℕ):ℝ)*((d-2:ℕ):ℝ)*r < 1) :
    let x : ℝ := ((d-1:ℕ):ℝ)*((d-2:ℕ):ℝ)*r
    ((d:ℝ)-((d-1:ℕ):ℝ)*((d-1:ℕ):ℝ)*r-x^2/(1-x))*P ≤ (C.wires U:ℝ) := by
  apply joint_remainder hd (by omega) hP hr hR hx
  intro z hz hl
  have h := C.joint_lower hd U hz hl
  rwa [hv] at h

theorem joint_relay_gain (hd : 4 ≤ d) (C : Net K I O V d) (U : Finset V)
    {P r : ℝ} (hv : Phi K d (C.transfer U) = P) (hP : 0 ≤ P) (hr : 0 < r)
    (hR : (↑(min (Fintype.card I) (Fintype.card O)) : ℝ) = P*r^(d-1))
    (hx : ((d-3:ℕ):ℝ)*((d-2:ℕ):ℝ)*r < 1) :
    let x : ℝ := ((d-3:ℕ):ℝ)*((d-2:ℕ):ℝ)*r
    ((d:ℝ)-((d-3:ℕ):ℝ)*((d-1:ℕ):ℝ)*r-x^2/(1-x))*P ≤
      (C.wires U:ℝ)+((Fintype.card I:ℝ)+Fintype.card O) := by
  apply joint_remainder (by omega) (by omega) hP hr hR hx
  intro z hz hl
  have h := C.joint_relay_lower hd U hz hl
  rwa [hv] at h

theorem four_gain (C : Net K I O V 4) (U : Finset V)
    {P r : ℝ} (hv : Phi K 4 (C.transfer U) = P) (hP : 0 ≤ P) (hr : 0 < r) (hl : r ≤ 2)
    (hR : (↑(min (Fintype.card I) (Fintype.card O)) : ℝ) = P*r^3) :
    (4-3*r)*P ≤ (C.wires U:ℝ)+((Fintype.card I:ℝ)+Fintype.card O) := by
  apply four_scale hP hr hl hR
  intro z hz hl'
  have h := C.four_joint_lower U hz hl'
  rwa [hv] at h

theorem four_blend_gain (C : Net K I O V 4) (U : Finset V)
    {P r : ℝ} (hv : Phi K 4 (C.transfer U) = P) (hP : 0 ≤ P) (hr : 0 < r) (hl : r ≤ 2)
    (hR : 2*(↑(min (Fintype.card I) (Fintype.card O)) : ℝ) = P*r^3) :
    (4-2*r)*P ≤ (C.wires U:ℝ)+((Fintype.card I:ℝ)+Fintype.card O) := by
  let T := (C.wires U:ℝ)+((Fintype.card I:ℝ)+Fintype.card O)
  have h : (4-3*r)*P ≤ (3*T-4*P)/2 := by
    apply four_scale hP hr hl hR
    intro z hz hz'
    have b := C.four_blend_lower U hz hz'
    rw [hv] at b
    unfold T
    linarith only [b]
  unfold T at h
  linarith only [h]

variable {G : Type} [AddCommGroup G] [Fintype G]

theorem fourier_depth_gains (h : Admissible G K) (hn : (2:ℝ)^64 ≤ Fintype.card G) :
    (∀ (C : Net K G (Character G K) V 2) (U : Finset V), C.transfer U = fourierMatrix G K →
      (2-1/8192)*(Fintype.card G:ℝ)^exponent 2 ≤ (C.wires U:ℝ)) ∧
    (∀ (C : Net K G (Character G K) V 3) (U : Finset V), C.transfer U = fourierMatrix G K →
      (3-1/16)*(Fintype.card G:ℝ)^exponent 3 ≤ (C.wires U:ℝ)) ∧
    (∀ (C : Net K G (Character G K) V 4) (U : Finset V), C.transfer U = fourierMatrix G K →
      13/5*(Fintype.card G:ℝ)^exponent 4 ≤ (C.wires U:ℝ)) :=
  ⟨fun C U e => (certified_two (C.fourier_two_lower h U e)).2.1 hn,
   fun C U e => (certified_three (C.fourier_three_lower h U e)).2.1 hn,
   fun C U e => (C.fourier_four_guarantees h U e).1 hn⟩

theorem walsh_depth_gains (h2 : (2 : K) ≠ 0) {n : ℕ} (hn : 64 ≤ n) :
    (∀ (C : Net K (Fin n → ZMod 2) (Fin n → ZMod 2) V 2) (U : Finset V),
      C.transfer U = walshMatrix n K →
      (2-1/8192)*((2:ℝ)^n)^exponent 2 ≤ (C.wires U:ℝ)) ∧
    (∀ (C : Net K (Fin n → ZMod 2) (Fin n → ZMod 2) V 3) (U : Finset V),
      C.transfer U = walshMatrix n K →
      (3-1/16)*((2:ℝ)^n)^exponent 3 ≤ (C.wires U:ℝ)) ∧
    (∀ (C : Net K (Fin n → ZMod 2) (Fin n → ZMod 2) V 4) (U : Finset V),
      C.transfer U = walshMatrix n K →
      13/5*((2:ℝ)^n)^exponent 4 ≤ (C.wires U:ℝ)) := by
  have hN : (2:ℝ)^64 ≤ 2^n := pow_le_pow_right₀ (by norm_num) hn
  exact ⟨fun C U e => (certified_two (C.walsh_two_lower h2 U e)).2.1 hN,
    fun C U e => (certified_three (C.walsh_three_lower h2 U e)).2.1 hN,
    fun C U e => (C.walsh_four_guarantees h2 U e).1 hN⟩

end FourierEndpoint.WireNetwork.Net
