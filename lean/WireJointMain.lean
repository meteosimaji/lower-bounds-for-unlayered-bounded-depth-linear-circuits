import WireBlend
import WireJointResult
import WireProfileMain

namespace FourierEndpoint.WireNetwork.Net

open OAI.LinearAlgebra.FiniteFourier OAI.LinearAlgebra.SpectralBooks Spectral

variable {K : Type} [Field K] [DecidableEq K] {V : Type*} [DecidableEq V] {d : ℕ}
  {I O : Type} [Fintype I] [Fintype O]

theorem joint_lower (hd : 3 ≤ d) (C : Net K I O V d) (U : Finset V)
    {z : ℝ} (hz : 0 ≤ z) (hl : z < 1) :
    (d:ℝ)*z*Phi K d (C.transfer U) ≤
      (C.wires U:ℝ) + rankCharge d (d-1) z*↑(min (Fintype.card I) (Fintype.card O)) :=
  C.price_joint hd _ _ U (phi_step (by omega) (by omega)) hz hl

theorem joint_relay_lower (hd : 4 ≤ d) (C : Net K I O V d) (U : Finset V)
    {z : ℝ} (hz : 0 ≤ z) (hl : z < 1) :
    (d:ℝ)*z*Phi K d (C.transfer U) ≤
      (C.wires U:ℝ) + ((Fintype.card I:ℝ)+Fintype.card O) +
      rankCharge d (d-3) z*↑(min (Fintype.card I) (Fintype.card O)) := by
  classical
  exact C.price_joint_relay hd _ _ U (phi_step (by omega) (by omega)) hz hl

theorem four_joint_lower (C : Net K I O V 4) (U : Finset V)
    {z : ℝ} (hz : 0 ≤ z) (hl : z < 1) :
    4*z*Phi K 4 (C.transfer U) ≤ (C.wires U : ℝ) +
      ((Fintype.card I:ℝ)+Fintype.card O) +
      z^4/(1-z^2)^2 * ↑(min (Fintype.card I) (Fintype.card O)) := by
  classical
  exact C.price_four_joint _ _ U (phi_step (by decide) (by decide)) hz hl

theorem four_square_ratio {P N : ℝ} (C : Net K I O V 4) (U : Finset V)
    (hI : (Fintype.card I:ℝ) = N) (hO : (Fintype.card O:ℝ) = N)
    (hP : Phi K 4 (C.transfer U) = P) {z : ℝ} (hz : 0 ≤ z) (hl : z < 1) :
    4*z*P - (2 + z^4/(1-z^2)^2)*N ≤ (C.wires U:ℝ) := by
  have h := C.four_joint_lower U hz hl
  rw [hP,Nat.cast_min,hI,hO,min_self] at h
  linarith only [h]

theorem four_blend_lower (C : Net K I O V 4) (U : Finset V)
    {z : ℝ} (hz : 0 ≤ z) (hl : z < 1) :
    (8*z+4)*Phi K 4 (C.transfer U) ≤
      3*((C.wires U:ℝ) + ((Fintype.card I:ℝ)+Fintype.card O)) +
        4*(z^4/(1-z^2)^2)*↑(min (Fintype.card I) (Fintype.card O)) := by
  classical
  exact C.price_four_blend _ _ U (phi_step (by decide) (by decide)) hz hl

theorem four_blend_ratio {P N : ℝ} (C : Net K I O V 4) (U : Finset V)
    (hI : (Fintype.card I:ℝ) = N) (hO : (Fintype.card O:ℝ) = N)
    (hP : Phi K 4 (C.transfer U) = P) {z : ℝ} (hz : 0 ≤ z) (hl : z < 1) :
    (8*z+4)*P - (6+4*(z^4/(1-z^2)^2))*N ≤ 3*(C.wires U:ℝ) := by
  have h := C.four_blend_lower U hz hl
  rw [hP,Nat.cast_min,hI,hO,min_self] at h
  linarith only [h]

theorem endpoint_coefficient_necessary (K : Type) [Field K] [DecidableEq K] (hd : 2 ≤ d)
    {c : ℝ} (h : ∀ C : Net K Unit Unit Empty d,
      (d:ℝ)*Phi K d (C.transfer ∅) ≤ (C.wires ∅:ℝ) + c*(Fintype.card Unit+Fintype.card Unit:ℝ)) :
    ((d:ℝ)-1)/2 ≤ c := by
  obtain ⟨p,a,b,_⟩ := identity_needs_largeness (K:=K) hd Unit
  have hh := h (directNet (K:=K) Unit d (by omega))
  rw [a,p,b] at hh
  norm_num at hh
  linarith only [hh]

variable {G : Type} [AddCommGroup G] [Fintype G]

theorem fourier_joint_relay (h : Admissible G K) (hd : 4 ≤ d)
    (C : Net K G (Character G K) V d) (U : Finset V) (hM : C.transfer U = fourierMatrix G K)
    {z : ℝ} (hz : 0 ≤ z) (hl : z < 1) :
    (d:ℝ)*z*(Fintype.card G:ℝ)^exponent d -
      (2 + rankCharge d (d-3) z)*Fintype.card G ≤ (C.wires U:ℝ) := by
  have bound := C.joint_relay_lower hd U hz hl
  rw [hM,Phi_fourier h d (by omega),card_character G K h,min_self] at bound
  linarith only [bound]

theorem walsh_joint_relay (h2 : (2 : K) ≠ 0) {n : ℕ} (hd : 4 ≤ d)
    (C : Net K (Fin n → ZMod 2) (Fin n → ZMod 2) V d) (U : Finset V)
    (hM : C.transfer U = walshMatrix n K) {z : ℝ} (hz : 0 ≤ z) (hl : z < 1) :
    (d:ℝ)*z*((2:ℝ)^n)^exponent d -
      (2 + rankCharge d (d-3) z)*(2:ℝ)^n ≤ (C.wires U:ℝ) := by
  have bound := C.joint_relay_lower hd U hz hl
  rw [hM,Phi_walsh h2 n d (by omega),min_self] at bound
  simp only [Fintype.card_fun,Fintype.card_fin,ZMod.card,Nat.cast_pow,Nat.cast_ofNat] at bound
  linarith only [bound]

theorem fourier_four_joint (h : Admissible G K)
    (C : Net K G (Character G K) V 4) (U : Finset V) (hM : C.transfer U = fourierMatrix G K)
    {z : ℝ} (hz : 0 ≤ z) (hl : z < 1) :
    4*z*(Fintype.card G:ℝ)^exponent 4 - (2 + z^4/(1-z^2)^2)*Fintype.card G ≤
      (C.wires U:ℝ) :=
  C.four_square_ratio U rfl (by rw [card_character G K h])
    (by rw [hM,Phi_fourier h 4 (by decide)]) hz hl

theorem walsh_four_joint (h2 : (2 : K) ≠ 0) {n : ℕ}
    (C : Net K (Fin n → ZMod 2) (Fin n → ZMod 2) V 4) (U : Finset V)
    (hM : C.transfer U = walshMatrix n K) {z : ℝ} (hz : 0 ≤ z) (hl : z < 1) :
    4*z*((2:ℝ)^n)^exponent 4 - (2 + z^4/(1-z^2)^2)*(2:ℝ)^n ≤ (C.wires U:ℝ) :=
  C.four_square_ratio U (by simp [ZMod.card]) (by simp [ZMod.card])
    (by rw [hM,Phi_walsh h2 n 4 (by decide)]; push_cast; rfl) hz hl

theorem fourier_four_blend (h : Admissible G K)
    (C : Net K G (Character G K) V 4) (U : Finset V) (hM : C.transfer U = fourierMatrix G K)
    {z : ℝ} (hz : 0 ≤ z) (hl : z < 1) :
    (8*z+4)*(Fintype.card G:ℝ)^exponent 4 - (6+4*(z^4/(1-z^2)^2))*Fintype.card G ≤
      3*(C.wires U:ℝ) :=
  C.four_blend_ratio U rfl (by rw [card_character G K h])
    (by rw [hM,Phi_fourier h 4 (by decide)]) hz hl

theorem walsh_four_blend (h2 : (2 : K) ≠ 0) {n : ℕ}
    (C : Net K (Fin n → ZMod 2) (Fin n → ZMod 2) V 4) (U : Finset V)
    (hM : C.transfer U = walshMatrix n K) {z : ℝ} (hz : 0 ≤ z) (hl : z < 1) :
    (8*z+4)*((2:ℝ)^n)^exponent 4 - (6+4*(z^4/(1-z^2)^2))*(2:ℝ)^n ≤ 3*(C.wires U:ℝ) :=
  C.four_blend_ratio U (by simp [ZMod.card]) (by simp [ZMod.card])
    (by rw [hM,Phi_walsh h2 n 4 (by decide)]; push_cast; rfl) hz hl

end FourierEndpoint.WireNetwork.Net
