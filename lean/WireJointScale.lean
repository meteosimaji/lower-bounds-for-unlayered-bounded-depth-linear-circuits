import WireJointResult

open Finset

namespace FourierEndpoint.WireNetwork

theorem joint_scale {d J : ℕ} (hd : 3 ≤ d) (hj : 0 < J) {P S R r : ℝ}
    (hr : 0 < r) (hR : R = P*r^(d-1))
    (hx : (J:ℝ)*((d-2:ℕ):ℝ)*r < 1)
    (h : ∀ z : ℝ, 0 ≤ z → z < 1 → (d:ℝ)*z*P ≤ S + rankCharge d J z*R) :
    ((d:ℝ)*(1-(J:ℝ)*((d-2:ℕ):ℝ)*r)^((d:ℝ)⁻¹) - J*r)*P ≤ S := by
  let x : ℝ := (J:ℝ)*((d-2:ℕ):ℝ)*r
  let z : ℝ := (1-x)^((d:ℝ)⁻¹)
  have hm : 0 < ((d-2:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  have hp : 0 < x := by unfold x; positivity
  have h1 : 0 < 1-x := sub_pos.mpr hx
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hz : 0 ≤ z := Real.rpow_nonneg h1.le _
  have hl : z < 1 := Real.rpow_lt_one h1.le (by linarith) (by positivity)
  have he : z^d = 1-x := Real.rpow_inv_natCast_pow h1.le (by omega)
  have hcost : rankCharge d J z * R = J*r*P := by
    rw [rankCharge, he, sub_sub_cancel, hR, show d-1 = d-2+1 by omega,pow_succ]
    have hinv : (J:ℝ)*((d-2:ℕ):ℝ)/x = r⁻¹ := by dsimp [x]; field_simp
    rw [hinv,inv_pow]
    field_simp
  have main := h z hz hl
  rw [hcost] at main
  change ((d:ℝ)*z-J*r)*P ≤ S
  linarith only [main]

theorem joint_remainder {d J : ℕ} (hd : 3 ≤ d) (hj : 0 < J) {P S R r : ℝ}
    (hP : 0 ≤ P) (hr : 0 < r) (hR : R = P*r^(d-1))
    (hx : (J:ℝ)*((d-2:ℕ):ℝ)*r < 1)
    (h : ∀ z : ℝ, 0 ≤ z → z < 1 → (d:ℝ)*z*P ≤ S + rankCharge d J z*R) :
    let x : ℝ := (J:ℝ)*((d-2:ℕ):ℝ)*r
    ((d:ℝ)-J*((d-1:ℕ):ℝ)*r-x^2/(1-x))*P ≤ S := by
  intro x
  let z : ℝ := (1-x)^((d:ℝ)⁻¹)
  have hm : 0 < ((d-2:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  have hp : 0 < x := by unfold x; positivity
  have h1 : 0 < 1-x := sub_pos.mpr hx
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hz : 0 ≤ z := Real.rpow_nonneg h1.le _
  have hl : z < 1 := Real.rpow_lt_one h1.le (by linarith) (by positivity)
  have he : z^d = 1-x := Real.rpow_inv_natCast_pow h1.le (by omega)
  have low : (d:ℝ)*(1-x) ≤ ∑ i ∈ range d, z^i := by
    have e (i : ℕ) (hi : i ∈ range d) : 1-x ≤ z^i :=
      he.symm.le.trans (pow_le_pow_of_le_one hz hl.le (mem_range.mp hi).le)
    simpa only [sum_const,card_range,nsmul_eq_mul] using sum_le_sum e
  have lim : (d:ℝ)*(1-z) ≤ x/(1-x) := by
    apply (le_div_iff₀ h1).mpr
    rw [mul_right_comm]
    refine (mul_le_mul_of_nonneg_right low (sub_nonneg.mpr hl.le)).trans ?_
    linarith only [geom_sum_mul z d,he]
  have t : (J:ℝ)*((d-1:ℕ):ℝ)*r = J*r+x := by
    rw [show d-1=d-2+1 by omega,Nat.cast_add,Nat.cast_one]
    dsimp [x]
    ring
  have iden : x/(1-x) = x + x^2/(1-x) := by field_simp; ring
  apply le_trans _ (joint_scale hd hj hr hR hx h)
  apply mul_le_mul_of_nonneg_right _ hP
  change (d:ℝ)-J*((d-1:ℕ):ℝ)*r-x^2/(1-x) ≤ d*z-J*r
  linarith only [t,lim,iden]

theorem four_scale {P R S r : ℝ} (hP : 0 ≤ P) (hr : 0 < r) (hr' : r ≤ 2)
    (hR : R = P*r^3)
    (h : ∀ z : ℝ, 0 ≤ z → z < 1 → 4*z*P ≤ S + z^4/(1-z^2)^2*R) :
    (4-3*r)*P ≤ S := by
  let z := 1-r/2
  have hz : 0 ≤ z := by unfold z; linarith
  have hl : z < 1 := by unfold z; linarith
  have he : z^2*r ≤ 1-z^2 := by
    have a : 1-z^2 = r*(1+z)/2 := by unfold z; ring
    rw [a]
    nlinarith [mul_le_mul_of_nonneg_right (show z^2 ≤ (1+z)/2 by nlinarith) hr.le]
  have cost : z^4/(1-z^2)^2*R ≤ r*P := by
    have hp : 0 < 1-z^2 := by nlinarith
    rw [hR,div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    calc
      _ = r*P*(z^2*r)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he _) (by positivity)
  have hh := h z hz hl
  unfold z at cost hh
  linarith only [cost,hh]

end FourierEndpoint.WireNetwork
