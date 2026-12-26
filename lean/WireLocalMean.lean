import WireLocalOrbit

open Finset

namespace FourierEndpoint.WireNetwork.LocalBlock

private theorem cubic_support {c b x t : ℝ} (hc : 0 < c) (hb : 0 ≤ b)
    (hx : 0 < x) (ht : 0 ≤ t) (h : c ≤ b * (t/2)^2) :
    3*x*c ≤ t*c + x^3*b := by
  rcases le_total t (3*x) with hle | hge
  · have h₁ := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hle)
    have h₂ := mul_nonneg (mul_nonneg (sq_nonneg (x-t/2)) (show 0 ≤ x+t by positivity)) hb
    linarith
  · exact (mul_le_mul_of_nonneg_right hge hc.le).trans (le_add_of_nonneg_right (by positivity))

theorem averaged_cube {G Y : Type} [Fintype G] [Nonempty G] [Fintype Y] {c x y : ℝ}
    (hc : 0 < c) (T : G → ℝ) (B : G → Y → ℝ)
    (ht : ∀ g, 0 ≤ T g) (hb : ∀ g j, 0 ≤ B g j)
    (hx : ∑ g, T g = Fintype.card G * x) (hy : ∀ j, ∑ g, B g j = Fintype.card G * y)
    (h : ∀ g k, c ≤ (∑ j, B g j * B k j) * ((T g + T k)/2)^2) :
    c ≤ Fintype.card Y * y^2 * x^2 := by
  have hp : (0:ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have tx : 0 < x := by
    have hpos : 0 < ∑ g, T g := by
      refine sum_pos (fun g _ => ?_) univ_nonempty
      apply (ht g).lt_of_ne
      intro he
      have zero := h g g
      simp only [← he,add_zero,zero_div,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] at zero
      exact hc.not_ge zero
    rw [hx] at hpos
    exact pos_of_mul_pos_right hpos hp.le
  have pt (g k : G) : 3*x*c ≤ (T g + T k)*c + x^3*(∑ j, B g j * B k j) :=
    cubic_support hc (sum_nonneg fun j _ => mul_nonneg (hb g j) (hb k j))
      tx (add_nonneg (ht g) (ht k)) (h g k)
  have eq (g : G) : ∑ k, ∑ j, B g j * B k j = ∑ j, B g j * (Fintype.card G*y) := by
    rw [sum_comm]
    simp only [← mul_sum,hy]
  have eq' : ∑ g, ∑ k, ∑ j, B g j * B k j =
      Fintype.card Y * ((Fintype.card G:ℝ)*y)^2 := by
    simp_rw [eq]
    rw [sum_comm]
    simp only [← sum_mul,hy,sum_const,card_univ,nsmul_eq_mul,pow_two]
    ring
  have all := sum_le_sum (s:=univ) (fun g _ =>
    sum_le_sum (s:=univ) (fun k _ => pt g k))
  simp only [sum_add_distrib, ← sum_mul, ← mul_sum, sum_const, card_univ, nsmul_eq_mul,
    hx, eq'] at all
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (Fintype.card G:ℝ)^2*x)
  linarith

end FourierEndpoint.WireNetwork.LocalBlock
