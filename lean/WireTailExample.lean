import WireTailTilt
import WireTailValues

namespace FourierEndpoint.WireNetwork.PartialMatch.Envelope

open Real
open Rounding (exp_interval)

theorem tilt_two :
    1.0336785744 ≤ tilt 2 ∧ tilt 2 ≤ 1.0336785782 := by
  let x := log 2 * (slope (1/2) (1/2)/2)
  have he : tilt 2 = exp x := by
    unfold tilt x
    rw [Real.rpow_def_of_pos (by norm_num),slope_half]
    push_cast
    congr 1
    ring
  have lb := mul_lt_mul_of_pos_right half_interval.1 log_two
  have ub := mul_lt_mul_of_pos_right half_interval.2 log_two
  have h := exp_interval (p:=331238713) (q:=331238749) (x:=x)
    (l:=10336785744) (u:=10336785782) (den:=10^10)
    (by unfold x; push_cast; linarith only [lb,log_two_gt_d9])
    (by unfold x; push_cast; linarith only [ub,log_two_lt_d9])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [he]
  norm_num at h
  constructor <;> linarith

theorem support_interval :
    1.00079131 < logb 2 (tilt 2 + (tilt 2)⁻¹) ∧
    logb 2 (tilt 2 + (tilt 2)⁻¹) < 1.00079132 := by
  have mono {a b : ℝ} (ha : 1 ≤ a) (h : a ≤ b) : a+a⁻¹ ≤ b+b⁻¹ := by
    have ap : 0 < a := by linarith
    have bp := ap.trans_le h
    have ab : 1 ≤ a*b := one_le_mul_of_one_le_of_one_le ha (ha.trans h)
    field_simp
    nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr ab)]
  have l := log_interval (a:=808004451239693881) (b:=403780693125000000)
    (l:=6936956756) (u:=6936956757) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have u := log_interval (a:=51712285075739337881) (b:=25841964455000000000)
    (l:=6936956758) (u:=6936956759) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have tp := tilt_pos 2
  have lo := log_le_log (by positivity) (mono (by norm_num) tilt_two.1)
  have hi := log_le_log (by positivity) (mono (tilt_bounds (by decide : 0 < 2)).1.le tilt_two.2)
  norm_num at l u lo hi
  rw [logb,lt_div_iff₀ log_two,div_lt_iff₀ log_two]
  constructor
  · linarith only [lo,l.1,log_two_lt_d9]
  · linarith only [hi,u.2,log_two_gt_d9]

theorem improves {l : ℕ} (hl : 0 < l) :
    SupportLift.tailWeight l + (SupportLift.tailWeight l)⁻¹ < tilt l + (tilt l)⁻¹ := by
  have ht := SupportLift.tail_pos l
  have hz := tilt_pos l
  have h : SupportLift.tailWeight l < tilt l := by
    unfold SupportLift.tailWeight tilt
    apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
    have hp := cutoff_pos
    have hg := gamma_bounds.1
    rw [show (√5-2) = 2*γ by unfold γ;ring]
    field_simp
    linarith [cutoff_interval.2]
  have h1 : 1 < SupportLift.tailWeight l * tilt l :=
    one_lt_mul_of_lt_of_le (SupportLift.tail_bounds hl).1 (tilt_bounds hl).1.le
  have h2 := mul_pos (sub_pos.mpr h) (sub_pos.mpr h1)
  field_simp
  linarith

end FourierEndpoint.WireNetwork.PartialMatch.Envelope
