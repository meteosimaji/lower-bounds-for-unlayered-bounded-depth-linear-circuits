import WireCharacterTwo
import WireQuarterTotal
import WireTable

namespace FourierEndpoint.WireNetwork.Rounding

open Spectral PartialMatch

theorem fourier_two_example :
    ⌈2 * (65536:ℝ) ^ exponent 2 - 3/4*65536⌉₊ = 1254122 := by
  have h := (Nat.ceil_eq_iff (by decide : (1237738:ℕ) ≠ 0)).mp table_2.2.2.1
  apply (Nat.ceil_eq_iff (by decide)).mpr
  norm_num at *
  constructor <;> linarith

theorem quarter_decimal : 2.0002 < quarterWeight + quarterWeight⁻¹ := by
  have hw := quarter_bounds.1
  have hq : 0 < quarterWeight := by linarith
  have hb : 1.01425 ≤ quarterWeight := by
    apply (pow_le_pow_iff_left₀ (by norm_num) hq.le (by decide : 6 ≠ 0)).mp
    have hx : quarterWeight^6 = quarterFactor := by
      simpa [← pow_mul] using quarter_weight_pow 1
    rw [hx,quarterFactor, le_div_iff₀ (by norm_num)]
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 99 ≠ 0)).mp
    rw [← Real.rpow_mul_natCast (by norm_num)]
    refine le_trans (b := ((4096:ℝ)/27)^(70:ℕ)) (by norm_num) ?_
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
  apply lt_of_mul_lt_mul_right _ hq.le
  rw [add_mul,inv_mul_cancel₀ hq.ne']
  nlinarith only [sq_nonneg (quarterWeight-1.01425),hb]

end FourierEndpoint.WireNetwork.Rounding
