import WireTailCentral

namespace FourierEndpoint.WireNetwork.PartialMatch

variable {a k n t : ℕ}

theorem tail_polynomial (start : 24 ≤ t) : (3*((160:ℝ)*t+1))^3 < 4^t := by
  induction t, start using Nat.le_induction with
  | base => norm_num
  | succ t ht ih =>
    have ht' : (24:ℝ) ≤ t := by exact_mod_cast ht
    have step : 3*(160*((t:ℝ)+1)+1) ≤ (3/2)*(3*(160*t+1)) := by linarith
    rw [Nat.cast_succ,pow_succ (4:ℝ)]
    apply (pow_le_pow_left₀ (by positivity) step 3).trans_lt
    rw [mul_pow]
    exact (mul_lt_mul_of_pos_left ih (by norm_num : 0 < ((3:ℝ)/2)^3)).trans_le
      (by nlinarith [show 0 < (4:ℝ)^t by positivity])

theorem tail_center (start : 24 ≤ t) (eq : a = 160*t) :
    (3*((a:ℝ)+1))^3 * (((1+1/6)^a / ((1:ℝ)/6)^(24*t))^2) <
      ((2:ℝ)^a)^(Real.sqrt 5-1) := by
  have growth := tail_polynomial start
  subst a
  rw [Nat.cast_mul,Nat.cast_ofNat]
  apply (mul_lt_mul_of_pos_right growth (by positivity :
    0 < (((1+1/6)^(160*t) / ((1:ℝ)/6)^(24*t))^2))).trans_le
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
  have fixed : ((4:ℝ)*(((1+1/6)^160 / ((1:ℝ)/6)^24)^2))^2 ≤ 2^395 := by
    rw [show (395:ℕ) = 200+195 by decide,pow_add]
    norm_num
  calc
    _ = (((4:ℝ)*(((1+1/6)^160 / ((1:ℝ)/6)^24)^2))^2)^t := by
      rw [pow_mul (1+1/6:ℝ) 160 t,pow_mul ((1:ℝ)/6) 24 t,← div_pow,
        ← pow_mul, mul_comm t 2, pow_mul,← mul_pow,← pow_mul, mul_comm t 2,pow_mul]
    _ ≤ ((2:ℝ)^395)^t := pow_le_pow_left₀ (by positivity) fixed _
    _ = (2:ℝ)^((395:ℝ)*t) := by rw [← pow_mul,← Real.rpow_natCast]; push_cast; rfl
    _ ≤ _ := by
      rw [← Real.rpow_natCast (2:ℝ) (160*t),← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
        ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have low : (143:ℝ)/64 ≤ Real.sqrt 5 := by
        exact (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right low (Nat.cast_nonneg t)]

theorem tail_exterior (eq : a = 160*t) (space : 99*t ≤ n-k) :
    (2:ℝ)^a + (3+3/2)^a / (3^(n-k)*((3:ℝ)/2)^(52*t)) ≤ 2*2^a := by
  rw [two_mul]
  apply add_le_add_right
  rw [div_le_iff₀ (by positivity),eq]
  have fixed : ((3:ℝ)+3/2)^160 ≤ 2^160 * (3^99*((3:ℝ)/2)^52) := by norm_num
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) space)
      (by positivity)) (by positivity))
  simpa only [mul_pow,pow_mul] using pow_le_pow_left₀ (by positivity) fixed t

end FourierEndpoint.WireNetwork.PartialMatch
