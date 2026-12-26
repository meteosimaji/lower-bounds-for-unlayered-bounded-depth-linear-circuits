import WireSupportPeak
import Mathlib.Data.Nat.Log

namespace FourierEndpoint.WireNetwork.SupportLift

noncomputable def ternaryWeight (l : ℕ) : ℝ :=
  (3:ℝ)^((Real.sqrt 5 - 2)/(4*l))

variable {l : ℕ}

theorem ternary_pos (l : ℕ) : 0 < ternaryWeight l := by
  unfold ternaryWeight
  positivity

theorem gamma_range : 0 < (Real.sqrt 5 - 2) / 2 ∧ (Real.sqrt 5 - 2) / 2 ≤ 1/8 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  constructor <;> nlinarith [Real.sqrt_nonneg 5]

theorem ternary_bounds (hl : 0 < l) :
    1 < ternaryWeight l ∧ ternaryWeight l ^ 2 ≤ 5/4 := by
  have hl' : 1 ≤ (l:ℝ) := by exact_mod_cast hl
  unfold ternaryWeight
  constructor
  · exact Real.one_lt_rpow (by norm_num) (div_pos (by linarith [gamma_range.1]) (by positivity))
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 8 ≠ 0)).mp
  apply le_trans _ (show (3:ℝ) ≤ (5/4:ℝ)^8 by norm_num)
  rw [← Real.rpow_mul_natCast (by norm_num), ← Real.rpow_mul_natCast (by norm_num)]
  conv_rhs => rw [← Real.rpow_one (3:ℝ)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith [gamma_range.2]

theorem ternary_power (hl : 0 < l) (a : ℕ) :
    ((ternaryWeight l ^ a) ^ 2)^l = ((3:ℝ)^a)^((Real.sqrt 5 - 2)/2) := by
  unfold ternaryWeight
  rw [← Real.rpow_mul_natCast (by norm_num), ← Real.rpow_mul_natCast (by norm_num),
    ← Real.rpow_mul_natCast (by norm_num), ← Real.rpow_natCast_mul (by norm_num)]
  congr 1
  push_cast
  field_simp
  ring

theorem mask_length (d : ℕ) :
    ∃ a : ℕ, a ≤ 2*d ∧ (2:ℝ)^a ≤ 3^d ∧ (3:ℝ)^d ≤ 2*2^a := by
  let a := Nat.log 2 (3^d)
  have h : 2^a ≤ (3:ℕ)^d := Nat.pow_log_le_self 2 (by positivity)
  have ht : 3^d ≤ (2:ℕ)^(2*d) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) d
  have hx : 3^d ≤ (2:ℕ)*2^a := by
    rw [mul_comm, ← pow_succ]
    exact (Nat.lt_pow_succ_log_self (by decide) _).le
  exact ⟨a,(Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (h.trans ht),
    by exact_mod_cast h,by exact_mod_cast hx⟩

theorem transfer_power {a d : ℕ} {w : ℝ} (hw : 0 ≤ w) (hl : 0 < l)
    (ha : (2:ℝ)^a ≤ 3^d) (hb : (3:ℝ)^d ≤ 2*2^a)
    (h : ((2:ℝ)^a)^((Real.sqrt 5 - 2)/2) ≤ 2 * Real.sqrt (1+2^a/3^d) * w^l) :
    (ternaryWeight l ^ d)^2 ≤ 4*w := by
  let v := (Real.sqrt 5 - 2)/2
  have h1 : (2:ℝ)^v ≤ Real.sqrt 2 := by
    rw [Real.sqrt_eq_rpow]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    unfold v
    linarith [gamma_range.2]
  have h2 : Real.sqrt (1+(2:ℝ)^a/3^d) ≤ Real.sqrt 2 := by
    apply Real.sqrt_le_sqrt
    linarith [div_le_one_of_le₀ ha (by positivity : 0 ≤ (3:ℝ)^d)]
  apply (pow_le_pow_iff_left₀ (sq_nonneg _) (by positivity) hl.ne').mp
  rw [ternary_power hl,mul_pow]
  calc
    _ ≤ (2*2^a:ℝ)^v := Real.rpow_le_rpow (by positivity) hb gamma_range.1.le
    _ = (2:ℝ)^v * ((2:ℝ)^a)^v := Real.mul_rpow (by norm_num) (by positivity)
    _ ≤ Real.sqrt 2 * (2 * Real.sqrt 2 * w^l) := by
      apply mul_le_mul h1 _ (by positivity) (by positivity)
      exact h.trans (by gcongr)
    _ = 4*w^l := by
      linear_combination 2*w^l * (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2))
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) hl.ne') (by positivity)

end FourierEndpoint.WireNetwork.SupportLift
