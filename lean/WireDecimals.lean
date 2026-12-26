import WireExponential
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace FourierEndpoint.WireNetwork.Rounding

private theorem binary_window {x l u : ℝ} {p q a b : ℕ}
    (hl : l ≤ x) (hu : x ≤ u) (h0 : 0 ≤ l)
    (hp : (p:ℝ) ≤ 10^10 * (0.6931471803*l))
    (hq : 10^10 * (0.6931471808*u) ≤ (q:ℝ))
    (small : q*10^14 ≤ scale)
    (low : a*scale ≤ 10^11*iterateLower 44 (scale+p*10^14))
    (high : 10^11*scale ≤ b*iterateLower 44 (scale-q*10^14)) :
    (a:ℝ) ≤ 10^11 * 2^x ∧ 10^11 * 2^x ≤ (b:ℝ) := by
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
  have lower : (p:ℝ) ≤ 10^10 * (Real.log 2*x) :=
    hp.trans (mul_le_mul_of_nonneg_left (mul_le_mul Real.log_two_gt_d9.le hl h0
      (Real.log_pos (by norm_num)).le) (by norm_num))
  have upper : 10^10 * (Real.log 2*x) ≤ (q:ℝ) :=
    (mul_le_mul_of_nonneg_left (mul_le_mul Real.log_two_lt_d9.le hu (h0.trans hl)
      (by norm_num)) (by norm_num)).trans hq
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using
    (exp_interval (den:=10^11) lower upper small low high)

private theorem gamma_bounds :
    0.1180339887 < (Real.sqrt 5 - 2)/2 ∧ (Real.sqrt 5 - 2)/2 < 0.1180339888 := by
  have low : 2.2360679774 < Real.sqrt 5 :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have high : Real.sqrt 5 < 2.2360679776 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  constructor <;> linarith

theorem exponent_decimals :
    0.081138 < (Real.sqrt 10 - 3)/2 ∧ (Real.sqrt 10 - 3)/2 < 0.081139 ∧
    0.118033 < (Real.sqrt 5 - 2)/2 ∧ (Real.sqrt 5 - 2)/2 < 0.118034 ∧
    0.014754 < (Real.sqrt 5 - 2)/16 ∧ (Real.sqrt 5 - 2)/16 < 0.014755 ∧
    1.207106 < (1 + Real.sqrt 2)/2 ∧ (1 + Real.sqrt 2)/2 < 1.207107 := by
  have low : 3.162276 < Real.sqrt 10 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have high : Real.sqrt 10 < 3.162278 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have low' : 1.414212 < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have high' : Real.sqrt 2 < 1.414214 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  obtain ⟨gl,gu⟩ := gamma_bounds
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem partial_decimals :
    let g := (Real.sqrt 5 - 2)/2
    0.093539 < g*Real.logb 2 3/2 ∧ g*Real.logb 2 3/2 < 0.093540 ∧
      0.188721 < 3/4*Real.logb 2 3 - 1 ∧ 3/4*Real.logb 2 3 - 1 < 0.188722 := by
  have lower : 1.58496249 < Real.logb 2 3 := by
    apply (Real.lt_logb_iff_rpow_lt (by norm_num : (1:ℝ) < 2) (by norm_num)).mpr
    have h := (binary_window (p:=10986122808) (q:=10986122817) (a:=299999997639)
      (b:=299999997910) (x:=1.58496249) le_rfl le_rfl (by norm_num) (by norm_num)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)).2
    norm_num at h
    linarith
  have upper : Real.logb 2 3 < 1.58496251 := by
    apply (Real.logb_lt_iff_lt_rpow (by norm_num : (1:ℝ) < 2) (by norm_num)).mpr
    have h := (binary_window (p:=10986122946) (q:=10986122955) (a:=300000001779)
      (b:=300000002050) (x:=1.58496251) le_rfl le_rfl (by norm_num) (by norm_num)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)).1
    norm_num at h
    linarith
  obtain ⟨gl,gu⟩ := gamma_bounds
  have lo := mul_lt_mul_of_pos_left lower ((by norm_num : (0:ℝ)<0.1180339887).trans gl)
  have hi := mul_lt_mul_of_pos_left upper ((by norm_num : (0:ℝ)<0.1180339887).trans gl)
  dsimp
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

private theorem pair_mono {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    a + a⁻¹ ≤ b + b⁻¹ := by
  have ap : 0 < a := by linarith
  have bp := ap.trans_le hab
  have ab : 1 ≤ a*b := one_le_mul_of_one_le_of_one_le ha (ha.trans hab)
  field_simp
  nlinarith only [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr ab)]

theorem support_decimal :
    let g := (Real.sqrt 5 - 2)/2
    let z := (2:ℝ)^(80*g/(99*2))
    1.0007880 < Real.logb 2 (z+z⁻¹) ∧ Real.logb 2 (z+z⁻¹) < 1.0007881 := by
  intro g z
  obtain ⟨gl,gu⟩ := gamma_bounds
  have zp : 0 < z := Real.rpow_pos_of_pos (by norm_num) _
  have zw : 1.03360897349 ≤ z ∧ z ≤ 1.03360897381 := by
    have h := binary_window (p:=330565358) (q:=330565361) (a:=103360897349)
      (b:=103360897381) (l:=0.0476905004) (u:=0.0476905006) (x:=80*g/(99*2))
      (by unfold g; linarith) (by unfold g; linarith) (by norm_num) (by norm_num)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    unfold z
    norm_num at h
    constructor <;> linarith
  constructor
  · apply (Real.lt_logb_iff_rpow_lt (by norm_num : (1:ℝ) < 2) (by positivity)).mpr
    refine lt_of_lt_of_le ?_ (pair_mono (by norm_num) zw.1)
    have h := (binary_window (p:=6936933802) (q:=6936933808) (a:=200109269766)
      (b:=200109269887) (x:=1.0007880) le_rfl le_rfl (by norm_num) (by norm_num)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)).2
    norm_num at h ⊢
    linarith
  · apply (Real.logb_lt_iff_lt_rpow (by norm_num : (1:ℝ) < 2) (by positivity)).mpr
    refine lt_of_le_of_lt (pair_mono (by linarith [zw.1]) zw.2) ?_
    have h := (binary_window (p:=6936934495) (q:=6936934501) (a:=200109283634)
      (b:=200109283755) (x:=1.0007881) le_rfl le_rfl (by norm_num) (by norm_num)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)).1
    norm_num at h ⊢
    linarith

end FourierEndpoint.WireNetwork.Rounding
