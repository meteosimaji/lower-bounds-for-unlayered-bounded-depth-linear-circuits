import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace FourierEndpoint.WireNetwork.PartialMatch.Envelope

open Real
noncomputable section

theorem log_two : 0 < log 2 := log_pos (by norm_num)

theorem log_three : 0 < log 3 := log_pos (by norm_num)

theorem log_two_lt : log 2 < log 3 := log_lt_log (by norm_num) (by norm_num)

def γ : ℝ := (√5 - 2) / 2

theorem gamma_bounds : 0 < γ ∧ γ < 1/8 := by
  have lo : (2:ℝ) < √5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hi : √5 < (9:ℝ)/4 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  unfold γ
  constructor <;> linarith

theorem unique_root : ∃! p : ℝ, p ∈ Set.Ioo 0 2⁻¹ ∧
    binEntropy p = (γ + 1/2)*log 2 := by
  have h : (γ + 1/2)*log 2 ∈ Set.Ioo (binEntropy 0) (binEntropy 2⁻¹) := by
    rw [binEntropy_zero,binEntropy_two_inv]
    exact ⟨mul_pos (by linarith [gamma_bounds.1]) log_two,
      (mul_lt_of_lt_one_left log_two (by linarith [gamma_bounds.2]))⟩
  obtain ⟨p,hp,he⟩ := intermediate_value_Ioo (by norm_num : (0:ℝ) ≤ 2⁻¹)
    binEntropy_continuous.continuousOn h
  exact ⟨p,⟨hp,he⟩,fun r hr =>
    binEntropy_strictMonoOn.injOn (Set.Ioo_subset_Icc_self hr.1) (Set.Ioo_subset_Icc_self hp)
      (hr.2.trans he.symm)⟩

def root : ℝ := unique_root.exists.choose

theorem root_bounds : 0 < root ∧ root < 1/2 := by
  simpa only [one_div,root,Set.mem_Ioo] using unique_root.exists.choose_spec.1

theorem root_entropy : binEntropy root = (γ + 1/2)*log 2 :=
  unique_root.exists.choose_spec.2

theorem entropy_bound {p b x : ℝ} (hp : 0 < p) (hp' : p < 1) (hb : 0 < b)
    (hx : 0 < x) :
    binEntropy p + (1-p)*log b ≤ log (b+x) - p * log x := by
  have hc : 0 < 1-p := sub_pos.mpr hp'
  have hs : 0 < b+x := by positivity
  have hlog {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
      v * (log u - (log v + log (b+x))) ≤ u/(b+x) - v := by
    rw [← log_mul hv.ne' hs.ne', ← log_div hu.ne' (by positivity)]
    refine (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by positivity)) hv.le).trans_eq ?_
    field_simp
  have su : x/(b+x) + b/(b+x) = 1 := by rw [← add_div,add_comm x b,div_self hs.ne']
  rw [binEntropy, log_inv, log_inv]
  linarith only [hlog hx hp,hlog hb hc,su]

theorem entropy_tilt {p b : ℝ} (hp : 0 < p) (hp' : p < 1) (hb : 0 < b) :
    log (b+b*p/(1-p)) - p * log (b*p/(1-p)) = binEntropy p + (1-p)*log b := by
  have hc : 0 < 1-p := sub_pos.mpr hp'
  have he : b+b*p/(1-p) = b/(1-p) := by field_simp; ring
  rw [he,log_div hb.ne' hc.ne',log_div (by positivity) hc.ne',log_mul hb.ne' hp.ne',
    binEntropy,log_inv,log_inv]
  ring

def mix : ℝ := 1/4 + root/2

def smallTilt : ℝ := root/(1-root)

def largeTilt : ℝ := 3*mix/(1-mix)

def cutoff : ℝ := (binEntropy mix + (1-mix)*log 3 - log 2)/log 3

theorem mix_bounds : 1/4 < mix ∧ mix < 1/2 := by
  unfold mix
  constructor <;> linarith [root_bounds.1,root_bounds.2]

theorem small_bounds : 0 < smallTilt ∧ smallTilt < 1 := by
  have hb := root_bounds
  have hc : 0 < 1-root := by linarith
  exact ⟨div_pos hb.1 hc, (div_lt_iff₀ hc).mpr (by linarith)⟩

theorem large_bounds : 1 < largeTilt ∧ largeTilt < 3 := by
  have hb := mix_bounds
  have hc : 0 < 1-mix := by linarith
  exact ⟨(lt_div_iff₀ hc).mpr (by linarith),(div_lt_iff₀ hc).mpr (by linarith)⟩

theorem small_eq :
    log (1+smallTilt) - root * log smallTilt = (γ+1/2)*log 2 := by
  have h := entropy_tilt root_bounds.1 (by linarith [root_bounds.2]) (by norm_num : (0:ℝ) < 1)
  simpa only [one_mul,log_one,mul_zero,add_zero,root_entropy,smallTilt] using h

theorem cutoff_eq :
    binEntropy mix + (1-mix)*log 3 = log 2 + cutoff * log 3 := by
  unfold cutoff
  rw [div_mul_cancel₀ _ log_three.ne']
  ring

theorem large_eq :
    log (3+largeTilt) - mix * log largeTilt = log 2 + cutoff * log 3 :=
  (entropy_tilt (by linarith [mix_bounds.1] : 0 < mix) (by linarith [mix_bounds.2])
    (by norm_num : (0:ℝ) < 3)).trans cutoff_eq

theorem cutoff_bounds : 1/2 < cutoff ∧ cutoff < 1 := by
  have u := entropy_bound (by linarith [mix_bounds.1] : 0 < mix) (by linarith [mix_bounds.2])
    (by norm_num : (0:ℝ) < 3) (by norm_num : (0:ℝ) < 1)
  rw [cutoff_eq,log_one,show (3:ℝ)+1 = 2^2 by norm_num,log_pow] at u
  push_cast at u
  have hl := entropy_bound (by norm_num : (0:ℝ) < 2⁻¹) (by norm_num)
    (by norm_num : (0:ℝ) < 3) (by linarith [large_bounds.1] : 0 < largeTilt)
  rw [binEntropy_two_inv] at hl
  have hb := mul_lt_mul_of_pos_right mix_bounds.2 (log_pos large_bounds.1)
  constructor
  · apply lt_of_mul_lt_mul_right _ log_three.le
    linarith only [hl,hb,large_eq]
  · apply lt_of_mul_lt_mul_right _ log_three.le
    linarith only [u,log_two_lt]

def slope (x y : ℝ) : ℝ := γ * min (2*x) (y/cutoff)

theorem cutoff_pos : 0 < cutoff := by linarith [cutoff_bounds.1]

end
end FourierEndpoint.WireNetwork.PartialMatch.Envelope
