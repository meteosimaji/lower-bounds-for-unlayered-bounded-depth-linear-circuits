import WireTailEntropy
import WireExponential

namespace FourierEndpoint.WireNetwork.PartialMatch.Envelope

open Real
open Rounding (iterateLower scale exp_interval)

theorem log_interval {a b l u : ℕ} (ha : 0 < a) (hb : 0 < b)
    (order : l ≤ u) (small : u*10^14 ≤ scale)
    (lo : b*scale ≤ a*iterateLower 44 (scale-l*10^14))
    (hi : a*scale ≤ b*iterateLower 44 (scale+u*10^14))
    (top : b*scale ≤ 2*a*iterateLower 44 (scale-u*10^14)) :
    (l:ℝ)/10^10 ≤ log ((a:ℝ)/b) ∧ log ((a:ℝ)/b) ≤ (u:ℝ)/10^10 := by
  have leq (k : ℕ) : (k:ℝ) = 10^10*((k:ℝ)/10^10) := by ring
  have h1 := exp_interval (leq l).le (leq l).ge
    ((Nat.mul_le_mul_right _ order).trans small)
    (by simp : 0*scale ≤ b*iterateLower 44 (scale+l*10^14)) lo
  have h2 := exp_interval (leq u).le (leq u).ge small hi top
  rw [le_log_iff_exp_le (by positivity),log_le_iff_le_exp (by positivity),
    le_div_iff₀ (by positivity),div_le_iff₀ (by positivity),mul_comm _ (b:ℝ),mul_comm _ (b:ℝ)]
  exact ⟨h1.2,h2.1⟩

theorem gamma_interval : 0.1180339887 < γ ∧ γ < 0.1180339888 := by
  have low : 2.2360679774 < √5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have high : √5 < 2.2360679776 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  unfold γ
  constructor <;> linarith

theorem log3_interval : 1.0986122885 ≤ log 3 ∧ log 3 ≤ 1.0986122889 := by
  have h := log_interval (a:=3) (b:=1) (l:=10986122886) (u:=10986122887)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  norm_num at h
  constructor <;> linarith

theorem root_lower_entropy :
    4283885149/10^10 ≤ binEntropy 0.153298651 ∧ binEntropy 0.153298651 ≤ 4283885151/10^10 := by
  have h1 := log_interval (a:=1000000000) (b:=153298651) (l:=18753672928) (u:=18753672929)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  have h2 := log_interval (a:=1000000000) (b:=846701349) (l:=1664072450) (u:=1664072451)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  norm_num [binEntropy] at h1 h2 ⊢
  constructor <;> linarith

theorem root_upper_entropy :
    4283885183/10^10 ≤ binEntropy 0.153298653 ∧ binEntropy 0.153298653 ≤ 4283885185/10^10 := by
  have h1 := log_interval (a:=1000000000) (b:=153298653) (l:=18753672798) (u:=18753672799)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  have h2 := log_interval (a:=1000000000) (b:=846701347) (l:=1664072474) (u:=1664072475)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  norm_num [binEntropy] at h1 h2 ⊢
  constructor <;> linarith

theorem mix_lower_entropy :
    6317803050/10^10 ≤ binEntropy 0.3266493255 ∧ binEntropy 0.3266493255 ≤ 6317803052/10^10 := by
  have h1 := log_interval (a:=2000000000) (b:=653298651) (l:=11188680825) (u:=11188680826)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  have h2 := log_interval (a:=2000000000) (b:=1346701349) (l:=3954890233) (u:=3954890234)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  norm_num [binEntropy] at h1 h2 ⊢
  constructor <;> linarith

theorem mix_upper_entropy :
    6317803058/10^10 ≤ binEntropy 0.3266493265 ∧ binEntropy 0.3266493265 ≤ 6317803060/10^10 := by
  have h1 := log_interval (a:=2000000000) (b:=653298653) (l:=11188680795) (u:=11188680796)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  have h2 := log_interval (a:=2000000000) (b:=1346701347) (l:=3954890248) (u:=3954890249)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  norm_num [binEntropy] at h1 h2 ⊢
  constructor <;> linarith


theorem root_interval : 0.153298651 < root ∧ root < 0.153298653 := by
  have r : root ∈ Set.Icc 0 2⁻¹ := Set.Ioo_subset_Icc_self unique_root.exists.choose_spec.1
  have lo := mul_lt_mul_of_pos_right gamma_interval.1 log_two
  have hi := mul_lt_mul_of_pos_right gamma_interval.2 log_two
  constructor
  · by_contra! h
    have le := binEntropy_strictMonoOn.monotoneOn r
      (by norm_num [Set.mem_Icc] : (0.153298651:ℝ) ∈ Set.Icc 0 2⁻¹) h
    linarith only [le,root_entropy,root_lower_entropy.2,lo,log_two_gt_d9]
  · by_contra! h
    have le := binEntropy_strictMonoOn.monotoneOn
      (by norm_num [Set.mem_Icc] : (0.153298653:ℝ) ∈ Set.Icc 0 2⁻¹) r h
    linarith only [le,root_entropy,root_upper_entropy.1,hi,log_two_lt_d9]

theorem cutoff_interval : 0.61749213 < cutoff ∧ cutoff < 0.61749214 := by
  have lo : 0.3266493255 < mix := by unfold mix; linarith [root_interval.1]
  have hi : mix < 0.3266493265 := by unfold mix; linarith [root_interval.2]
  have m : mix ∈ Set.Icc 0 2⁻¹ := by
    rw [Set.mem_Icc]
    constructor <;> linarith
  constructor
  · apply lt_of_mul_lt_mul_right _ log_three.le
    have le := binEntropy_strictMonoOn
      (by norm_num [Set.mem_Icc] : (0.3266493255:ℝ) ∈ Set.Icc 0 2⁻¹) m lo
    linarith only [le,cutoff_eq,mix_lower_entropy.1,log_two_lt_d9,
      mul_lt_mul_of_pos_right hi log_three,log3_interval.1]
  · apply lt_of_mul_lt_mul_right _ log_three.le
    have le := binEntropy_strictMonoOn m
      (by norm_num [Set.mem_Icc] : (0.3266493265:ℝ) ∈ Set.Icc 0 2⁻¹) hi
    linarith only [le,cutoff_eq,mix_upper_entropy.2,log_two_gt_d9,
      mul_lt_mul_of_pos_right lo log_three,log3_interval.2]

theorem slope_half : slope (1/2) (1/2) = γ / (2*cutoff) := by
  rw [slope,min_eq_right ((div_le_iff₀ cutoff_pos).mpr (by linarith [cutoff_bounds.1]))]
  ring

theorem half_interval :
    0.09557529 < slope (1/2) (1/2) ∧ slope (1/2) (1/2) < 0.09557530 := by
  have hp : 0 < 2*cutoff := by linarith [cutoff_pos]
  rw [slope_half,lt_div_iff₀ hp,div_lt_iff₀ hp]
  constructor <;> linarith [gamma_interval.1,gamma_interval.2,cutoff_interval.1,cutoff_interval.2]

theorem slope_peak (x : ℝ) :
    slope x (1-x) ≤ 2*γ/(1+2*cutoff) ∧
      (slope x (1-x) = 2*γ/(1+2*cutoff) ↔ x = 1/(1+2*cutoff)) := by
  have hp : 0 < 1+2*cutoff := by linarith [cutoff_pos]
  have gl := gamma_bounds.1
  have h0 : 2*γ/(1+2*cutoff) = γ * (2/(1+2*cutoff)) := by ring
  have hx : x = 1/(1+2*cutoff) ↔ x*(1+2*cutoff) = 1 := eq_div_iff hp.ne'
  rw [h0,slope,mul_le_mul_iff_right₀ gl,mul_right_inj' gl.ne',hx]
  rcases le_total (2*x) ((1-x)/cutoff) with l|r
  · rw [min_eq_left l,le_div_iff₀ hp,eq_div_iff hp.ne']
    have u := (le_div_iff₀ cutoff_pos).mp l
    constructor
    · linarith
    · constructor <;> intro h <;> linarith
  · rw [min_eq_right r,div_le_div_iff₀ cutoff_pos hp,div_eq_div_iff cutoff_pos.ne' hp.ne']
    have u := (div_le_iff₀ cutoff_pos).mp r
    constructor
    · linarith
    · constructor <;> intro h <;> linarith

theorem peak_interval : 0.4474304 < 1/(1+2*cutoff) ∧ 1/(1+2*cutoff) < 0.4474305 ∧
    0.10562399 < 2*γ/(1+2*cutoff) ∧ 2*γ/(1+2*cutoff) < 0.10562401 := by
  have hp : 0 < 1+2*cutoff := by linarith [cutoff_pos]
  simp only [lt_div_iff₀ hp,div_lt_iff₀ hp]
  refine ⟨?_,?_,?_,?_⟩ <;> linarith [gamma_interval.1,gamma_interval.2,
    cutoff_interval.1,cutoff_interval.2]

end FourierEndpoint.WireNetwork.PartialMatch.Envelope
