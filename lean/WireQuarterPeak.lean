import WireSupportPeak
import Mathlib.Tactic.LinearCombination

open Finset

namespace FourierEndpoint.WireNetwork.PartialMatch

private def mass (n i : ℕ) : ℝ := n.choose i * (3:ℝ)^(n-i)

private theorem mass_pos {n i : ℕ} (hi : i ≤ n) : 0 < mass n i := by
  have h := Nat.choose_pos hi
  unfold mass
  positivity

private theorem mass_step {n i : ℕ} (hi : i < n) :
    ((i:ℝ)+1) * 3 * mass n (i+1) = (↑(n-i:ℕ):ℝ) * mass n i := by
  have hc : (n.choose (i+1):ℝ) * (i+1:ℝ) = (n.choose i:ℝ) * (n-i:ℕ) := by
    exact_mod_cast Nat.choose_succ_right_eq n i
  unfold mass
  rw [show (3:ℝ)^(n-i) = 3^(n-(i+1))*3 by rw [← pow_succ]; congr 1;omega]
  linear_combination 3 * (3:ℝ)^(n-(i+1)) * hc

private theorem mass_peak (t : ℕ) :
    (4:ℝ)^(4*t) ≤ (↑(4*t+1:ℕ):ℝ) * mass (4*t) t := by
  let S := range (4*t+1)
  obtain ⟨i,hi,hm⟩ := exists_max_image S (mass (4*t)) ⟨0,mem_range.mpr (by omega)⟩
  have hi' := mem_range.mp hi
  have eq : i = t := by
    rcases lt_trichotomy i t with lt | eq | gt
    · have b : ((i:ℝ)+1)*3 < (↑(4*t-i:ℕ):ℝ) := by
        exact_mod_cast (show (i+1)*3 < 4*t-i by omega)
      have h := mul_le_mul_of_nonneg_left (hm (i+1) (mem_range.mpr (by omega)))
        (show 0 ≤ ((i:ℝ)+1)*3 by positivity)
      rw [mass_step (by omega)] at h
      exact False.elim ((mul_lt_mul_of_pos_right b (mass_pos (by omega))).not_ge h)
    · exact eq
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    have b : (↑(4*t-j:ℕ):ℝ) < ((j:ℝ)+1)*3 := by
      exact_mod_cast (show 4*t-j < (j+1)*3 by omega)
    have h := mul_le_mul_of_nonneg_left (hm j (mem_range.mpr (by omega)))
      (show 0 ≤ (↑(4*t-j:ℕ):ℝ) by positivity)
    rw [← mass_step (by omega)] at h
    exact False.elim ((mul_lt_mul_of_pos_right b (mass_pos (by omega))).not_ge h)
  subst i
  have h := sum_le_sum hm
  rw [sum_const,nsmul_eq_mul,show S.card=4*t+1 from card_range _] at h
  refine le_trans (le_of_eq ?_) h
  rw [show (4:ℝ) = 1 + 3 by norm_num,add_pow]
  exact sum_congr rfl fun i _ => by simp [mass,mul_comm]

theorem quarter_choose (t : ℕ) :
    ((4096:ℝ)/27)^t ≤ (↑(4*t+1:ℕ):ℝ) * ((↑((4*t).choose t):ℝ) * 2^(4*t)) := by
  have h := mass_peak t
  rw [mass,show 4*t-t=3*t by omega] at h
  rw [show (4096:ℝ)/27 = (4^4 * 2^4) / 3^3 by norm_num,div_pow,mul_pow,
      ← pow_mul,← pow_mul,← pow_mul,div_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_right h (show 0 ≤ (2:ℝ)^(4*t) by positivity)).trans_eq (by ring)

noncomputable def quarterFactor : ℝ :=
  ((4096:ℝ)/27)^(Real.sqrt 2/2) / 32

noncomputable def quarterWeight : ℝ :=
  quarterFactor ^ ((1:ℝ)/6)

theorem quarter_bounds : 1 < quarterWeight ∧ quarterWeight ^ 2 ≤ 5/4 := by
  have h2 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hp := Real.sqrt_nonneg 2
  have hl : (32:ℝ) < ((4096:ℝ)/27)^(Real.sqrt 2/2) := by
    apply (pow_lt_pow_iff_left₀ (by norm_num) (by positivity) (by decide : 10 ≠ 0)).mp
    rw [← Real.rpow_mul_natCast (by norm_num)]
    refine lt_of_lt_of_le (b := ((4096:ℝ)/27)^(7:ℕ)) (by norm_num) ?_
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; nlinarith)
  have hu : ((4096:ℝ)/27)^(Real.sqrt 2/2) ≤ (5/4)^3 * 32 := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 4 ≠ 0)).mp
    rw [← Real.rpow_mul_natCast (by norm_num)]
    refine le_trans ?_ (show ((4096:ℝ)/27)^(3:ℕ) ≤ ((5/4)^3 * 32)^4 by norm_num)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; nlinarith)
  have ha : 1 < quarterFactor := by rw [quarterFactor,lt_div_iff₀ (by norm_num),one_mul]; exact hl
  have hb : 0 < quarterFactor := zero_lt_one.trans ha
  unfold quarterWeight
  refine ⟨Real.one_lt_rpow ha (by norm_num),?_⟩
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp
  rw [← pow_mul,← Real.rpow_mul_natCast hb.le]
  rw [show (1:ℝ)/6 * ↑((2:ℕ)*3) = 1 by norm_num, Real.rpow_one, quarterFactor]
  exact (div_le_iff₀ (by norm_num : (0:ℝ)<32)).mpr hu

theorem quarter_weight_pow (t : ℕ) : (quarterWeight ^ (3*t))^2 = quarterFactor^t := by
  have hp : 0 < quarterFactor := by unfold quarterFactor; positivity
  rw [← pow_mul,show 3*t*2=6*t by ring,pow_mul,quarterWeight,← Real.rpow_mul_natCast hp.le]
  norm_num

end FourierEndpoint.WireNetwork.PartialMatch
