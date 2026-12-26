import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open Finset

namespace FourierEndpoint.WireNetwork.SupportLift

noncomputable def weight (l : ℕ) : ℝ :=
  (2:ℝ)^((Real.sqrt 5 - 2)/(4*l))

variable {l n i : ℕ} {x : ℝ}

theorem weight_pos (l : ℕ) : 0 < weight l := by
  unfold weight
  positivity

theorem weight_bounds (hl : 0 < l) :
    1 < weight l ∧ weight l ^ 2 ≤ 2 := by
  have hl' : 1 ≤ (l:ℝ) := by exact_mod_cast hl
  have hh := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have hs : 2 < Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5]
  unfold weight
  constructor
  · exact Real.one_lt_rpow (by norm_num) (div_pos (by linarith) (by positivity))
  rw [← Real.rpow_mul_natCast (by norm_num)]
  conv_rhs => rw [← Real.rpow_one (2:ℝ)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  nlinarith

theorem weight_power (hl : 0 < l) (a : ℕ) :
    ((weight l ^ a) ^ 2)^l = ((2:ℝ)^a)^((Real.sqrt 5 - 2)/2) := by
  unfold weight
  rw [← Real.rpow_mul_natCast (by norm_num),← Real.rpow_mul_natCast (by norm_num),
    ← Real.rpow_mul_natCast (by norm_num), ← Real.rpow_natCast_mul (by norm_num)]
  congr 1
  push_cast
  field_simp
  ring

noncomputable def term (x : ℝ) (n i : ℕ) : ℝ :=
  n.choose i * x^(n-i) * (x⁻¹)^i

theorem term_pos (hx : 0 < x) (hi : i ≤ n) : 0 < term x n i := by
  have hp := Nat.choose_pos hi
  unfold term
  positivity

theorem term_simple (hx : 0 < x) (hi : 2*i ≤ n) :
    term x n i = n.choose i * x^(n-2*i) := by
  rw [term,show n-i=n-2*i+i by omega,pow_add,inv_pow]
  field_simp

theorem term_next (hx : 0 < x) (hi : i < n) :
    ((i:ℝ)+1) * x^2 * term x n (i+1) = (n-i:ℕ) * term x n i := by
  have hc : (n.choose (i+1):ℝ) * (i+1:ℝ) = (n.choose i:ℝ) * (n-i:ℕ) := by
    exact_mod_cast Nat.choose_succ_right_eq n i
  unfold term
  rw [show x^(n-i)=x^(n-(i+1))*x by rw [← pow_succ]; congr 1; omega, pow_succ (x⁻¹)]
  calc
    _ = (n.choose (i+1):ℝ) * (i+1:ℝ) *
        (x^(n-(i+1)) * x * (x⁻¹)^i) := by field_simp
    _ = _ := by rw [hc]; ring

theorem binomial_sum (x : ℝ) (n : ℕ) :
    (x+x⁻¹)^n = ∑ i ∈ range (n+1), term x n i := by
  rw [add_comm,add_pow]
  exact sum_congr rfl fun i _ => by unfold term; ring

theorem peak_window (hx : 1 < x) (a j : ℕ)
    (hx' : (j:ℝ)*x^2 ≤ (↑(2*a:ℕ):ℝ) - j) :
    ∃ i, j ≤ i ∧ i ≤ a ∧
      (x+x⁻¹)^(2*a) ≤ ((2*a+1:ℕ):ℝ) * ((2*a).choose i * x^(2*a-2*i)) := by
  have hp := zero_lt_one.trans hx
  have hj : j ≤ 2*a := by
    have hn : 0 ≤ (j:ℝ)*x^2 := by positivity
    exact_mod_cast (show (j:ℝ) ≤ (↑(2*a:ℕ):ℝ) by linarith)
  let s := range (2*a+1)
  obtain ⟨i,hi,hm⟩ := exists_max_image s (term x (2*a))
    ⟨0,mem_range.mpr (by omega)⟩
  have hi' := mem_range.mp hi
  have lo : j ≤ i := by
    by_contra! he
    have hn := hm (i+1) (mem_range.mpr (by omega))
    have ht := term_next (n:=2*a) (i:=i) hp (by omega)
    have hb : ((i:ℝ)+1) * x^2 < (↑(2*a-i:ℕ):ℝ) := by
      have h0 : (i:ℝ)+1 ≤ j := by exact_mod_cast (show i+1 ≤ j by omega)
      have h1 : (↑(2*a:ℕ):ℝ) - j < (↑(2*a-i:ℕ):ℝ) := by
        rw [Nat.cast_sub (show i ≤ 2*a by omega)]
        exact sub_lt_sub_left (by exact_mod_cast he) _
      exact lt_of_le_of_lt ((mul_le_mul_of_nonneg_right h0 (sq_nonneg _)).trans hx') h1
    have hle := mul_le_mul_of_nonneg_left hn (show 0 ≤ ((i:ℝ)+1) * x^2 by positivity)
    rw [ht] at hle
    exact (mul_lt_mul_of_pos_right hb (term_pos hp (show i ≤ 2*a by omega))).not_ge hle
  have up : i ≤ a := by
    by_contra! he
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    have hn := hm j (mem_range.mpr (by omega))
    have ht := term_next (n:=2*a) (i:=j) hp (by omega)
    have hb : (↑(2*a-j:ℕ):ℝ) < ((j:ℝ)+1) * x^2 := by
      have h : (↑(2*a-j:ℕ):ℝ) < (j:ℝ)+1 := by exact_mod_cast (show 2*a-j < j+1 by omega)
      exact h.trans_le (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hx.le))
    have hle := mul_le_mul_of_nonneg_left hn (show 0 ≤ (↑(2*a-j:ℕ):ℝ) by positivity)
    rw [← ht] at hle
    exact (mul_lt_mul_of_pos_right hb (term_pos hp (show j+1 ≤ 2*a by omega))).not_ge hle
  refine ⟨i,lo,up,?_⟩
  rw [binomial_sum]
  have hs := sum_le_sum hm
  rw [sum_const,nsmul_eq_mul,show s.card=2*a+1 from card_range _,term_simple hp (by omega)] at hs
  exact hs

theorem peak_in_band (hx : 1 < x) (hx' : x^2 ≤ 2) (a : ℕ) :
    ∃ i, 2*a ≤ i ∧ i ≤ 3*a ∧
      (x+x⁻¹)^(6*a) ≤ ((6*a+1:ℕ):ℝ) * ((6*a).choose i * x^(6*a-2*i)) := by
  rw [show 6*a = 2*(3*a) by omega]
  apply peak_window hx
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hx' (by positivity : (0:ℝ) ≤ 2*a)]

end FourierEndpoint.WireNetwork.SupportLift
