import WireTailRate
import WireTernaryTotal
import Mathlib.Data.Nat.Choose.Vandermonde

open Finset

namespace FourierEndpoint.WireNetwork.SupportLift

open PartialMatch LocalBlock Marked

noncomputable def tailWeight (l : ℕ) : ℝ :=
  (2:ℝ)^((160/99) * (Real.sqrt 5 - 2) / (4*l))

variable {l n i t : ℕ}

theorem tail_pos (l : ℕ) : 0 < tailWeight l := by
  unfold tailWeight
  positivity

theorem tail_bounds (hl : 0 < l) :
    1 < tailWeight l ∧ tailWeight l ^ 2 ≤ 5/4 := by
  have hl' : 1 ≤ (l:ℝ) := by exact_mod_cast hl
  unfold tailWeight
  constructor
  · exact Real.one_lt_rpow (by norm_num) (div_pos (by linarith [gamma_range.1]) (by positivity))
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 4 ≠ 0)).mp
  apply le_trans _ (show (2:ℝ) ≤ (5/4:ℝ)^4 by norm_num)
  rw [← Real.rpow_mul_natCast (by norm_num), ← Real.rpow_mul_natCast (by norm_num)]
  conv_rhs => rw [← Real.rpow_one (2:ℝ)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith [gamma_range.2]

theorem tail_power (hl : 0 < l) (t : ℕ) :
    ((tailWeight l ^ (99*t)) ^ 2)^l = ((2:ℝ)^(160*t))^((Real.sqrt 5 - 2)/2) := by
  unfold tailWeight
  rw [← Real.rpow_mul_natCast (by norm_num), ← Real.rpow_mul_natCast (by norm_num),
    ← Real.rpow_mul_natCast (by norm_num), ← Real.rpow_natCast_mul (by norm_num)]
  congr 1
  push_cast
  field_simp
  ring

theorem tail_overhead {a : ℕ} (ha : a ≤ n) :
    Real.sqrt (2*(3*((a:ℝ)+1))^3) ≤ (2*((n:ℝ)+1))^3 := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  apply le_trans (b:=(2*(3*((n:ℝ)+1))^3)) (by gcongr)
  have hv : 1 ≤ (n:ℝ)+1 := by simp
  calc
    _ ≤ 2*(3:ℝ)^3 * (((n:ℝ)+1)^3)^2 := by
      rw [mul_pow,← mul_assoc]
      exact mul_le_mul_of_nonneg_left (le_self_pow₀ (one_le_pow₀ hv) two_ne_zero) (by positivity)
    _ ≤ (2^3:ℝ)^2 * (((n:ℝ)+1)^3)^2 := by gcongr; norm_num
    _ = _ := by rw [mul_pow (2:ℝ),mul_pow]

theorem choose_amplify (n i m : ℕ) :
    n.choose i ^ m ≤ (n*m).choose (i*m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ,Nat.mul_succ,Nat.mul_succ,Nat.add_choose_eq]
    refine (Nat.mul_le_mul_right _ ih).trans ?_
    have h : (i*m,i) ∈ antidiagonal (i*m+i) := by simp
    exact single_le_sum (f:=fun x : ℕ × ℕ => (n*m).choose x.1 * n.choose x.2)
      (fun _ _ => Nat.zero_le _) h

variable {p r : ℕ} {K J : Type} [Field K] [DecidableEq K] [Fintype K]
    [Fintype J] [ExpChar K p]

theorem tail_aligned_slice (hp : 1 ≤ p) (hc : Fintype.card K = p^r)
    {Q : Matrix (Slice n i) J K} {A : Matrix J (Slice n i) K}
    (h : ∀ x y, (Q*A) x y ≠ 0 ↔ Avoids x y)
    (ht : 24 ≤ t) (hn : 2*i + 99*t = n) (hb : 4*n ≤ 9*i) :
    ((n.choose i:ℝ) * tailWeight (r*(p-1)) ^ (99*t))^2 ≤
      (2*((n:ℝ)+1))^3 * ((entries Q:ℝ) * entries A.transpose) := by
  obtain ⟨L,R,f,g,hfg,b,hm⟩ := paired_restriction (Q:=Q) (A:=A)
    (k:=i-99*t) hn (show i-99*t+99*t=i by omega) (by omega)
  have eq : ∀ x q, (L*R) x q ≠ 0 ↔ aligns x q := fun x q => by
    rw [hfg,h,b]
  have raw := tail_indicator_rate hp hc eq ht rfl (by omega) (by omega) (by omega) (by omega)
  have hl := length_pos hc
  have hw : (tailWeight (r*(p-1))^(99*t))^2 ≤
      (2*((n:ℝ)+1))^3 * (mean Q * mean A.transpose) := by
    have hq := mean_nonneg Q
    have ha := mean_nonneg A.transpose
    apply (pow_le_pow_iff_left₀ (sq_nonneg _) (by positivity) hl.ne').mp
    rw [tail_power hl,mul_pow]
    refine raw.trans (mul_le_mul ?_ ?_ (by unfold mean; positivity) (by positivity))
    · exact (tail_overhead (by omega : 160*t ≤ n)).trans
        (le_self_pow₀ (one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) n])) hl.ne')
    exact pow_le_pow_left₀ (mul_nonneg (mean_nonneg _) (mean_nonneg _)) hm _
  have cc : Fintype.card (Slice n i) = n.choose i := by simp [Slice]
  have hp' : (0:ℝ) < n.choose i := by exact_mod_cast Nat.choose_pos (show i ≤ n by omega)
  rw [mean,mean,cc,div_mul_div_comm,← sq,← mul_div_assoc,le_div_iff₀ (by positivity)] at hw
  rw [mul_pow,mul_comm]
  exact hw

end FourierEndpoint.WireNetwork.SupportLift
