import WireExponential
import WireSpectral

namespace FourierEndpoint.WireNetwork.Rounding

open Spectral

private theorem log_window {E l u : ℝ} {p q a b : ℕ}
    (hl : l ≤ E) (hu : E ≤ u) (h0 : 0 ≤ l)
    (hp : (p:ℝ) ≤ 10^10 * ((16*0.6931471803)*l))
    (hq : 10^10 * ((16*0.6931471808)*u) ≤ (q:ℝ))
    (small : q*10^14 ≤ scale)
    (low : a*scale ≤ 1000*iterateLower 44 (scale+p*10^14))
    (high : 1000*scale ≤ b*iterateLower 44 (scale-q*10^14)) :
    (a:ℝ) ≤ 1000*65536^E ∧ 1000*65536^E ≤ (b:ℝ) := by
  have hlog : Real.log 65536 = 16 * Real.log 2 := by
    convert Real.log_pow 2 16 using 1
    norm_num
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 65536), hlog]
  refine exp_interval (den:=1000) (hp.trans ?_) (le_trans ?_ hq) small low high
  · exact mul_le_mul_of_nonneg_left
      (mul_le_mul (mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (by norm_num))
        hl h0 (mul_nonneg (by norm_num) ((by norm_num : (0:ℝ) ≤ 0.6931471803).trans Real.log_two_gt_d9.le))) (by norm_num)
  · exact mul_le_mul_of_nonneg_left
      (mul_le_mul (mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (by norm_num))
        hu (h0.trans hl) (by norm_num)) (by norm_num)

private theorem exponent_window {d : ℕ} {l u : ℝ} (hd : (0:ℝ) < d)
    (hl : l*d-1 ≤ Real.sqrt (1+((d:ℝ)-1)^2))
    (hu : Real.sqrt (1+((d:ℝ)-1)^2) ≤ u*d-1) :
    l ≤ exponent d ∧ exponent d ≤ u := by
  unfold exponent
  exact ⟨(le_div_iff₀ hd).mpr (by linarith), (div_le_iff₀ hd).mpr (by linarith)⟩

def TableEntry (d rounded padding endpoint layered : ℕ) : Prop :=
  let E := exponent d
  let P := (65536:ℝ)^E
  |100000*E - rounded| < 1/2 ∧ ⌈P⌉₊ = padding ∧
    ⌈(d:ℝ)*P - ((d:ℝ)-1)*65536⌉₊ = endpoint ∧ ⌈(d:ℝ)*P⌉₊ = layered

theorem table_2 : TableEntry 2 120711 651637 1237738 1303274 := by
  obtain ⟨hl, hu⟩ := exponent_window (d:=2) (l:=1.20710678118) (u:=1.20710678119) (by norm_num)
    ((Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num))
    ((Real.sqrt_le_left (by norm_num)).mpr (by norm_num))
  obtain ⟨ha, hb⟩ := log_window (p:=133872425871) (q:=133872425970) (a:=651636770) (b:=651636780)
    hl hu (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  unfold TableEntry
  refine ⟨abs_lt.mpr ⟨?_,?_⟩, (Nat.ceil_eq_iff (by decide)).mpr ⟨?_,?_⟩,
    (Nat.ceil_eq_iff (by decide)).mpr ⟨?_,?_⟩, (Nat.ceil_eq_iff (by decide)).mpr ⟨?_,?_⟩⟩
  all_goals norm_num at *; linarith

theorem table_3 : TableEntry 3 107869 156851 339480 470552 := by
  obtain ⟨hl, hu⟩ := exponent_window (d:=3) (l:=1.07868932583) (u:=1.07868932584) (by norm_num)
    ((Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num))
    ((Real.sqrt_le_left (by norm_num)).mpr (by norm_num))
  obtain ⟨ha, hb⟩ := log_window (p:=119630474339) (q:=119630474427) (a:=156850348) (b:=156850350)
    hl hu (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  unfold TableEntry
  refine ⟨abs_lt.mpr ⟨?_,?_⟩, (Nat.ceil_eq_iff (by decide)).mpr ⟨?_,?_⟩,
    (Nat.ceil_eq_iff (by decide)).mpr ⟨?_,?_⟩, (Nat.ceil_eq_iff (by decide)).mpr ⟨?_,?_⟩⟩
  all_goals norm_num at *; linarith

theorem table_4 : TableEntry 4 104057 102774 214487 411095 := by
  obtain ⟨hl, hu⟩ := exponent_window (d:=4) (l:=1.04056941504) (u:=1.04056941505) (by norm_num)
    ((Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num))
    ((Real.sqrt_le_left (by norm_num)).mpr (by norm_num))
  obtain ⟨ha, hb⟩ := log_window (p:=115402840950) (q:=115402841035) (a:=102773631) (b:=102773633)
    hl hu (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  unfold TableEntry
  refine ⟨abs_lt.mpr ⟨?_,?_⟩, (Nat.ceil_eq_iff (by decide)).mpr ⟨?_,?_⟩,
    (Nat.ceil_eq_iff (by decide)).mpr ⟨?_,?_⟩, (Nat.ceil_eq_iff (by decide)).mpr ⟨?_,?_⟩⟩
  all_goals norm_num at *; linarith

theorem table_8 : TableEntry 8 100888 72322 119820 578572 := by
  obtain ⟨hl, hu⟩ := exponent_window (d:=8) (l:=1.00888347648) (u:=1.00888347649) (by norm_num)
    ((Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num))
    ((Real.sqrt_le_left (by norm_num)).mpr (by norm_num))
  obtain ⟨ha, hb⟩ := log_window (p:=111888757915) (q:=111888757998) (a:=72321431) (b:=72321433)
    hl hu (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  unfold TableEntry
  refine ⟨abs_lt.mpr ⟨?_,?_⟩, (Nat.ceil_eq_iff (by decide)).mpr ⟨?_,?_⟩,
    (Nat.ceil_eq_iff (by decide)).mpr ⟨?_,?_⟩, (Nat.ceil_eq_iff (by decide)).mpr ⟨?_,?_⟩⟩
  all_goals norm_num at *; linarith

end FourierEndpoint.WireNetwork.Rounding
