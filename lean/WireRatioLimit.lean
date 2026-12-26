import WireExplicit
import Mathlib.Analysis.Asymptotics.Lemmas

namespace FourierEndpoint.WireNetwork.Spectral

open Filter
open scoped Topology Asymptotics

theorem normalized_error {N : ℝ} {d : ℕ} (hn : 1 < N) (hd : 2 ≤ d) :
    0 ≤ 1 - ((d:ℝ)*N^exponent d - ((d:ℝ)-1)*N)/(d*N^exponent d) ∧
    1 - ((d:ℝ)*N^exponent d - ((d:ℝ)-1)*N)/(d*N^exponent d) ≤
      2*(d:ℝ)^2 / Real.log N := by
  have hN : 0 < N := by linarith
  have hD : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have dp : (0:ℝ) < d := by linarith
  have hlog := Real.log_pos hn
  have tp : 0 < N^exponent d := Real.rpow_pos_of_pos hN _
  have h := mul_le_mul_of_nonneg_left (exponent_gap d (by omega)) hlog.le
  have base : Real.log N / (2*(d:ℝ)^2) ≤ N^(exponent d-1) := by
    rw [Real.rpow_def_of_pos hN]
    have h' := Real.add_one_le_exp (Real.log N * (exponent d-1))
    rw [← mul_one_div (Real.log N)]
    linarith
  have product := mul_le_mul_of_nonneg_right base hN.le
  rw [← Real.rpow_add_one hN.ne', sub_add_cancel, div_mul_eq_mul_div] at product
  have cross := (div_le_iff₀ (by positivity : (0:ℝ) < 2*(d:ℝ)^2)).mp product
  rw [one_sub_div (mul_pos dp tp).ne', sub_sub_cancel]
  refine ⟨div_nonneg (mul_nonneg (sub_nonneg.mpr hD) hN.le) (mul_pos dp tp).le, ?_⟩
  calc
    _ ≤ (d:ℝ)*N / (d*N^exponent d) := by gcongr; linarith
    _ = N/N^exponent d := mul_div_mul_left _ _ dp.ne'
    _ ≤ _ := (div_le_div_iff₀ tp hlog).mpr (by linarith)

theorem varying_depth {ι : Type} {l : Filter ι} (N : ι → ℝ) (d : ι → ℕ)
    (hn : ∀ᶠ i in l, 1 < N i) (hd : ∀ᶠ i in l, 2 ≤ d i)
    (small : (fun i => (d i : ℝ)^2) =o[l] (fun i => Real.log (N i))) :
    Tendsto (fun i => ((d i:ℝ)*(N i)^exponent (d i) - ((d i:ℝ)-1)*N i) /
      (d i*(N i)^exponent (d i))) l (𝓝 1) := by
  have up : Tendsto (fun i => 2*(d i:ℝ)^2 / Real.log (N i)) l (𝓝 0) := by
    simpa only [mul_zero, ← mul_div_assoc] using small.tendsto_div_nhds_zero.const_mul 2
  have h := (hn.and hd).mono fun _ e => normalized_error e.1 e.2
  have gap := tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds up (h.mono fun _ e => e.1) (h.mono fun _ e => e.2)
  simpa only [sub_sub_cancel,sub_zero] using gap.const_sub 1

theorem scaled_gap (d : ℕ) (hd : 2 ≤ d) :
    1/2 ≤ (d:ℝ)^2 * (exponent d - 1) ∧
    (d:ℝ)^2 * (exponent d - 1) ≤ 1/2 + 1/(2*((d:ℝ)-1)) := by
  have two : (2:ℝ) ≤ d := by exact_mod_cast hd
  have dp : (0:ℝ) < d := by linarith
  constructor
  · have h := exponent_gap d (by omega)
    rw [div_le_iff₀ (by positivity)] at h
    linarith
  · let u := (d:ℝ)-1
    have up : 0 < u := by unfold u; linarith
    have key : Real.sqrt (1+u^2) ≤ u+1/(2*u) := by
      rw [Real.sqrt_le_left (by positivity)]
      have cross : 2*u*(1/(2*u)) = 1 := by field_simp
      nlinarith [sq_nonneg (1/(2*u))]
    calc
      _ = (d:ℝ) * (Real.sqrt (1+u^2) - u) := by
        unfold u exponent
        field_simp
        ring
      _ ≤ (d:ℝ) * (1/(2*u)) := by gcongr; linarith
      _ = 1/2 + 1/(2*u) := by
        rw [show (d:ℝ) = u+1 by unfold u; ring]
        field_simp

theorem error_formula {N : ℝ} {d : ℕ} (hn : 1 < N) (hd : 2 ≤ d) :
    1 - ((d:ℝ)*N^exponent d - ((d:ℝ)-1)*N)/(d*N^exponent d) =
      (1-1/(d:ℝ)) * Real.exp (-(Real.log N/(d:ℝ)^2 * ((d:ℝ)^2*(exponent d-1)))) := by
  have np : 0 < N := by linarith
  have dp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have power := Real.rpow_pos_of_pos np (exponent d)
  rw [one_sub_div (by positivity), sub_sub_cancel,
    show -(Real.log N/(d:ℝ)^2 * ((d:ℝ)^2*(exponent d-1))) =
      Real.log N - Real.log N * exponent d by field_simp; ring,
    Real.exp_sub, Real.exp_log np, ← Real.rpow_def_of_pos np]
  field_simp

theorem varying_depth_iff {ι : Type} {l : Filter ι} (N : ι → ℝ) (d : ι → ℕ)
    (hn : ∀ᶠ i in l, 1 < N i) (hd : ∀ᶠ i in l, 2 ≤ d i) :
    Tendsto (fun i => ((d i:ℝ)*(N i)^exponent (d i) - ((d i:ℝ)-1)*N i) /
      (d i*(N i)^exponent (d i))) l (𝓝 1) ↔
    (fun i => (d i : ℝ)^2) =o[l] (fun i => Real.log (N i)) := by
  refine ⟨fun h => ?_, varying_depth N d hn hd⟩
  have tends : Tendsto (fun i => Real.log (N i)/(d i:ℝ)^2) l atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    have dec := h.const_sub 1
    rw [sub_self] at dec
    filter_upwards [hn,hd,dec.eventually_lt_const
      (show (0:ℝ) < (1/2)*Real.exp (-b) by positivity)] with i npos dpos step
    rw [error_formula npos dpos] at step
    have two : (2:ℝ) ≤ d i := by exact_mod_cast dpos
    have frac : (1:ℝ)/d i ≤ 1/2 := by gcongr
    have tail : (1:ℝ)/(2*((d i:ℝ)-1)) ≤ 1/2 := by
      apply one_div_le_one_div_of_le (by norm_num)
      linarith
    have up : (d i:ℝ)^2*(exponent (d i)-1) ≤ 1 := by
      linarith [(scaled_gap _ dpos).2]
    have nonneg := div_nonneg (Real.log_pos npos).le (sq_nonneg (d i:ℝ))
    by_contra! bad
    refine (not_le.mpr step) (mul_le_mul (by linarith) (Real.exp_le_exp.mpr ?_)
      (Real.exp_pos _).le (by linarith))
    exact neg_le_neg ((mul_le_of_le_one_right nonneg up).trans bad.le)
  refine (Asymptotics.isLittleO_iff_tendsto' ?_).mpr ?_
  · filter_upwards [hn] with i hi using fun e => ((Real.log_pos hi).ne' e).elim
  · exact tends.inv_tendsto_atTop.congr' (.of_forall fun _ => inv_div _ _)

theorem critical_depth {ι : Type} {l : Filter ι} (N : ι → ℝ) (d : ι → ℕ)
    (hn : ∀ᶠ i in l, 1 < N i) (hd : Tendsto d l atTop) {x : ℝ}
    (rate : Tendsto (fun i => Real.log (N i) / (d i:ℝ)^2) l (𝓝 x)) :
    Tendsto (fun i => ((d i:ℝ)*(N i)^exponent (d i) - ((d i:ℝ)-1)*N i) /
      (d i*(N i)^exponent (d i))) l (𝓝 (1 - Real.exp (-(x/2)))) := by
  have grows : Tendsto (fun i => (d i:ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hd
  have twice : Tendsto (fun i => 2*((d i:ℝ)-1)) l atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [grows.eventually (eventually_ge_atTop (b/2+1))] with i hi
    linarith
  have small : Tendsto (fun i => (1:ℝ)/(2*((d i:ℝ)-1))) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop twice
  have tail := small.const_add (1/2)
  rw [add_zero] at tail
  have large := hd.eventually (eventually_ge_atTop 2)
  have est := large.mono fun i h => scaled_gap (d i) h
  have conv := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tail
    (est.mono fun _ h => h.1) (est.mono fun _ h => h.2)
  have inv : Tendsto (fun i => (1:ℝ)/d i) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop grows
  have limit := ((inv.const_sub 1).mul (rate.mul conv).neg.rexp).const_sub 1
  rw [sub_zero,one_mul,← div_eq_mul_one_div] at limit
  refine limit.congr' ?_
  filter_upwards [hn, large] with i a b
  rw [← error_formula a b,sub_sub_cancel]

end FourierEndpoint.WireNetwork.Spectral
