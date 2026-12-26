import WireTailAttain
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Topology.Instances.EReal.Lemmas

namespace FourierEndpoint.WireNetwork.PartialMatch.Envelope

open Real Filter Topology
noncomputable section

variable {k m : ℕ → ℕ} {x y : ℝ}

theorem small_limit : Tendsto (fun i : ℕ => (1:ℝ)/i) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

theorem length_limit (hx : 0 < x) (hy : 0 < y)
    (hk : Tendsto (fun i => (k i:ℝ)/i) atTop (𝓝 x))
    (hm : Tendsto (fun i => (m i:ℝ)/i) atTop (𝓝 y)) :
    Tendsto (fun i => log (3*(((k i + m i:ℕ):ℝ)+1))/i) atTop (𝓝 0) := by
  let f := fun i : ℕ => 3*(((k i + m i:ℕ):ℝ)+1)
  have h : Tendsto (fun i => f i/i) atTop (𝓝 (3*(x+y))) := by
    have e := (((hk.add hm).add small_limit).const_mul 3)
    rw [add_zero] at e
    refine e.congr' ?_
    filter_upwards with i
    unfold f
    push_cast
    ring
  have htop : Tendsto f atTop atTop := by
    have h0 := h.pos_mul_atTop (by positivity) (tendsto_natCast_atTop_atTop (R:=ℝ))
    refine h0.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with i hi
    exact div_mul_cancel₀ _ (by positivity : (i:ℝ) ≠ 0)
  have g := (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp htop).mul h
  rw [zero_mul] at g
  refine g.congr' ?_
  filter_upwards with i
  change log (f i) / f i * (f i / i) = log (f i) / i
  rw [← mul_div_assoc,div_mul_cancel₀ _ (by unfold f; positivity)]

theorem reserve_limit (hx : 0 < x) (hy : 0 < y)
    (hk : Tendsto (fun i => (k i:ℝ)/i) atTop (𝓝 x))
    (hm : Tendsto (fun i => (m i:ℝ)/i) atTop (𝓝 y)) :
    Tendsto (fun i => reserve (k i + m i)/i) atTop (𝓝 0) := by
  have e := (length_limit hx hy hk hm).div_const (-log smallTilt)
  rw [zero_div] at e
  refine e.congr' ?_
  filter_upwards with i
  unfold reserve
  ring

theorem limit_units (hx : 0 < x) (hy : 0 < y)
    (hk : Tendsto (fun i => (k i:ℝ)/i) atTop (𝓝 x))
    (hm : Tendsto (fun i => (m i:ℝ)/i) atTop (𝓝 y)) :
    Tendsto (fun i => (units (k i) (m i):ℝ)/i) atTop (𝓝 (min (x/2) (y/(4*cutoff)))) := by
  have f : Tendsto (fun i => capacity (k i) (m i)/i) atTop (𝓝 (min (x/2) (y/(4*cutoff)))) := by
    have g := (hk.div_const 2).min (((hm.sub (reserve_limit hx hy hk hm)).sub small_limit).div_const
      (4*cutoff))
    rw [sub_zero,sub_zero] at g
    refine g.congr' ?_
    filter_upwards with i
    unfold capacity
    rw [← min_div_div_right (by positivity : (0:ℝ) ≤ i)]
    congr 1 <;> ring
  have low := f.sub small_limit
  rw [sub_zero] at low
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low f
  · filter_upwards with i
    rw [← sub_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact (sub_le_iff_le_add.mpr (Nat.lt_floor_add_one _).le)
  · have hc := cutoff_pos
    have pos := f.eventually (lt_mem_nhds (lt_min (by positivity) (by positivity) :
      0 < min (x/2) (y/(4*cutoff))))
    filter_upwards [pos,eventually_gt_atTop 0] with i h hi
    have h' : 0 < capacity (k i) (m i) := by
      change 0 < capacity (k i) (m i)/i at h
      exact (div_pos_iff_of_pos_right (by positivity : (0:ℝ) < i)).mp h
    exact div_le_div_of_nonneg_right (Nat.floor_le h'.le) (by positivity)

theorem eventual_certificate (hx : 0 < x) (hy : 0 < y)
    (hk : Tendsto (fun i => (k i:ℝ)/i) atTop (𝓝 x))
    (hm : Tendsto (fun i => (m i:ℝ)/i) atTop (𝓝 y)) :
    ∀ᶠ i in atTop, Certified (k i) (m i) (achieved (k i) (m i)) := by
  have hc := cutoff_pos
  have pos : 0 < (4*mix-1)*min (x/2) (y/(4*cutoff)) :=
    mul_pos (by linarith [mix_bounds.1]) (lt_min (by positivity) (by positivity))
  have h := (reserve_limit hx hy hk hm).eventually_lt
    ((limit_units hx hy hk hm).const_mul (4*mix-1)) pos
  filter_upwards [h,eventually_gt_atTop 0] with i hi hp
  apply attain
  rw [← mul_div_assoc] at hi
  exact (div_lt_div_iff_of_pos_right (by positivity : (0:ℝ) < i)).mp hi |>.le

theorem attained_limit (hx : 0 < x) (hy : 0 < y)
    (hk : Tendsto (fun i => (k i:ℝ)/i) atTop (𝓝 x))
    (hm : Tendsto (fun i => (m i:ℝ)/i) atTop (𝓝 y)) :
    Tendsto (fun i => achieved (k i) (m i)/i) atTop (𝓝 (slope x y)) := by
  have e := ((limit_units hx hy hk hm).const_mul (γ*4)).sub
    ((((length_limit hx hy hk hm).const_mul 3).add (small_limit.const_mul (log 2))).div_const
      (2*log 2))
  have hz : γ*4*min (x/2) (y/(4*cutoff)) = slope x y := by
    unfold slope
    rw [mul_assoc, mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 4)]
    congr 2 <;> ring
  rw [mul_zero,mul_zero,add_zero,zero_div,sub_zero,hz] at e
  refine e.congr' ?_
  filter_upwards with i
  unfold achieved loss overhead
  push_cast
  ring

theorem optimal (hx : 0 < x) (hy : 0 < y)
    (hk : Tendsto (fun i => (k i:ℝ)/i) atTop (𝓝 x))
    (hm : Tendsto (fun i => (m i:ℝ)/i) atTop (𝓝 y)) :
    (∃ B : ℕ → ℝ, (∀ᶠ i in atTop, Certified (k i) (m i) (B i)) ∧
      Tendsto (fun i => B i/i) atTop (𝓝 (slope x y))) ∧
    ∀ B : ℕ → ℝ, (∀ᶠ i in atTop, Certified (k i) (m i) (B i)) →
      limsup (fun i => ((B i/i : ℝ) : EReal)) atTop ≤ (slope x y : EReal) := by
  refine ⟨⟨_,eventual_certificate hx hy hk hm,attained_limit hx hy hk hm⟩,?_⟩
  intro B good
  have h : Tendsto (fun i => slope (k i) (m i)/i) atTop (𝓝 (slope x y)) := by
    refine (((hk.const_mul 2).min (hm.div_const cutoff)).const_mul γ).congr' ?_
    filter_upwards with i
    unfold slope
    rw [mul_div_assoc,← min_div_div_right (by positivity : (0:ℝ) ≤ i)]
    congr 2 <;> ring
  rw [← (EReal.tendsto_coe.mpr h).limsup_eq]
  refine limsup_le_limsup ?_
  filter_upwards [good] with i hi
  exact EReal.coe_le_coe_iff.mpr (div_le_div_of_nonneg_right (ceiling _ _ hi) (by positivity))

theorem lower_limit (hx : 0 < x) (hy : 0 < y)
    (hk : Tendsto (fun i => (k i:ℝ)/i) atTop (𝓝 x))
    (hm : Tendsto (fun i => (m i:ℝ)/i) atTop (𝓝 y))
    {B : ℕ → ℝ} (pay : ∀ᶠ i in atTop, Guarantees (k i) (m i) (B i)) :
    (slope x y : EReal) ≤ liminf (fun i => ((B i/i : ℝ) : EReal)) atTop := by
  rw [← (EReal.tendsto_coe.mpr (attained_limit hx hy hk hm)).liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [eventual_certificate hx hy hk hm,pay] with i cert yes
  exact EReal.coe_le_coe_iff.mpr (div_le_div_of_nonneg_right (yes cert) (by positivity))

end
end FourierEndpoint.WireNetwork.PartialMatch.Envelope
