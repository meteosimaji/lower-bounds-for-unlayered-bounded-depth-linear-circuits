import WireTailRate
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Topology.Instances.EReal.Lemmas

namespace FourierEndpoint.WireNetwork.PartialMatch

open Filter Topology Spectral LocalBlock Marked
open OrbitCover (DegreeLift)

theorem div_density (k : ℕ → ℕ) {x : ℝ}
    (ratio : Tendsto (fun n => (k n:ℝ)/n) atTop (𝓝 x))
    {d : ℕ} (pos : 0 < d) :
    Tendsto (fun n => ((k n / d:ℕ):ℝ)/n) atTop (𝓝 (x/d)) := by
  have dp : (0:ℝ) < d := by exact_mod_cast pos
  have upper : Tendsto (fun n => ((k n:ℝ)/d)/n) atTop (𝓝 (x/d)) := by
    convert ratio.div_const (d:ℝ) using 1
    funext n
    ring
  have small : Tendsto (fun n : ℕ => (1:ℝ)/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have lower := upper.sub small
  rw [sub_zero] at lower
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower upper
  · filter_upwards with n
    rw [← sub_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [sub_le_iff_le_add,div_le_iff₀ dp,mul_comm]
    exact_mod_cast (Nat.lt_mul_div_succ (k n) pos).le
  · filter_upwards with n
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [le_div_iff₀ dp,mul_comm]
    exact_mod_cast Nat.mul_div_le (k n) d

theorem tail_density (k : ℕ → ℕ) (hk : ∀ᶠ n in atTop, k n ≤ n) {x : ℝ}
    (ratio : Tendsto (fun n => (k n:ℝ)/n) atTop (𝓝 x)) :
    Tendsto (fun n => (min (k n / 80) ((n-k n) / 99):ℕ)/ (n:ℝ)) atTop
      (𝓝 (min (x/80) ((1-x)/99))) := by
  have rest : Tendsto (fun n => ((n-k n:ℕ):ℝ)/n) atTop (𝓝 (1-x)) := by
    refine (tendsto_const_nhds.sub ratio).congr' ?_
    filter_upwards [hk, eventually_gt_atTop 0] with n h hn
    rw [Nat.cast_sub h,sub_div,div_self (by positivity : (n:ℝ) ≠ 0)]
  have both := (div_density k ratio (d:=80) (by decide)).min
    (div_density _ rest (d:=99) (by decide))
  push_cast at both
  refine both.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Nat.cast_min, min_div_div_right (by positivity : (0:ℝ) ≤ n)]

theorem tail_log_loss {a n r : ℕ} {D : ℝ} (hn : 0 < n) (ha : a ≤ n)
    (hD : 0 ≤ D) (rate : ((2:ℝ)^a)^((Real.sqrt 5 - 2)/2) ≤
      Real.sqrt (2*(3*((a:ℝ)+1))^3) * D^r) :
    ((Real.sqrt 5 - 2)/2) * ((a:ℝ)/n) -
        (Real.log 432 / n + 3 * (Real.log n / n)) / Real.log 2 ≤
      r * Real.logb 2 D / n := by
  have np : (1:ℝ) ≤ n := by exact_mod_cast hn
  have up : (a:ℝ)+1 ≤ 2*n := by linarith [show (a:ℝ) ≤ n by exact_mod_cast ha]
  have sq : Real.sqrt (2*(3*((a:ℝ)+1))^3) ≤ 432*n^3 := by
    apply (Real.sqrt_le_self_iff.mpr (Or.inr _)).trans
    · calc
        _ ≤ 2*(3*(2*(n:ℝ)))^3 := by gcongr
        _ = _ := by ring
    · have ge : (1:ℝ) ≤ 3*((a:ℝ)+1) := by linarith [Nat.cast_nonneg (α:=ℝ) a]
      linarith [one_le_pow₀ ge (n:=3)]
  have logle := Real.log_le_log (by positivity)
    (rate.trans (mul_le_mul_of_nonneg_right sq (pow_nonneg hD r)))
  have nonzero : D^r ≠ 0 := by
    intro h
    rw [h,mul_zero] at rate
    exact (not_lt_of_ge rate) (by positivity)
  rw [Real.log_rpow (by positivity),Real.log_pow, Real.log_mul (by positivity) nonzero,
      Real.log_mul (by norm_num) (by positivity), Real.log_pow,Real.log_pow] at logle
  have lp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.logb]
  field_simp
  push_cast at logle
  linarith

theorem tail_loss_limit :
    Tendsto (fun n : ℕ => (Real.log 432 / n + 3 * (Real.log n / n)) / Real.log 2)
      atTop (𝓝 0) := by
  have ratio : Tendsto (fun n : ℕ => Real.log n / n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have fixed : Tendsto (fun n : ℕ => Real.log 432 / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  simpa only [mul_zero,add_zero,zero_div] using
    (fixed.add (ratio.const_mul 3)).div_const (Real.log 2)

theorem tail_liminf {k r : ℕ → ℕ} {D : ℕ → ℝ} {x : ℝ}
    (hx : 0 < x) (hx' : x < 1) (hk : ∀ᶠ n in atTop, k n ≤ n)
    (ratio : Tendsto (fun n => (k n:ℝ)/n) atTop (𝓝 x))
    (hD : ∀ᶠ n in atTop, 0 ≤ D n)
    (rate : ∀ᶠ n in atTop, ∀ t : ℕ, 24 ≤ t → 80*t ≤ k n → 99*t ≤ n-k n →
      ((2:ℝ)^(160*t))^((Real.sqrt 5 - 2)/2) ≤
        Real.sqrt (2*(3*(((160*t:ℕ):ℝ)+1))^3) * (D n)^(r n)) :
    ((((Real.sqrt 5 - 2)/2) * min (2*x) (160/99*(1-x)) : ℝ) : EReal) ≤
      liminf (fun n => ((r n * Real.logb 2 (D n) / n : ℝ) : EReal)) atTop := by
  let t := fun n => min (k n / 80) ((n-k n) / 99)
  have density := tail_density k hk ratio
  have large : ∀ᶠ n in atTop, 24 ≤ t n := by
    have pos : 0 < min (x/80) ((1-x)/99) :=
      lt_min (by positivity) (div_pos (by linarith) (by norm_num))
    have grows := density.pos_mul_atTop pos
      (tendsto_natCast_atTop_atTop (R:=ℝ))
    filter_upwards [grows.eventually (eventually_ge_atTop (24:ℝ)),
      eventually_gt_atTop 0] with n h hn
    change 24 ≤ (t n:ℝ)/n*n at h
    rw [div_mul_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)] at h
    exact_mod_cast h
  have scaled : Tendsto (fun n => ((160*t n:ℕ):ℝ)/n) atTop
      (𝓝 (min (2*x) (160/99*(1-x)))) := by
    have e : (160:ℝ)*min (x/80) ((1-x)/99) = min (2*x) (160/99*(1-x)) := by
      rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 160)]
      congr 1 <;> ring
    rw [← e]
    refine (density.const_mul 160).congr' ?_
    filter_upwards with n
    simp only [t,Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc]
  have limit := (scaled.const_mul ((Real.sqrt 5 - 2)/2)).sub tail_loss_limit
  rw [sub_zero] at limit
  rw [← (EReal.tendsto_coe.mpr limit).liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [hk, hD, large, rate, eventually_gt_atTop 0] with n kn hn start cost np
  have left : 80*t n ≤ k n := by unfold t; omega
  have right : 99*t n ≤ n-k n := by unfold t; omega
  exact EReal.coe_le_coe_iff.mpr (tail_log_loss np (by omega : 160*t n ≤ n)
    hn (cost (t n) start left right))

theorem tail_image_liminf {k r : ℕ → ℕ} {x : ℝ}
    {K J : ℕ → Type} [∀ n, Field (K n)] [∀ n, DecidableEq (K n)] [∀ n, Fintype (J n)]
    (Q : ∀ n, Matrix (Bits n) (J n) (K n))
    (A : ∀ n, Matrix (J n) (Query n (k n)) (K n))
    {φ : ∀ n, K n →* K n}
    (hl : ∀ᶠ n in atTop, DegreeLift (φ n) (r n))
    (hm : ∀ᶠ n in atTop, ∀ u v, φ n ((Q n * A n) u v) = table n (k n) (K n) u v)
    (hx : 0 < x) (hx' : x < 1) (hk : ∀ᶠ n in atTop, k n ≤ n)
    (ratio : Tendsto (fun n => (k n:ℝ)/n) atTop (𝓝 x)) :
    ((((Real.sqrt 5 - 2)/2) * min (2*x) (160/99*(1-x)) : ℝ) : EReal) ≤
      liminf (fun n => ((r n * Real.logb 2 (mean (Q n) * mean (A n).transpose) / n : ℝ) :
        EReal)) atTop := by
  refine tail_liminf (r:=r) (D:=fun n => mean (Q n) * mean (A n).transpose)
    hx hx' hk ratio (.of_forall fun _ => mul_nonneg (mean_nonneg _) (mean_nonneg _)) ?_
  filter_upwards [hl,hm,hk] with n lift cost kn
  intro t start left right
  exact tail_degree_image (Q:=Q n) (A:=A n) lift cost start rfl (by omega) left kn right

theorem tail_plot_maximum (x : ℝ) :
    min (2*x) (160/99*(1-x)) ≤ 160/179 ∧
      (min (2*x) (160/99*(1-x)) = 160/179 ↔ x = 80/179) := by
  rcases le_total (2*x) (160/99*(1-x)) with h|h
  · rw [min_eq_left h]
    constructor
    · linarith
    · constructor <;> intro <;> linarith
  · rw [min_eq_right h]
    constructor
    · linarith
    · constructor <;> intro <;> linarith

theorem tail_plot_half :
    let y := ((Real.sqrt 5 - 2)/2) * min (2*(1/2)) (160/99*(1-1/2))
    95381/1000000 < y ∧ y < 95382/1000000 := by
  dsimp
  rw [min_eq_right (by norm_num : (160:ℝ)/99*(1-1/2) ≤ 2*(1/2))]
  have low : (2236067977:ℝ)/1000000000 < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hi : Real.sqrt 5 < (22360680:ℝ)/10000000 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  constructor <;> linarith

end FourierEndpoint.WireNetwork.PartialMatch
