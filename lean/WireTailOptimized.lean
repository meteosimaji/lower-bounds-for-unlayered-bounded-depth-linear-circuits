import WireTailEnvelope
import WireTailCentral

namespace FourierEndpoint.WireNetwork.PartialMatch.Envelope

open Real Filter Topology LocalBlock
open OrbitCover (DegreeLift indicator_lift identity_lift)

noncomputable section

theorem log_target (a : ℕ) :
    log (((2:ℝ)^a)^(√5 - 1)) = target a := by
  rw [log_rpow (by positivity),log_pow,target,mul_assoc]

theorem log_overhead (a : ℕ) :
    log ((3*((a:ℝ)+1))^3) = overhead a := by
  rw [log_pow,overhead]
  push_cast
  rfl

theorem low_discard {a w : ℕ} {y : ℝ} (hy : 0 < y)
    (h : overhead a + 2 * center a w y < target a) :
    (3*((a:ℝ)+1))^3 * (((1+y)^a/y^w)^2) < ((2:ℝ)^a)^(√5-1) := by
  rw [← log_lt_log_iff (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_target,log_overhead,log_pow,
    log_div (by positivity) (by positivity),log_pow,log_pow]
  push_cast
  exact h

theorem high_score {a h m r : ℕ} {z D s : ℝ} (hz : 0 < z)
    (hs : 2*s*log 2 ≤ target a - overhead a - queryCost a h m z)
    (raw : ((2:ℝ)^a)^(√5-1) ≤
      (3*((a:ℝ)+1))^3 * ((2^a + (3+z)^a/(3^m*z^h)) * D^(2*r))) :
    s ≤ r * logb 2 D := by
  have hd : D^(2*r) ≠ 0 := by
    intro no
    rw [no,mul_zero,mul_zero] at raw
    exact raw.not_gt (by positivity)
  have hlog := log_le_log (by positivity) raw
  rw [log_target,log_mul (by positivity) (mul_ne_zero (by positivity) hd),
    log_overhead,log_mul (by positivity) hd,log_pow] at hlog
  push_cast at hlog
  unfold queryCost at hs
  rw [logb, ← mul_div_assoc, le_div_iff₀ log_two]
  linarith only [hs,hlog]

variable {K J : Type} [Field K] [Fintype J] [DecidableEq K] {n k r : ℕ}
    {Q : Matrix (Bits n) J K} {A : Matrix J (Query n k) K}

theorem image_guarantees {φ : K →* K} (hl : DegreeLift φ r) (hk : k ≤ n)
    (hm : ∀ x y, φ ((Q*A) x y) = table n k K x y)
    {D : ℝ} (bound : mean Q * mean A.transpose ≤ D) :
    Guarantees k (n-k) (r * logb 2 D) := by
  rintro s ⟨a,d,h,w,y,z,ha,hd,lo,hi,start,stop,width,hy,sy,hz,hc,hs⟩
  have raw := tail_image hl Q A hm (by omega : a ≤ n) hk hd lo hi start stop width hz hy sy
  have zp : 0 < z := by linarith
  apply high_score zp hs
  rcases le_total (((1+y)^a/y^w)^2)
      ((2^a+(3+z)^a/(3^(n-k)*z^h)) * (mean Q * mean A.transpose)^(2*r)) with high|low
  · rw [max_eq_right high] at raw
    exact raw.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg (mean_nonneg _) (mean_nonneg _)) bound _) (by positivity))
        (by positivity))
  · rw [max_eq_left low] at raw
    exact (raw.not_gt (low_discard hy hc)).elim

theorem degree_rate (hk : k ≤ n) (hm : Q*A = table n k K)
    (room : HasRoom k (n-k)) :
    (2:ℝ)^achieved k (n-k) ≤ mean Q * mean A.transpose := by
  have h := image_guarantees (Q:=Q) (A:=A) (identity_lift K) hk
    (fun x y => congrFun (congrFun hm x) y) le_rfl (attain room)
  rw [Nat.cast_one,one_mul] at h
  have hn : 0 < mean Q * mean A.transpose := by
    rcases (mul_nonneg (mean_nonneg Q) (mean_nonneg A.transpose)).eq_or_lt with zero|pos
    · have e := image_guarantees (Q:=Q) (A:=A) (identity_lift K) hk
        (fun x y => congrFun (congrFun hm x) y)
        (zero.ge.trans (by positivity : (0:ℝ) ≤ 2^(achieved k (n-k)-1))) (attain room)
      rw [Nat.cast_one,one_mul,Real.logb_rpow (by norm_num) (by norm_num)] at e
      linarith
    exact pos
  exact (le_logb_iff_rpow_le (by norm_num) hn).mp h

theorem image_liminf {k r : ℕ → ℕ} {x : ℝ}
    {K J : ℕ → Type} [∀ n, Field (K n)] [∀ n, DecidableEq (K n)] [∀ n, Fintype (J n)]
    (Q : ∀ n, Matrix (Bits n) (J n) (K n))
    (A : ∀ n, Matrix (J n) (Query n (k n)) (K n))
    {φ : ∀ n, K n →* K n}
    (hl : ∀ᶠ n in atTop, DegreeLift (φ n) (r n))
    (hm : ∀ᶠ n in atTop, ∀ u v, φ n ((Q n * A n) u v) = table n (k n) (K n) u v)
    (hx : 0 < x) (hx' : x < 1) (hk : ∀ᶠ n in atTop, k n ≤ n)
    (ratio : Tendsto (fun n => (k n:ℝ)/n) atTop (𝓝 x)) :
    (slope x (1-x) : EReal) ≤
      liminf (fun n => ((r n * logb 2 (mean (Q n) * mean (A n).transpose) / n : ℝ) :
        EReal)) atTop := by
  have rest : Tendsto (fun n => ((n-k n:ℕ):ℝ)/n) atTop (𝓝 (1-x)) := by
    refine (tendsto_const_nhds.sub ratio).congr' ?_
    filter_upwards [hk, eventually_gt_atTop 0] with n h hn
    rw [Nat.cast_sub h,sub_div,div_self (by positivity : (n:ℝ) ≠ 0)]
  refine lower_limit hx (sub_pos.mpr hx') ratio rest ?_
  filter_upwards [hl,hm,hk] with n lift cost kn
  exact image_guarantees (Q:=Q n) (A:=A n) lift kn cost le_rfl

end
end FourierEndpoint.WireNetwork.PartialMatch.Envelope
