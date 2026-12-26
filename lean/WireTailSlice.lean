import WireTailOptimized
import WireTailBand

namespace FourierEndpoint.WireNetwork.PartialMatch.Envelope

open Real Filter Topology LocalBlock Marked
open OrbitCover (indicator_lift)
open SupportLift (masks_pair sum_masks_power)

noncomputable section

theorem linear_ratio (a : ℕ) :
    Tendsto (fun i : ℕ => ((a*i:ℕ):ℝ)/i) atTop (𝓝 (a:ℝ)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with i hi
  rw [Nat.cast_mul,mul_div_cancel_right₀ _ (by positivity : (i:ℝ) ≠ 0)]

theorem fixed_ratio {b c : ℕ} (hb : 0 < b) (hc : 0 < c) {B : ℝ}
    (h : ∀ t : ℕ, Guarantees (b*t) (c*t) (B*t)) :
    slope b c ≤ B := by
  have hp : (0:ℝ) < b := by exact_mod_cast hb
  have hq : (0:ℝ) < c := by exact_mod_cast hc
  apply le_of_tendsto (attained_limit hp hq (linear_ratio b) (linear_ratio c))
  filter_upwards [eventual_certificate hp hq (linear_ratio b) (linear_ratio c),
    eventually_gt_atTop 0] with i hs hi
  exact (div_le_iff₀ (by positivity : (0:ℝ) < i)).mpr (h i hs)

variable {K J : Type} [Field K] [Fintype K] [DecidableEq K] [Fintype J]
    {n i a b d m r p : ℕ} [ExpChar K p]

theorem indicator_guarantees (hp : 1 ≤ p) (hc : Fintype.card K = p^r)
    {Q : Matrix (Bits n) J K} {A : Matrix J (Query n b) K}
    (hm : ∀ x y, (Q*A) x y ≠ 0 ↔ aligns x y)
    (hk : b ≤ n) {D : ℝ} (bound : mean Q * mean A.transpose ≤ D) :
    Guarantees b (n-b) (((r*(p-1):ℕ):ℝ) * logb 2 D) := by
  refine image_guarantees (Q:=Q) (A:=A) (indicator_lift hp hc) hk ?_ bound
  intro x y
  change (if (Q*A) x y = 0 then (0:K) else 1) = _
  have he := hm x y
  unfold aligns at he
  simp only [table,Matrix.of_apply,← he,Ne,ite_not]

theorem slice_guarantees (hp : 1 ≤ p) (hc : Fintype.card K = p^r)
    {Q : Matrix (Slice a i) J K} {A : Matrix J (Slice a i) K}
    (h : ∀ x y, (Q*A) x y ≠ 0 ↔ Avoids x y)
    (hn : 2*i+d = a) (hi : b+d = i)
    {C : ℝ} (bound : (entries Q:ℝ) * entries A.transpose ≤ (a.choose i:ℝ)^2*C) :
    Guarantees b d (((r*(p-1):ℕ):ℝ) * logb 2 C) := by
  obtain ⟨L,R,f,g,hfg,ev,hm⟩ := paired_restriction (Q:=Q) (A:=A) hn hi (by omega)
  have eq : ∀ x q, (L*R) x q ≠ 0 ↔ aligns x q := fun x q => by rw [hfg,h,ev]
  have cc : Fintype.card (Slice a i) = a.choose i := by simp [Slice]
  have vp : (0:ℝ) < a.choose i := by exact_mod_cast Nat.choose_pos (show i ≤ a by omega)
  have ub : mean Q * mean A.transpose ≤ C := by
    rw [mean,mean,cc,div_mul_div_comm,← sq,div_le_iff₀ (by positivity),mul_comm C]
    exact bound
  have e := indicator_guarantees hp hc eq (by omega) (hm.trans ub)
  rwa [show i-b = d by omega] at e

theorem slice_scaled (hp : 1 ≤ p) (hc : Fintype.card K = p^r)
    {Q : Matrix (Bits n) J K} {A : Matrix J (Bits n) K}
    (h : ∀ x y, (Q*A) x y ≠ 0 ↔ ∀ j, y j = 0 ∨ x j = 0)
    (e : Fin m × Fin n ≃ Fin a) (hn : 2*i+d = a) (hi : b+d = i)
    {C : ℝ} (bound : ((entries Q:ℝ) * entries A.transpose)^m ≤ (a.choose i:ℝ)^2*C) :
    Guarantees b d (((r*(p-1):ℕ):ℝ) * logb 2 C) := by
  refine slice_guarantees hp hc (masks_pair e h) hn hi (le_trans ?_ bound)
  rw [mul_pow]
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · exact_mod_cast sum_masks_power e i Q
  · exact_mod_cast sum_masks_power e i A.transpose

theorem slice_rate (hp : 1 ≤ p) (hc : Fintype.card K = p^r)
    {Q : Matrix (Bits n) J K} {A : Matrix J (Bits n) K}
    (h : ∀ x y, (Q*A) x y ≠ 0 ↔ ∀ j, y j = 0 ∨ x j = 0)
    (e : Fin m × Fin n ≃ Fin a) (hn : 2*i+d = a) (hi : b+d = i)
    (hb : 0 < b) (hd : 0 < d) :
    slope b d ≤ ((r*(p-1):ℕ):ℝ) *
      logb 2 (((entries Q:ℝ) * entries A.transpose)^m / (a.choose i:ℝ)^2) := by
  have ecard : m*n = a := by simpa using Fintype.card_congr e
  apply fixed_ratio hb hd
  intro t
  let f : Fin (m*t) × Fin n ≃ Fin (a*t) :=
    Fintype.equivOfCardEq (by
      simp only [Fintype.card_prod,Fintype.card_fin]
      rw [← ecard]
      ring)
  rw [mul_right_comm, mul_assoc,← logb_pow]
  refine slice_scaled hp hc h f
    (show 2*(i*t)+d*t = a*t by rw [← mul_assoc,← add_mul,hn])
    (show b*t+d*t = i*t by rw [← add_mul,hi]) ?_
  rw [div_pow,← mul_div_assoc,le_div_iff₀ (by
    have : (0:ℝ) < a.choose i := by exact_mod_cast Nat.choose_pos (show i ≤ a by omega)
    positivity)]
  rw [pow_mul _ m t,mul_comm _ (((a.choose i:ℝ)^2)^t),← pow_mul _ 2 t,mul_comm 2 t,
    pow_mul _ t 2]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (by exact_mod_cast SupportLift.choose_amplify a i t) _) (by positivity)

end
end FourierEndpoint.WireNetwork.PartialMatch.Envelope
