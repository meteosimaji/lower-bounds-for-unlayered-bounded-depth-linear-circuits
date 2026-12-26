import WireTailEntropy

namespace FourierEndpoint.WireNetwork.PartialMatch.Envelope

open Real
noncomputable section

def target (a : ℕ) : ℝ := (√5-1)*a*log 2

def overhead (a : ℕ) : ℝ := 3 * log (3*((a:ℝ)+1))

def center (a w : ℕ) (y : ℝ) : ℝ := a * log (1+y) - w * log y

def exterior (a h m : ℕ) (z : ℝ) : ℝ := a * log (3+z) - h * log z - m * log 3

def queryCost (a h m : ℕ) (z : ℝ) : ℝ := log (2^a + (3+z)^a/(3^m*z^h))

def Certified (k m : ℕ) (s : ℝ) : Prop :=
  ∃ (a d h w : ℕ) (y z : ℝ), a ≤ k+m ∧ d ≤ k ∧ a ≤ 2*d ∧ 2*d ≤ a+1 ∧
    h ≤ d ∧ d ≤ 2*h ∧ 2*h ≤ d+w ∧ 0 < y ∧ y ≤ 1 ∧ 1 ≤ z ∧
    overhead a + 2*center a w y < target a ∧
    2*s*log 2 ≤ target a - overhead a - queryCost a h m z

def Guarantees (k m : ℕ) (B : ℝ) : Prop := ∀ ⦃s⦄, Certified k m s → s ≤ B

theorem target_eq (a : ℕ) : target a = (2*γ+1)*a*log 2 := by
  unfold γ target
  ring

theorem cost_identity (a h m : ℕ) {z : ℝ} (hz : 0 < z) :
    log ((3+z)^a/(3^m*z^h)) = exterior a h m z := by
  rw [log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_pow]
  unfold exterior
  ring

theorem cost_floor (a h m : ℕ) {z : ℝ} (hz : 0 < z) :
    (a:ℝ)*log 2 ≤ queryCost a h m z ∧ exterior a h m z ≤ queryCost a h m z := by
  unfold queryCost
  rw [← cost_identity _ _ _ hz, ← log_pow]
  exact ⟨log_le_log (by positivity) (le_add_of_nonneg_right (by positivity)),
    log_le_log (by positivity) (le_add_of_nonneg_left (by positivity))⟩

theorem overhead_floor (a : ℕ) : log 2 + cutoff * log 3 ≤ overhead a := by
  have h := log_le_log (by norm_num : (0:ℝ) < 3)
    (by linarith [Nat.cast_nonneg (α:=ℝ) a] : (3:ℝ) ≤ 3*((a:ℝ)+1))
  unfold overhead
  linarith only [h,log_two_lt,log_three,mul_lt_mul_of_pos_right cutoff_bounds.2 log_three]

theorem overhead_pos (a : ℕ) : 0 < overhead a :=
  lt_of_lt_of_le (add_pos log_two (mul_pos cutoff_pos log_three)) (overhead_floor a)

theorem width_limit {a w : ℕ} {y : ℝ} (hy : 0 < y) (hy' : y ≤ 1)
    (hc : overhead a + 2*center a w y < target a) : (w:ℝ) < root*a := by
  by_contra! hw
  have low := entropy_bound root_bounds.1 (by linarith [root_bounds.2])
    (by norm_num : (0:ℝ) < 1) hy
  rw [root_entropy,log_one,mul_zero,add_zero] at low
  rw [target_eq] at hc
  unfold center at hc
  linarith only [overhead_pos a,hc,mul_le_mul_of_nonneg_left low (Nat.cast_nonneg a),
    mul_le_mul_of_nonpos_right hw (log_nonpos hy.le hy')]

theorem query_limit {a d h w : ℕ} (m : ℕ) {z : ℝ} (hz : 1 ≤ z) (hd : 2*d ≤ a+1)
    (hw : 2*h ≤ d+w) (width : (w:ℝ) < root*a) :
    (a:ℝ)*log 2 + (cutoff*a-m)*log 3 ≤ overhead a + queryCost a h m z := by
  have ha : (1:ℝ) ≤ a := by
    have pos : 0 < a := Nat.pos_of_ne_zero (fun h0 => by
      rw [h0,Nat.cast_zero,mul_zero] at width
      exact (Nat.cast_nonneg _).not_gt width)
    exact_mod_cast pos
  have hf : (h:ℝ) ≤ mix*(a-1)+1 := by
    have du : 2*(d:ℝ) ≤ a+1 := by exact_mod_cast hd
    have wu : 2*(h:ℝ) ≤ d+w := by exact_mod_cast hw
    unfold mix
    linarith only [du,wu,width,root_bounds.2]
  have zp : 0 < z := by linarith
  have cost := (cost_floor a h m zp).2
  unfold exterior at cost
  have e := entropy_bound (by linarith [mix_bounds.1] : 0 < mix) (by linarith [mix_bounds.2])
    (by norm_num : (0:ℝ) < 3) zp
  rw [cutoff_eq] at e
  linarith only [cost,overhead_floor a,mul_le_mul_of_nonneg_right hf (log_nonneg hz),
    mul_le_mul_of_nonneg_left e (sub_nonneg.mpr ha),
    log_le_log zp (by linarith : z ≤ 3+z)]

theorem ceiling (k m : ℕ) : Guarantees k m (slope k m) := by
  rintro s ⟨a,d,h,w,y,z,_,dk,da,ad,_,_,hw,hy,hy',hz,hc,hs⟩
  have he := query_limit m hz ad hw (width_limit hy hy' hc)
  have floor0 := (cost_floor a h m (by linarith : 0 < z)).1
  rw [target_eq] at hs
  have low : s ≤ γ*a := by
    apply le_of_mul_le_mul_right _ log_two
    linarith only [hs,floor0,overhead_pos a]
  unfold slope
  rw [mul_min_of_nonneg _ _ gamma_bounds.1.le]
  refine le_min (low.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast
    (show a ≤ 2*k by omega)) gamma_bounds.1.le)) ?_
  rcases le_total (a:ℝ) (m/cutoff) with left|right
  · exact low.trans (mul_le_mul_of_nonneg_left left gamma_bounds.1.le)
  have gain : 2*γ*log 2 ≤ cutoff*log 3 := by
    linarith only [mul_lt_mul_of_pos_right gamma_bounds.2 log_two,log_two_lt,log_three,
      mul_lt_mul_of_pos_right cutoff_bounds.1 log_three]
  have cmp := mul_le_mul_of_nonneg_left gain (sub_nonneg.mpr right)
  have den : (m:ℝ)/cutoff * cutoff = m := div_mul_cancel₀ _ cutoff_pos.ne'
  apply le_of_mul_le_mul_right _ log_two
  have hden : (m:ℝ)/cutoff * cutoff *log 3 = m*log 3 := by rw [den]
  linarith only [cmp,hs,he,hden]

end
end FourierEndpoint.WireNetwork.PartialMatch.Envelope
