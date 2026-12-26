import WireTailCeiling

namespace FourierEndpoint.WireNetwork.PartialMatch.Envelope

open Real
noncomputable section

def reserve (n : ℕ) : ℝ := log (3*((n:ℝ)+1)) / (-log smallTilt)

def capacity (k m : ℕ) : ℝ := min ((k:ℝ)/2) (((m:ℝ)-reserve (k+m)-1)/(4*cutoff))

def units (k m : ℕ) : ℕ := ⌊capacity k m⌋₊

def loss (n : ℕ) : ℝ := (overhead n + log 2)/(2*log 2)

def achieved (k m : ℕ) : ℝ := γ*(4*units k m : ℕ) - loss (k+m)

def HasRoom (k m : ℕ) : Prop :=
  reserve (k+m) ≤ (4*mix-1)*units k m

theorem small_log : 0 < -log smallTilt := neg_pos.mpr (log_neg small_bounds.1 small_bounds.2)

theorem reserve_pos (n : ℕ) : 0 < reserve n :=
  div_pos (log_pos (by linarith [Nat.cast_nonneg (α:=ℝ) n])) small_log

theorem overhead_mono {a n : ℕ} (ha : a ≤ n) : overhead a ≤ overhead n := by
  unfold overhead
  exact mul_le_mul_of_nonneg_left (log_le_log (by positivity) (by gcongr)) (by norm_num)

theorem center_small {a n w : ℕ} (ha : a ≤ n) (hw : (w:ℝ) ≤ root*a-2*reserve n) :
    overhead a + 2*center a w smallTilt < target a := by
  have e : reserve n * (-log smallTilt) = log (3*((n:ℝ)+1)) :=
    div_mul_cancel₀ _ small_log.ne'
  have top := overhead_mono ha
  have pos := overhead_pos n
  rw [target_eq]
  unfold overhead at top pos
  unfold center overhead
  have hs : (a:ℝ)*(log (1+smallTilt) - root * log smallTilt) =
      a*((γ+1/2)*log 2) := by rw [small_eq]
  linarith only [top,pos,e,hs,mul_le_mul_of_nonneg_right hw small_log.le]

theorem exterior_small {a n m h : ℕ}
    (hm : cutoff*a+reserve n+1 ≤ m) (hh : mix*a-reserve n ≤ (h:ℝ)+1) :
    queryCost a h m largeTilt ≤ log 2 + a*log 2 := by
  have hl : 0 < largeTilt := by linarith [large_bounds.1]
  have hs : (a:ℝ)*(log (3+largeTilt) - mix * log largeTilt) =
      a*(log 2 + cutoff * log 3) := by rw [large_eq]
  have top : exterior a h m largeTilt ≤ a*log 2 := by
    have hc := mul_le_mul_of_nonneg_left (log_le_log hl large_bounds.2.le)
      (by linarith [reserve_pos n] : 0 ≤ reserve n+1)
    unfold exterior
    linarith only [hs,hc,mul_le_mul_of_nonneg_right hh (log_pos large_bounds.1).le,
      mul_le_mul_of_nonneg_right hm log_three.le]
  rw [← cost_identity _ _ _ hl, ← log_pow] at top
  have u := (log_le_log_iff (by positivity) (by positivity)).mp top
  unfold queryCost
  rw [← log_pow, ← log_mul (by norm_num) (by positivity), two_mul]
  exact log_le_log (by positivity) (add_le_add le_rfl u)

theorem units_limits {k m : ℕ} (hr : HasRoom k m) :
    2 * units k m ≤ k ∧ cutoff * ((4*units k m:ℕ):ℝ) + reserve (k+m) + 1 ≤ m ∧
    4 * units k m ≤ k+m := by
  have ht : 0 < units k m := Nat.pos_of_ne_zero (fun no => by
    unfold HasRoom at hr
    rw [no,Nat.cast_zero,mul_zero] at hr
    exact (reserve_pos _).not_ge hr)
  have hu : (units k m:ℝ) ≤ capacity k m := Nat.floor_le (by
    exact (by norm_num : (0:ℝ) ≤ 1).trans (Nat.floor_pos.mp ht))
  have hk : 2*(units k m:ℝ) ≤ k := by linarith [(le_min_iff.mp hu).1]
  have hm := (le_div_iff₀ (by linarith [cutoff_pos] : 0 < 4*cutoff)).mp
    (le_min_iff.mp hu).2
  have lo : 2*(units k m:ℝ) ≤ m := by
    linarith only [hm,reserve_pos (k+m),
      mul_lt_mul_of_pos_right cutoff_bounds.1 (by exact_mod_cast ht : (0:ℝ) < units k m)]
  refine ⟨by exact_mod_cast hk,?_,by exact_mod_cast (show 4*(units k m:ℝ) ≤ k+m by linarith)⟩
  push_cast
  linarith

theorem attain {k m : ℕ} (hr : HasRoom k m) : Certified k m (achieved k m) := by
  let t := units k m
  let a := 4*t
  let h := ⌊mix*a-reserve (k+m)⌋₊
  have h1 : (t:ℝ) ≤ mix*a-reserve (k+m) := by
    unfold HasRoom at hr
    unfold a
    push_cast
    unfold t
    linarith only [hr]
  have h2 : (h:ℝ) ≤ mix*a-reserve (k+m) := Nat.floor_le ((by positivity : (0:ℝ) ≤ t).trans h1)
  have h3 : t ≤ h := Nat.le_floor h1
  have hm : mix*a ≤ (2*t:ℕ) := by
    have h0 := mul_le_mul_of_nonneg_right mix_bounds.2.le (Nat.cast_nonneg a)
    unfold a at *
    push_cast at *
    linarith only [h0]
  have h4 : h ≤ 2*t := by
    exact_mod_cast (show (h:ℝ) ≤ (2*t:ℕ) by linarith only [h2,hm,reserve_pos (k+m)])
  obtain ⟨hk,hw,ha⟩ := units_limits hr
  change 2*t ≤ k at hk
  change a ≤ k+m at ha
  refine ⟨a,2*t,h,2*h-2*t,smallTilt,largeTilt,ha,hk,by unfold a;omega,by unfold a;omega,
    h4,by omega,by omega,small_bounds.1,small_bounds.2.le,large_bounds.1.le,?_,?_⟩
  · apply center_small ha
    rw [Nat.cast_sub (by omega)]
    unfold mix at h2
    unfold a at h2 ⊢
    push_cast at h2 ⊢
    linarith only [h2]
  · have top := exterior_small (a:=a) (h:=h) hw (Nat.lt_floor_add_one _).le
    have eq : loss (k+m) * (2*log 2) = overhead (k+m) + log 2 :=
      div_mul_cancel₀ _ (mul_pos (by norm_num) log_two).ne'
    change 2*(γ*(a:ℝ)-loss (k+m))*log 2 ≤ _
    rw [target_eq]
    linarith only [top,eq,overhead_mono ha]

end
end FourierEndpoint.WireNetwork.PartialMatch.Envelope
