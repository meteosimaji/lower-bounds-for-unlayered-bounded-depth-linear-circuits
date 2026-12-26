import WireTailSlice

namespace FourierEndpoint.WireNetwork.PartialMatch.Envelope

open Real Marked
open SupportLift (weighted_slice length_pos peak_window)
noncomputable section

def tilt (l : ℕ) : ℝ := (2:ℝ)^(γ / (2*cutoff*l))

theorem tilt_pos (l : ℕ) : 0 < tilt l := by
  unfold tilt
  positivity

theorem tilt_bounds {l : ℕ} (hl : 0 < l) :
    1 < tilt l ∧ tilt l ^ 2 ≤ 5/4 := by
  have hl' : 1 ≤ (l:ℝ) := by exact_mod_cast hl
  have hp := cutoff_pos
  unfold tilt
  constructor
  · exact Real.one_lt_rpow (by norm_num) (div_pos gamma_bounds.1 (by positivity))
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 4 ≠ 0)).mp
  apply le_trans _ (show (2:ℝ) ≤ (5/4:ℝ)^4 by norm_num)
  rw [← Real.rpow_mul_natCast (by norm_num), ← Real.rpow_mul_natCast (by norm_num)]
  conv_rhs => rw [← Real.rpow_one (2:ℝ)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right cutoff_bounds.1.le (by positivity : (0:ℝ) ≤ l),
    gamma_bounds.2,hl']

theorem tilt_base {l : ℕ} (hl : 0 < l) : 2 < tilt l + (tilt l)⁻¹ := by
  have hp := tilt_pos l
  apply lt_of_mul_lt_mul_right _ hp.le
  rw [add_mul,inv_mul_cancel₀ hp.ne']
  nlinarith only [sq_pos_of_pos (sub_pos.mpr (tilt_bounds hl).1)]

theorem charge {b d l : ℕ} {C : ℝ} (hd : 0 < d) (hb : d ≤ b) (hl : 0 < l)
    (hc : 0 ≤ C) (rate : slope b d ≤ l * logb 2 C) : (tilt l ^ d)^2 ≤ C := by
  have upper : (d:ℝ)/cutoff ≤ 2*b := by
    rw [div_le_iff₀ cutoff_pos]
    linarith only [show (d:ℝ) ≤ b by exact_mod_cast hb,
      mul_le_mul_of_nonneg_left cutoff_bounds.1.le (Nat.cast_nonneg b)]
  rw [slope,min_eq_right upper] at rate
  have cp : 0 < C := hc.lt_of_ne (by
    intro no
    rw [← no,logb_zero,mul_zero] at rate
    exact rate.not_gt (mul_pos gamma_bounds.1 (div_pos (by positivity) cutoff_pos)))
  rw [tilt,← rpow_mul_natCast (by norm_num),← rpow_mul_natCast (by norm_num)]
  apply (le_logb_iff_rpow_le (by norm_num) cp).mp
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < l)
  apply le_trans _ rate
  apply le_of_eq
  have hp := cutoff_pos
  push_cast
  field_simp

variable {K J : Type} [Field K] [Fintype K] [DecidableEq K] [Fintype J]
    {n i a m r p : ℕ} [ExpChar K p]

theorem tilted_slice (hp : 1 ≤ p) (hc : Fintype.card K = p^r)
    {Q : Matrix (Bits n) J K} {A : Matrix J (Bits n) K}
    (h : ∀ x y, (Q*A) x y ≠ 0 ↔ ∀ j, y j = 0 ∨ x j = 0)
    (e : Fin m × Fin n ≃ Fin a) (hi : 2*i ≤ a) (hb : 4*a ≤ 9*i) :
    ((a.choose i:ℝ) * tilt (r*(p-1))^(a-2*i))^2 ≤
      ((entries Q:ℝ) * entries A.transpose)^m := by
  rcases hi.eq_or_lt with he|he
  · have bd := weighted_slice hp hc h e (i:=i) hi (by omega)
    rw [show a-2*i=0 by omega,pow_zero] at bd ⊢
    exact bd
  have rate := slice_rate hp hc h e (i:=i) (d:=a-2*i) (b:=i-(a-2*i))
    (by omega) (by omega) (by omega) (by omega)
  have w := charge (by omega) (by omega) (length_pos hc) (by positivity) rate
  have vp : (0:ℝ) < a.choose i := by exact_mod_cast Nat.choose_pos (show i ≤ a by omega)
  rw [le_div_iff₀ (by positivity)] at w
  rw [mul_pow,mul_comm]
  exact w

theorem assemble {n : ℕ} {z C : ℝ} (hz : 1 < z) (hz' : z^2 ≤ 5/4) (hc : 0 ≤ C)
    (slice : ∀ m i : ℕ, 2*i ≤ m*n → 4*(m*n) ≤ 9*i →
      (((m*n).choose i:ℝ) * z^(m*n-2*i))^2 ≤ C^m) :
    ((z+z⁻¹)^n)^2 ≤ C := by
  apply (pow_le_pow_iff_left₀ (sq_nonneg _) hc (by decide : 18 ≠ 0)).mp
  apply Marked.remove_polynomial (by positivity) ((18*n+1)*2)
  intro m hm
  rw [← pow_mul,← pow_mul _ 18 m]
  obtain ⟨i,hi,hi',hb⟩ := peak_window hz (9*(n*m)) (8*(n*m)) (by
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hz' (by positivity : (0:ℝ) ≤ 8*((n:ℝ)*m))])
  have hw := slice (18*m) i (by nlinarith) (by nlinarith)
  rw [show 18*m*n = 18*(n*m) by ring] at hw
  rw [show 2*(9*(n*m)) = 18*(n*m) by ring] at hb
  have he : (↑(18*(n*m)+1:ℕ):ℝ) ≤ ((m:ℝ)+1)^(18*n+1) := by
    rw [← mul_assoc]
    exact le_trans (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 2))
      (OrbitCover.overhead _ hm)
  have zp : 0 < z := by linarith
  rw [← pow_mul,← pow_mul,show n*(2*(18*m)) = 18*(n*m)*2 by ring,pow_mul _ (18*(n*m)) 2]
  refine (pow_le_pow_left₀ (by positivity) hb 2).trans ?_
  rw [mul_pow,pow_mul ((m:ℝ)+1)]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) he _) hw (sq_nonneg _) (by positivity)

theorem product (hp : 1 ≤ p) (hc : Fintype.card K = p^r)
    {Q : Matrix (Bits n) J K} {A : Matrix J (Bits n) K}
    (h : ∀ x y, (Q*A) x y ≠ 0 ↔ ∀ t, y t = 0 ∨ x t = 0) :
    ((tilt (r*(p-1)) + (tilt (r*(p-1)))⁻¹)^n)^2 ≤
      (entries Q:ℝ) * entries A.transpose := by
  obtain ⟨hz,hz'⟩ := tilt_bounds (length_pos hc)
  refine assemble hz hz' (by positivity) ?_
  intro m i hi hb
  let e : Fin m × Fin n ≃ Fin (m*n) :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_prod,Fintype.card_fin])
  exact tilted_slice hp hc h e hi hb

theorem total (hp : 1 ≤ p) (hc : Fintype.card K = p^r)
    {Q : Matrix (Bits n) J K} {A : Matrix J (Bits n) K}
    (h : ∀ x y, (Q*A) x y ≠ 0 ↔ ∀ t, y t = 0 ∨ x t = 0) :
    2 * (tilt (r*(p-1)) + (tilt (r*(p-1)))⁻¹)^n ≤
      (entries Q:ℝ) + entries A.transpose := by
  have he := product hp hc h
  have hz := tilt_pos (r*(p-1))
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp
  nlinarith only [he,sq_nonneg ((entries Q:ℝ) - entries A.transpose)]

end
end FourierEndpoint.WireNetwork.PartialMatch.Envelope
