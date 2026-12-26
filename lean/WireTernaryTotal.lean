import WireTernaryWeight
import WireLocalTree
import WireSupportTotal

open Finset

namespace FourierEndpoint.WireNetwork.SupportLift

open PartialMatch LocalBlock Marked

variable {p r n m a i : ℕ} {K J : Type} [Field K] [DecidableEq K] [Fintype K]
    [Fintype J] [ExpChar K p]

theorem paired_slice (hp : 1 ≤ p) (hc : Fintype.card K = p^r)
    {Q : Matrix (Slice n i) J K} {A : Matrix J (Slice n i) K}
    (h : ∀ x y, (Q*A) x y ≠ 0 ↔ Avoids x y) (hi : 2*i ≤ n) (hb : 4*n ≤ 9*i) :
    ((n.choose i:ℝ) * ternaryWeight (r*(p-1)) ^ (n-2*i))^2 ≤
      4 * ((entries Q:ℝ) * entries A.transpose) := by
  let d := n-2*i
  have hd : 4*d ≤ i := by unfold d; omega
  obtain ⟨a,ha,h1,h2⟩ := mask_length d
  have hb := paired_support_rate hp hc (m:=d) (k:=i-d) (a:=a)
    (by unfold d; omega : 2*i+d = n) (show i-d+d=i by omega) (by omega)
    (by omega) (by omega) h
  rw [show i-(i-d) = d by omega] at hb
  have ht := transfer_power (mul_nonneg (mean_nonneg Q) (mean_nonneg A.transpose))
    (length_pos hc) h1 h2 hb
  have cc : Fintype.card (Slice n i) = n.choose i := by simp [Slice]
  have hp' : (0:ℝ) < n.choose i := by exact_mod_cast Nat.choose_pos (show i ≤ n by omega)
  rw [mean,mean,cc,div_mul_div_comm, ← sq,← mul_div_assoc,le_div_iff₀ (by positivity)] at ht
  rw [mul_pow,mul_comm]
  exact ht

theorem paired_weighted_slice (hp : 1 ≤ p) (hc : Fintype.card K = p^r)
    {Q : Matrix (Bits n) J K} {A : Matrix J (Bits n) K}
    (h : ∀ x y, (Q*A) x y ≠ 0 ↔ ∀ t, y t = 0 ∨ x t = 0)
    (e : Fin m × Fin n ≃ Fin a) (hi : 2*i ≤ a) (hi' : 4*a ≤ 9*i) :
    ((a.choose i:ℝ) * ternaryWeight (r*(p-1))^(a-2*i))^2 ≤
      4 * ((entries Q:ℝ) * entries A.transpose)^m := by
  refine (paired_slice hp hc (masks_pair e h) hi hi').trans ?_
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · exact_mod_cast sum_masks_power e i Q
  · exact_mod_cast sum_masks_power e i A.transpose

theorem paired_peak (hp : 1 ≤ p) (hc : Fintype.card K = p^r)
    {Q : Matrix (Bits n) J K} {A : Matrix J (Bits n) K}
    (h : ∀ x y, (Q*A) x y ≠ 0 ↔ ∀ t, y t = 0 ∨ x t = 0) (hm : 0 < m) :
    (((ternaryWeight (r*(p-1)) + (ternaryWeight (r*(p-1)))⁻¹)^n)^2)^(18*m) ≤
      ((m:ℝ)+1)^((18*n+1)*2) * ((entries Q:ℝ) * entries A.transpose)^(18*m) := by
  obtain ⟨hx,hx'⟩ := ternary_bounds (length_pos hc)
  obtain ⟨i,hi,hi',hb⟩ := peak_window hx (9*(n*m)) (8*(n*m)) (by
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hx'
      (by positivity : (0:ℝ) ≤ 8*((n:ℝ)*m))])
  rw [show 2*(9*(n*m)) = 18*(n*m) by ring] at hb
  let e : Fin (18*m) × Fin n ≃ Fin (18*(n*m)) :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_prod,Fintype.card_fin]; ring)
  have hw := paired_weighted_slice hp hc h e (i:=i) (by omega) (by omega)
  have he : 2 * (↑(18*(n*m)+1:ℕ):ℝ) ≤ ((m:ℝ)+1)^(18*n+1) := by
    rw [← mul_assoc]
    exact OrbitCover.overhead _ hm
  have hp' := ternary_pos (r*(p-1))
  rw [← pow_mul,← pow_mul,show n*(2*(18*m)) = 18*(n*m)*2 by ring,
    pow_mul _ (18*(n*m)) 2]
  refine (pow_le_pow_left₀ (by positivity) hb 2).trans ?_
  rw [mul_pow, pow_mul ((m:ℝ)+1)]
  refine (mul_le_mul_of_nonneg_left hw (by positivity)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) he 2) (by positivity))
  ring

theorem paired_product (hp : 1 ≤ p) (hc : Fintype.card K = p^r)
    {Q : Matrix (Bits n) J K} {A : Matrix J (Bits n) K}
    (h : ∀ x y, (Q*A) x y ≠ 0 ↔ ∀ t, y t = 0 ∨ x t = 0) :
    ((ternaryWeight (r*(p-1)) + (ternaryWeight (r*(p-1)))⁻¹)^n)^2 ≤
      (entries Q:ℝ) * entries A.transpose := by
  apply (pow_le_pow_iff_left₀ (sq_nonneg _) (by positivity) (by decide : 18 ≠ 0)).mp
  apply Marked.remove_polynomial (by positivity) ((18*n+1)*2)
  intro m hm
  rw [← pow_mul,← pow_mul _ 18 m]
  exact paired_peak hp hc h hm

theorem paired_total (hp : 1 ≤ p) (hc : Fintype.card K = p^r)
    {Q : Matrix (Bits n) J K} {A : Matrix J (Bits n) K}
    (h : ∀ x y, (Q*A) x y ≠ 0 ↔ ∀ t, y t = 0 ∨ x t = 0) :
    2 * (ternaryWeight (r*(p-1)) + (ternaryWeight (r*(p-1)))⁻¹)^n ≤
      (entries Q:ℝ) + entries A.transpose := by
  have he := paired_product hp hc h
  have hx := ternary_pos (r*(p-1))
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp
  nlinarith only [he,sq_nonneg ((entries Q:ℝ) - entries A.transpose)]

end FourierEndpoint.WireNetwork.SupportLift
