import WireTailBand

namespace FourierEndpoint.WireNetwork.SupportLift

open PartialMatch LocalBlock Marked

variable {p r n m a i t : ℕ} {K J : Type} [Field K] [DecidableEq K] [Fintype K]
    [Fintype J] [ExpChar K p]

theorem tail_lattice (hp : 1 ≤ p) (hc : Fintype.card K = p^r)
    {Q : Matrix (Bits n) J K} {A : Matrix J (Bits n) K}
    (h : ∀ x y, (Q*A) x y ≠ 0 ↔ ∀ j, y j = 0 ∨ x j = 0)
    (e : Fin m × Fin n ≃ Fin a) (ht : t = 0 ∨ 24 ≤ t)
    (hn : 2*i+99*t = a) (hb : 4*a ≤ 9*i) :
    ((a.choose i:ℝ) * tailWeight (r*(p-1))^(99*t))^2 ≤
      (2*((a:ℝ)+1))^3 * ((entries Q:ℝ) * entries A.transpose)^m := by
  rcases ht with rfl|ht
  · have h0 := paired_weighted_slice hp hc h e (i:=i) (by omega) hb
    rw [show a - 2*i = 0 by omega,pow_zero] at h0
    rw [Nat.mul_zero,pow_zero]
    refine h0.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact le_trans (by norm_num : (4:ℝ) ≤ (2*1)^3) (by gcongr; simp)
  refine (tail_aligned_slice hp hc (masks_pair e h) ht hn hb).trans ?_
  rw [mul_pow _ _ m]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · exact_mod_cast sum_masks_power e i Q
  · exact_mod_cast sum_masks_power e i A.transpose

theorem tail_scale (hp : 1 ≤ p) (hc : Fintype.card K = p^r)
    {Q : Matrix (Bits n) J K} {A : Matrix J (Bits n) K}
    (h : ∀ x y, (Q*A) x y ≠ 0 ↔ ∀ j, y j = 0 ∨ x j = 0)
    (e : Fin m × Fin n ≃ Fin a) (hi : 2*i ≤ a) (hb : 4*a ≤ 9*i)
    {u : ℕ} (hu : 0 < u) :
    (((a.choose i:ℝ) * tailWeight (r*(p-1))^(a-2*i))^2)^(2376*u) ≤
      ((u:ℝ)+1)^((a*2376+1)*3) *
      (((entries Q:ℝ) * entries A.transpose)^m)^(2376*u) := by
  have ecard : m*n = a := by simpa using Fintype.card_congr e
  let c := 2376*u
  let t := 24*(a-2*i)*u
  have ht : t = 0 ∨ 24 ≤ t := by
    unfold t
    rw [mul_assoc]
    omega
  have hd : 99*t = (a-2*i)*c := by unfold c t; ring
  have he : 2*(i*c)+99*t = a*c := by
    rw [hd,← mul_assoc,← add_mul, Nat.add_sub_of_le hi]
  have hw : 4*(a*c) ≤ 9*(i*c) := by
    rw [← mul_assoc 4 a c,← mul_assoc 9 i c]
    exact Nat.mul_le_mul_right c hb
  let f : Fin (m*c) × Fin n ≃ Fin (a*c) :=
    Fintype.equivOfCardEq (by
      simp only [Fintype.card_prod,Fintype.card_fin]
      rw [← ecard]
      ring)
  have raw := tail_lattice hp hc h f ht he hw
  have pc : 2*((↑(a*c):ℝ)+1) ≤ ((u:ℝ)+1)^(a*2376+1) := by
    rw [show a*c=a*2376*u by unfold c; ring]
    simpa only [Nat.cast_add,Nat.cast_one] using OrbitCover.overhead (a*2376) hu
  have ps : (a.choose i:ℝ)^c ≤ ((a*c).choose (i*c):ℝ) := by
    exact_mod_cast choose_amplify a i c
  refine le_trans ?_ (raw.trans ?_)
  · rw [← pow_mul _ 2 (2376*u),mul_comm 2 (2376*u),pow_mul _ (2376*u) 2,
        mul_pow _ _ (2376*u),← pow_mul _ (a-2*i) (2376*u),← hd]
    exact pow_le_pow_left₀ (mul_nonneg (by positivity) (pow_nonneg (tail_pos _).le _))
      (mul_le_mul_of_nonneg_right ps (pow_nonneg (tail_pos _).le _)) _
  rw [pow_mul ((u:ℝ)+1),pow_mul _ m c]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) pc _) (by positivity)

theorem tail_weighted_slice (hp : 1 ≤ p) (hc : Fintype.card K = p^r)
    {Q : Matrix (Bits n) J K} {A : Matrix J (Bits n) K}
    (h : ∀ x y, (Q*A) x y ≠ 0 ↔ ∀ j, y j = 0 ∨ x j = 0)
    (e : Fin m × Fin n ≃ Fin a) (hi : 2*i ≤ a) (hb : 4*a ≤ 9*i) :
    ((a.choose i:ℝ) * tailWeight (r*(p-1))^(a-2*i))^2 ≤
      ((entries Q:ℝ) * entries A.transpose)^m := by
  apply (pow_le_pow_iff_left₀ (sq_nonneg _) (by positivity) (by decide : 2376 ≠ 0)).mp
  apply Marked.remove_polynomial (by positivity) ((a*2376+1)*3)
  intro u hu
  rw [← pow_mul,← pow_mul _ 2376 u]
  exact tail_scale hp hc h e hi hb hu

end FourierEndpoint.WireNetwork.SupportLift
