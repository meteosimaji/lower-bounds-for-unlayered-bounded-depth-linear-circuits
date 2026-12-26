import WireQueryGram

open Finset

namespace FourierEndpoint.WireNetwork.PartialMatch

open Spectral Marked

variable {K J : Type} [Field K] [Fintype J] {a n k t u : ℕ}

theorem sandwich_bound [DecidableEq K] (X Y : Matrix (Bits a) J K)
    (A : Matrix J (Bits a) K) (z : Bits a → K)
    (hx : ∀ x, nnz (X x) ≤ t) (hy : ∀ y, nnz (Y y) ≤ t) :
    Phi K 3 ((X*A) * Matrix.diagonal z * (Y*A).transpose)^3 ≤
      (↑(∑ b, nnz (A.transpose b)^2) : ℝ) * ((2:ℝ)^a*t)^2 := by
  let G := Dense.completeNet (d:=1) (by decide) X
  let F := Dense.completeNet (d:=1) (by decide) Y
  have h := G.sandwich_volume F.reversed (A * Matrix.diagonal z * A.transpose)
  have hw (U : Matrix (Bits a) J K) :
      (Dense.completeNet (d:=1) (by decide) U).wires univ = entries U := by
    simp [Dense.completeNet,Net.wires,Net.inside,Net.bypass,entries]
  unfold G F at h
  rw [Net.reversed_transfer,Net.reversed_wires,hw,hw,Dense.complete_transfer,
    Dense.complete_transfer] at h
  norm_num only [Nat.reduceAdd,Nat.reduceSub,zero_mul,add_zero,Nat.cast_ofNat] at h
  rw [Matrix.transpose_mul]
  simp only [Matrix.mul_assoc] at h ⊢
  refine h.trans (mul_le_mul (Nat.cast_le.mpr ?_)
    (pow_le_pow_left₀ (by positivity) ?_ 2) (by positivity) (by positivity))
  · simpa only [pow_two,Matrix.mul_assoc] using entries_weighted_pair A A z
  · have ex := entries_degree_bound X t hx
    have ey := entries_degree_bound Y t hy
    rw [bits_card] at ex ey
    have hl : (↑(entries X + entries Y) : ℝ) ≤ ↑(2^a*t + 2^a*t : ℕ) :=
      Nat.cast_le.mpr (Nat.add_le_add ex ey)
    push_cast at *
    linarith

theorem four_bound (P : Corner → Matrix (Bits a) (Bits a) K)
    (M : Matrix (Bits a) (Bits a) K) (h : ∑ p, P p = M)
    {B : ℝ} (hb : ∀ p, Phi K 3 (P p)^3 ≤ B) :
    Phi K 3 M ^ 3 ≤ 64 * B := by
  classical
  obtain ⟨p,_,hp⟩ := exists_max_image univ (fun i => Phi K 3 (P i)) univ_nonempty
  have hs : Phi K 3 (∑ i, P i) ≤ ∑ i, Phi K 3 (P i) :=
    price_sum (tensorPrice (canonicalPlane K) (canonicalPlane_laws K) 3 (by decide)) univ P
  rw [h] at hs
  have hq := hs.trans (sum_le_sum hp)
  rw [sum_const,card_univ,show Fintype.card Corner = 4 by decide,nsmul_eq_mul] at hq
  norm_num only [Nat.cast_ofNat] at hq
  refine (pow_le_pow_left₀ (price_nonneg _ _ _) hq 3).trans ?_
  rw [mul_pow]
  norm_num only [show (4:ℝ)^3 = 64 by norm_num]
  exact mul_le_mul_of_nonneg_left (hb p) (by norm_num)

variable [DecidableEq K]

theorem restrict_table {Q : Matrix (Bits n) J K} {A : Matrix J (Query n k) K}
    (hm : Q*A = table n k K) (ht : ∀ x, nnz (Q x) ≤ t) (hu : ∀ q, nnz (A.transpose q) ≤ u)
    (ha : a ≤ n) (hk : k ≤ n) :
    ∃ (L : Matrix (Bits a) J K) (R : Matrix J (Bits a) K),
      (∀ x, nnz (L x) ≤ t) ∧
      (∀ b, nnz (R.transpose b) ≤ 2 ^ allowance n k b * u) ∧
      (∀ x, wt x ≤ k → ∀ b, (L*R) x b = subsetMatrix a K x b) := by
  let e := Fin.castLEEmb ha
  choose f hf hx using fun b => simulate hm hu e hk b
  refine ⟨Matrix.of fun x => Q (embed e x),Matrix.of fun j b => f b j,
    fun x => ht _,fun b => hf b,?_⟩
  intro x hw b
  rw [Matrix.mul_apply]
  exact hx b x hw


theorem bound_of_corners (R : Matrix J (Bits a) K) (ha : a ≤ n) (hk : k ≤ n)
    (hu : ∀ b, nnz (R.transpose b) ≤ 2 ^ allowance n k b * u)
    (X Y : Corner → Matrix (Bits a) J K) (z : Corner → Bits a → K)
    (hx : ∀ p x, nnz (X p x) ≤ t) (hy : ∀ p y, nnz (Y p y) ≤ t)
    (h : Phi K 3 (∑ p, (X p*R) * Matrix.diagonal (z p) * (Y p*R).transpose) =
      ((2:ℝ)^a) ^ exponent 3) :
    (4:ℝ)^(n-k) * (((2:ℝ)^a) ^ exponent 3)^3 ≤
      64 * ((4:ℝ)^(n-k) * 2^a + 5^a) * (u:ℝ)^2 * ((2:ℝ)^a*t)^2 := by
  have f := four_bound _ _ rfl (fun p =>
    sandwich_bound (X p) (Y p) R (z p) (hx p) (hy p))
  rw [h] at f
  have hq : (4:ℝ)^(n-k) * ↑(∑ b, nnz (R.transpose b)^2) ≤
      ((4:ℝ)^(n-k) * 2^a + 5^a) * (u:ℝ)^2 := by
    exact_mod_cast moment_bound R ha hk hu
  refine (mul_le_mul_of_nonneg_left f (show 0 ≤ (4:ℝ)^(n-k) by positivity)).trans ?_
  convert mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq (by norm_num :
    (0:ℝ) ≤ 64)) (sq_nonneg ((2:ℝ)^a*t)) using 1 <;> ring

theorem mask_bound (h2 : (2:K) ≠ 0) {Q : Matrix (Bits n) J K} {A : Matrix J (Query n k) K}
    (hm : Q*A = table n k K) (ht : ∀ x, nnz (Q x) ≤ t) (hu : ∀ q, nnz (A.transpose q) ≤ u)
    (ha : a ≤ n) (hk : k ≤ n) (h : a ≤ 2*k) :
    (4:ℝ)^(n-k) * (((2:ℝ)^a) ^ exponent 3)^3 ≤
      64 * ((4:ℝ)^(n-k) * 2^a + 5^a) * (u:ℝ)^2 * ((2:ℝ)^a*t)^2 := by
  obtain ⟨L,R,hl,hr,hs⟩ := restrict_table hm ht hu ha hk
  apply bound_of_corners R ha hk hr (leftRows k L) (rightRows k L) (fun _ => subsetWeight a K)
  · exact fun p x => (shifted_nnz ..).trans (hl _)
  · exact fun p y => (shifted_nnz ..).trans (hl _)
  · change Phi K 3 (∑ p, patch k L R p) = _
    rw [patch_sum L R h hs, Phi_walsh h2 a _ (by decide),Nat.cast_pow,Nat.cast_ofNat]

end FourierEndpoint.WireNetwork.PartialMatch
