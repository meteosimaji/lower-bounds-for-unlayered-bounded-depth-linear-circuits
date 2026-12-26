import WireLocalOrbit

open Finset

namespace FourierEndpoint.WireNetwork.OrbitCover

open LocalBlock

variable {G X Y J K : Type} [Group G] [Fintype G] [Fintype X] [Fintype Y]
    [Fintype J] [Field K] [DecidableEq K] {s t : ℕ}

theorem samples (bad : X → G → ℕ)
    (h : ∀ x, ∑ g, bad x g ≤ Fintype.card G) (hs : Fintype.card X < 2^s) :
    ∃ f : Fin s → G, ∀ x, ∃ i, bad x (f i) < 2 := by
  have hx (x : X) : (∑ f : Fin s → G, ∏ i, bad x (f i)) ≤ Fintype.card (Fin s → G) := by
    rw [← Fintype.prod_sum (κ:=fun _ : Fin s => G) (fun _ y => bad x y),prod_const,
      card_univ,Fintype.card_fin,Fintype.card_fun,Fintype.card_fin]
    exact Nat.pow_le_pow_left (h x) _
  have b := sum_le_sum (s:=univ) (fun x _ => hx x)
  rw [sum_comm,sum_const,card_univ,smul_eq_mul] at b
  by_contra! hn
  have lo (f : Fin s → G) : 2^s ≤ ∑ x, ∏ i, bad x (f i) := by
    obtain ⟨x,hx'⟩ := hn f
    refine le_trans ?_ (single_le_sum (f:=fun x => ∏ i, bad x (f i))
      (fun _ _ => Nat.zero_le _) (mem_univ x))
    simpa only [prod_const,card_univ,Fintype.card_fin] using
      prod_le_prod (s:=univ) (fun i _ => hx' i)
  have hl := sum_le_sum (s:=univ) (fun f _ => lo f)
  rw [sum_const,card_univ,smul_eq_mul,mul_comm] at hl
  exact (Nat.mul_lt_mul_of_pos_right hs Fintype.card_pos).not_ge (hl.trans b)

theorem cheap (act : Orbit G X) (c : X → ℕ) (hs : Fintype.card X < 2^s) :
    ∃ (f : Fin s → G) (pick : X → Fin s), ∀ x,
      Fintype.card X * c (act.perm (f (pick x)) x) ≤ 2 * ∑ u, c u := by
  let b (x : X) (g : G) := if Fintype.card X * c (act.perm g x) ≤ 2 * ∑ u, c u
    then 0 else 2
  have h (x : X) : ∑ g, b x g ≤ Fintype.card G := by
    have eq : Fintype.card X * ∑ g, c (act.perm g x) = Fintype.card G * ∑ u, c u := by
      exact_mod_cast act.sum (fun y => (c y:ℝ)) x
    by_cases pos : 0 < ∑ u, c u
    · apply Nat.le_of_mul_le_mul_right _ pos
      rw [← eq,sum_mul,mul_sum]
      apply sum_le_sum
      intro g _
      unfold b
      split
      · simp
      · omega
    · have no (y : X) : c y = 0 := by
        have hle := single_le_sum (f:=c) (fun _ _ => Nat.zero_le _) (mem_univ y)
        omega
      simp [b,no]
  obtain ⟨f,hf⟩ := samples b h hs
  choose pick hp using hf
  refine ⟨f,pick,fun x => ?_⟩
  have hx := hp x
  unfold b at hx
  split at hx <;> omega

theorem nnz_blocks (v : (Fin s × J) → K) :
    nnz v = ∑ i, nnz (fun j => v (i,j)) := by
  simp only [nnz,nz,card_filter,Fintype.sum_prod_type]

omit [Fintype Y] in
theorem repair (U : Orbit G X) (V : Orbit G Y) (filt : K →* K) (P : Matrix X Y K)
    (act : ∀ g x y, P (U.perm g x) (V.perm g y) = P x y)
    (Q : Matrix X J K) (A : Matrix J Y K)
    (h : ∀ x y, filt ((Q*A) x y) = P x y) (hs : Fintype.card X < 2^s) :
    ∃ (L : Matrix X (Fin s × J) K) (R : Matrix (Fin s × J) Y K) (f : Fin s → G),
      (∀ x y, filt ((L*R) x y) = P x y) ∧
      (∀ x, Fintype.card X * nnz (L x) ≤ 2 * ∑ z, nnz (Q z)) ∧
      (∀ y, nnz (R.transpose y) = ∑ i, nnz (A.transpose (V.perm (f i) y))) := by
  obtain ⟨f,pick,hf⟩ := cheap U (fun x => nnz (Q x)) hs
  let L : Matrix X (Fin s × J) K :=
    Matrix.of fun x ij => if pick x = ij.1 then Q (U.perm (f ij.1) x) ij.2 else 0
  let R : Matrix (Fin s × J) Y K :=
    Matrix.of fun ij y => A ij.2 (V.perm (f ij.1) y)
  refine ⟨L,R,f,?_,?_,fun y => nnz_blocks (R.transpose y)⟩
  · intro x y
    have he : (L*R) x y = (Q*A) (U.perm (f (pick x)) x) (V.perm (f (pick x)) y) := by
      simp only [Matrix.mul_apply,Fintype.sum_prod_type,L,R,Matrix.of_apply,
        ite_mul,zero_mul,← ite_sum_zero,Fintype.sum_ite_eq]
    rw [he,h,act]
  · intro x
    have hrow (i : Fin s) : nnz (fun j => L x (i,j)) =
        if pick x = i then nnz (Q (U.perm (f i) x)) else 0 := by
      by_cases eq : pick x = i
      · simp only [L,Matrix.of_apply,eq,ite_true]
      · simp [L,eq,nnz,nz]
    rw [nnz_blocks]
    simp_rw [hrow]
    rw [Fintype.sum_ite_eq]
    exact hf x

theorem repair_both (U : Orbit G X) (V : Orbit G Y) (filt : K →* K) (P : Matrix X Y K)
    (act : ∀ g x y, P (U.perm g x) (V.perm g y) = P x y)
    (Q : Matrix X J K) (A : Matrix J Y K)
    (h : ∀ x y, filt ((Q*A) x y) = P x y) (hs : Fintype.card X < 2^s)
    (ht : Fintype.card Y < 2^t) :
    ∃ (L : Matrix X (Fin t × Fin s × J) K) (R : Matrix (Fin t × Fin s × J) Y K),
      (∀ x y, filt ((L*R) x y) = P x y) ∧
      (∀ x, Fintype.card X * nnz (L x) ≤ 2 * t * ∑ z, nnz (Q z)) ∧
      (∀ y, Fintype.card Y * nnz (R.transpose y) ≤ 2 * s * ∑ z, nnz (A.transpose z)) := by
  obtain ⟨B,C,f,hb,hl,hr⟩ := repair U V filt P act Q A h hs
  have rev (y x) : filt ((C.transpose * B.transpose) y x) = P x y := by
    rw [← Matrix.transpose_mul,Matrix.transpose_apply,hb]
  obtain ⟨D,E,g,hd,hl',hr'⟩ :=
    repair V U filt P.transpose (fun p y x => act p x y) C.transpose B.transpose rev ht
  refine ⟨E.transpose,D.transpose,?_,?_,?_⟩
  · intro x y
    rw [← Matrix.transpose_mul,Matrix.transpose_apply,hd,Matrix.transpose_apply]
  · intro x
    rw [hr',Matrix.transpose_transpose,mul_sum]
    have he := sum_le_sum (s:=univ) (fun i _ => hl (U.perm (g i) x))
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_left_comm,← mul_assoc] at he
    exact he
  · intro y
    rw [Matrix.transpose_transpose]
    refine (hl' y).trans_eq ?_
    simp_rw [hr]
    rw [sum_comm]
    have he (i : Fin s) : ∑ z, nnz (A.transpose (V.perm (f i) z)) = ∑ z, nnz (A.transpose z) :=
      Equiv.sum_comp (V.perm (f i)) (fun z => nnz (A.transpose z))
    simp_rw [he]
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_assoc]

end FourierEndpoint.WireNetwork.OrbitCover
