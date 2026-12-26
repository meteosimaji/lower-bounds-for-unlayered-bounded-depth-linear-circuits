import WireFormalBlock

open Finset

namespace FourierEndpoint.WireNetwork.Marked

universe u

variable {K I O : Type} [Field K] {d : ℕ} {A : Type u} [Fintype A]

noncomputable def monomial (K : Type) [Field K] (t : Tag d) : TagField K d :=
  if ∀ h, 0 < t h then tagChar K t else 0

theorem monomial_mul (t s : Tag d) :
    monomial K (t*s) = monomial K t * monomial K s := by
  have he : (∀ h, 0 < (t*s) h) ↔ (∀ h, 0 < t h) ∧ (∀ h, 0 < s h) := by
    simp only [Pi.mul_apply]
    exact ⟨fun h => ⟨fun i => Nat.pos_of_mul_pos_right (h i),
      fun i => Nat.pos_of_mul_pos_left (h i)⟩,fun h i => Nat.mul_pos (h.1 i) (h.2 i)⟩
  unfold monomial
  rw [if_congr he rfl rfl]
  by_cases ht : ∀ h, 0 < t h
  · by_cases hs : ∀ h, 0 < s h
    · simp [ht,hs,tagChar_mul K ht hs]
    simp [hs]
  simp [ht]

theorem formalBlock_sum {w : A → Tag d} (F : A → Matrix O I K)
    {T : Finset (Tag d)} (hw : ∀ a, w a ∈ T) (pos : ∀ a h, 0 < w a h)
    (h : Fin (d-1)) (j : ℕ) (o : O) (i : I) :
    formalBlock w F h j o i =
      ∑ t ∈ T, piece w F t o i • (if t h = j then monomial K t else 0) := by
  rw [formalBlock_eq F hw]
  apply sum_congr rfl
  intro t _
  by_cases ht : ∃ a, w a = t
  · obtain ⟨a,rfl⟩ := ht
    simp [monomial,pos a,smul_ite]
  push Not at ht
  simp [piece,ht]

variable {J L R : Type*} [Fintype J] [Fintype L] [Fintype R]

private theorem sum_single_tag (T : Finset (Tag d)) (s : Tag d) (hs : s ∈ T)
    (f : Tag d → TagField K d) (M : Matrix O I K) (o : O) (i : I) :
    (∑ t ∈ T, (if s = t then M else 0) o i • f t) = M o i • f s := by
  simpa [hs] using sum_eq_single_of_mem s hs
    (f:=fun t => (if s = t then M else 0) o i • f t)
    (fun t _ ht => by simp [Ne.symm ht])

theorem formalBlock_resolution {w : A → Tag d} {F : A → Matrix O I K}
    (pos : ∀ a h, 0 < w a h) (h : Fin (d-1)) (g : J → ℕ)
    (u : J → L → Tag d) (v : J → R → Tag d)
    (x : J → L → O → K) (y : J → R → I → K)
    (eg : ∀ j l r, (u j l * v j r) h = g j)
    (res : ∀ t, piece w F t = ∑ j, ∑ l, ∑ r, if u j l * v j r = t then
      Matrix.vecMulVec (x j l) (y j r) else 0) (k : ℕ) :
    formalBlock w F h k = ∑ j, if g j = k then
      Matrix.vecMulVec (fun o => ∑ l, x j l o • monomial K (u j l))
        (fun i => ∑ r, y j r i • monomial K (v j r)) else 0 := by
  let T := (univ.image w) ∪
    (univ.image fun p : J × L × R => u p.1 p.2.1 * v p.1 p.2.2)
  have hw (a : A) : w a ∈ T := mem_union.mpr (.inl (mem_image_of_mem _ (mem_univ a)))
  have hs (j : J) (l : L) (r : R) : u j l * v j r ∈ T :=
    mem_union.mpr (.inr (mem_image.mpr ⟨(j,l,r),mem_univ _,rfl⟩))
  ext o i
  rw [formalBlock_sum F hw pos]
  simp only [res, Matrix.sum_apply, sum_smul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  by_cases eq : g j = k
  · rw [ite_eq_left eq, Matrix.vecMulVec_apply,sum_mul_sum,sum_comm]
    apply sum_congr rfl
    intro l _
    rw [sum_comm]
    apply sum_congr rfl
    intro r _
    rw [sum_single_tag T _ (hs j l r),eg,ite_eq_left eq, Matrix.vecMulVec_apply,
      monomial_mul,mul_smul,mul_smul_comm,smul_mul_assoc,smul_comm (x j l o)]
  rw [ite_eq_right eq, Matrix.zero_apply,sum_comm]
  apply sum_eq_zero
  intro l _
  rw [sum_comm]
  apply sum_eq_zero
  intro r _
  rw [sum_single_tag T _ (hs j l r),eg,ite_eq_right eq,smul_zero]

theorem Resolves.formal_bound [Fintype I] {w : A → Tag d} {F : A → Matrix O I K}
    {h : Fin (d-1)} {c : ℕ} (hc : Resolves w F h c) (pos : ∀ a k, 0 < w a k) :
    formalCost w F h ≤ c := by
  obtain ⟨J,L,R,_,_,_,g,u,v,x,y,hg,eg,res⟩ := hc
  refine le_trans ?_ hg
  calc
    _ ≤ ∑ k ∈ degrees w h, ∑ j, if g j = k then g j else 0 := by
      apply sum_le_sum
      intro k _
      rw [formalBlock_resolution pos h g u v x y eg res]
      refine (Nat.mul_le_mul_right _ (rank_sum _ _)).trans ?_
      rw [sum_mul]
      apply sum_le_sum
      intro j _
      split
      · next he =>
          rw [he]
          simpa using Nat.mul_le_mul_right k
            (Matrix.rank_vecMulVec_le (fun o => ∑ l, x j l o • monomial K (u j l))
              (fun i => ∑ r, y j r i • monomial K (v j r)))
      simp
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro j _
      rw [sum_ite_eq]
      split <;> omega

end FourierEndpoint.WireNetwork.Marked
