import WireLocalEmbed
import Mathlib.Logic.Equiv.Fintype

open Finset

namespace FourierEndpoint.WireNetwork.LocalBlock

structure Orbit (G X : Type) [Group G] where
  perm : G → Equiv.Perm X
  comp : ∀ p q x, perm (p*q) x = perm p (perm q x)
  moves : ∀ x y, ∃ g, perm g x = y

theorem Orbit.sum {G X : Type} [Group G] [Fintype G] [Fintype X] (A : Orbit G X)
    (f : X → ℝ) (x : X) :
    (Fintype.card X : ℝ) * ∑ g, f (A.perm g x) =
      (Fintype.card G : ℝ) * ∑ y, f y := by
  have same (y : X) : (∑ g, f (A.perm g y)) = ∑ g, f (A.perm g x) := by
    obtain ⟨q,rfl⟩ := A.moves x y
    exact Fintype.sum_equiv (Equiv.mulRight q) _ _ (fun p => congrArg f (A.comp p q x).symm)
  have he (g : G) : ∑ y, f (A.perm g y) = ∑ y, f y := Equiv.sum_comp (A.perm g) f
  calc
    _ = ∑ _y : X, ∑ g, f (A.perm g x) := by rw [sum_const, card_univ, nsmul_eq_mul]
    _ = ∑ y : X, ∑ g, f (A.perm g y) := sum_congr rfl fun y _ => (same y).symm
    _ = _ := by rw [sum_comm]; simp only [he,sum_const,card_univ,nsmul_eq_mul]

variable {n i r s : ℕ}

def moveSlice (p : Equiv.Perm (Fin n)) (x : Slice n i) : Slice n i :=
  ⟨x.val.map p.toEmbedding, by rw [card_map,x.property]⟩

theorem moveSlice_mul (p q : Equiv.Perm (Fin n)) (x : Slice n i) :
    moveSlice (p*q) x = moveSlice p (moveSlice q x) := by
  apply Subtype.ext
  simp only [moveSlice, map_map]
  rfl

theorem moveSlice_one (x : Slice n i) : moveSlice 1 x = x := by
  apply Subtype.ext
  ext z
  simp [moveSlice]
  rfl

def slices (n i : ℕ) : Orbit (Equiv.Perm (Fin n)) (Slice n i) where
  perm p := {
    toFun := moveSlice p
    invFun := moveSlice p⁻¹
    left_inv x := by rw [← moveSlice_mul, inv_mul_cancel, moveSlice_one]
    right_inv x := by rw [← moveSlice_mul, mul_inv_cancel, moveSlice_one]
  }
  comp := moveSlice_mul
  moves x y := by
    obtain ⟨p,hp⟩ := Equiv.Perm.exists_map_finset_eq x.val y.val (x.property.trans y.property.symm)
    exact ⟨p,Subtype.ext hp⟩

def movePattern (p : Equiv.Perm (Fin n)) (q : Pattern n r s) : Pattern n r s :=
  ⟨(moveSlice p q.val.1, moveSlice p q.val.2), (disjoint_map _).mpr q.property⟩

theorem movePattern_mul (p q : Equiv.Perm (Fin n)) (y : Pattern n r s) :
    movePattern (p*q) y = movePattern p (movePattern q y) :=
  Subtype.ext (Prod.ext (moveSlice_mul ..) (moveSlice_mul ..))

theorem movePattern_one (y : Pattern n r s) : movePattern 1 y = y :=
  Subtype.ext (Prod.ext (moveSlice_one _) (moveSlice_one _))

private theorem inj_union {A B : Finset (Fin n)} (h : Disjoint A B) :
    Function.Injective (Sum.elim (fun x : ↥A => x.val) (fun y : ↥B => y.val)) := by
  rintro (x|y) (u|v) e
  · exact congrArg Sum.inl (Subtype.ext e)
  · exact False.elim ((disjoint_left.mp h) x.property ((show x.val = v.val from e).symm ▸ v.property))
  · exact False.elim ((disjoint_left.mp h) u.property ((show y.val = u.val from e) ▸ y.property))
  · exact congrArg Sum.inr (Subtype.ext e)

theorem perm_pair {A B C D : Finset (Fin n)} (h : Disjoint A B) (k : Disjoint C D)
    (ha : A.card = C.card) (hb : B.card = D.card) :
    ∃ p : Equiv.Perm (Fin n), A.map p.toEmbedding = C ∧ B.map p.toEmbedding = D := by
  let f := Sum.elim (fun x : ↥A => x.val) (fun y : ↥B => y.val)
  let e := Equiv.sumCongr (A.equivOfCardEq ha) (B.equivOfCardEq hb)
  let g := Sum.elim (fun x : ↥C => x.val) (fun y : ↥D => y.val) ∘ e
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair f g (inj_union h) ((inj_union k).comp e.injective)
  refine ⟨p,?_,?_⟩
  · refine Finset.eq_of_subset_of_card_le ?_ (by simp [ha])
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hz
    change p x ∈ C
    rw [show p x = _ from hp (.inl ⟨x,hx⟩)]
    exact (A.equivOfCardEq ha ⟨x,hx⟩).property
  · refine Finset.eq_of_subset_of_card_le ?_ (by simp [hb])
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hz
    change p x ∈ D
    rw [show p x = _ from hp (.inr ⟨x,hx⟩)]
    exact (B.equivOfCardEq hb ⟨x,hx⟩).property

def patterns (n r s : ℕ) : Orbit (Equiv.Perm (Fin n)) (Pattern n r s) where
  perm p := {
    toFun := movePattern p
    invFun := movePattern p⁻¹
    left_inv y := by rw [← movePattern_mul, inv_mul_cancel, movePattern_one]
    right_inv y := by rw [← movePattern_mul, mul_inv_cancel, movePattern_one]
  }
  comp := movePattern_mul
  moves x y := by
    obtain ⟨p,hp,hq⟩ := perm_pair x.property y.property
      (x.val.1.property.trans y.val.1.property.symm) (x.val.2.property.trans y.val.2.property.symm)
    exact ⟨p,Subtype.ext (Prod.ext (Subtype.ext hp) (Subtype.ext hq))⟩

theorem move_agrees (p : Equiv.Perm (Fin n)) (x : Slice n i) (q : Pattern n r s) :
    Agrees (moveSlice p x) (movePattern p q) ↔ Agrees x q := by
  simp only [Agrees,movePattern,moveSlice,disjoint_map,map_subset_map]

end FourierEndpoint.WireNetwork.LocalBlock
