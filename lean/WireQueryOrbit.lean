import WireLocalOrbit
import WireQueries

open Finset

namespace FourierEndpoint.WireNetwork.PartialMatch

open LocalBlock

variable {n k : ℕ}

def aligns (x : Bits n) (q : Query n k) : Prop :=
  ∀ i : ↥q.1.val, x i.val = q.2 i

def symmetries (n k : ℕ) :
    Subgroup (Equiv.Perm (Bits n) × Equiv.Perm (Query n k)) where
  carrier := {g | ∀ x q, aligns (g.1 x) (g.2 q) ↔ aligns x q}
  one_mem' _ _ := Iff.rfl
  mul_mem' {a b} ha hb x q := (ha _ _).trans (hb x q)
  inv_mem' {a} ha x q := by
    simpa using (ha (a.1.symm x) (a.2.symm q)).symm

def translate (k : ℕ) (w : Bits n) : symmetries n k :=
  ⟨(Equiv.addRight w,Equiv.sigmaCongrRight fun S =>
    Equiv.addRight (fun i : ↥S.val => w i.val)),by
    intro x q
    change (∀ i : ↥q.1.val, x i.val + w i.val = q.2 i + w i.val) ↔ _
    simp only [add_left_inj,aligns]⟩

def permutedIndex (p : Equiv.Perm (Fin n)) (S : Slice n k) :
    ↥S.val ≃ ↥((slices n k).perm p S).val where
  toFun i := ⟨p i.val, mem_map.mpr ⟨i.val,i.property,rfl⟩⟩
  invFun i := ⟨p.symm i.val,by
    have h : i.val ∈ S.val.map p.toEmbedding := i.property
    obtain ⟨j,hj,e⟩ := mem_map.mp h
    simpa [← e] using hj⟩
  left_inv _ := Subtype.ext (p.symm_apply_apply _)
  right_inv _ := Subtype.ext (p.apply_symm_apply _)

def rearrange (k : ℕ) (p : Equiv.Perm (Fin n)) : symmetries n k :=
  ⟨(p.arrowCongr (Equiv.refl (ZMod 2)),Equiv.sigmaCongr ((slices n k).perm p)
    fun S => (permutedIndex p S).arrowCongr (Equiv.refl (ZMod 2))),by
    intro x q
    let e := permutedIndex p q.1
    change (∀ i : ↥((slices n k).perm p q.1).val, x (p.symm i.val) = q.2 (e.symm i)) ↔ _
    rw [← e.forall_congr_right]
    simp only [Equiv.symm_apply_apply]
    exact forall_congr' fun i => by
      change x (p.symm (p i.val)) = q.2 i ↔ _
      rw [p.symm_apply_apply]⟩

def bitAction (n k : ℕ) : Orbit (symmetries n k) (Bits n) where
  perm g := g.val.1
  comp _ _ _ := rfl
  moves x y := ⟨translate k (y-x),show x+(y-x)=y by abel⟩

private theorem move_values {x y : Query n k} (h : x.1 = y.1) :
    ∃ w : Bits n, (translate k w).val.2 x = y := by
  rcases x with ⟨S,x⟩
  rcases y with ⟨T,y⟩
  change S=T at h
  subst T
  let w : Bits n := fun i => if hi : i ∈ S.val then y ⟨i,hi⟩ - x ⟨i,hi⟩ else 0
  refine ⟨w,?_⟩
  apply congrArg (fun f => (⟨S,f⟩ : Query n k))
  funext i
  change x i + w i.val = y i
  simp only [w,dite_eq_left i.property]
  abel

def queryAction (n k : ℕ) : Orbit (symmetries n k) (Query n k) where
  perm g := g.val.2
  comp _ _ _ := rfl
  moves x y := by
    obtain ⟨p,hp⟩ := (slices n k).moves x.1 y.1
    obtain ⟨w,e⟩ := move_values (x:=(rearrange k p).val.2 x) (y:=y) hp
    exact ⟨translate k w * rearrange k p,e⟩

theorem table_moves (K : Type) [Field K] (g : symmetries n k) (x : Bits n) (q : Query n k) :
    table n k K ((bitAction n k).perm g x) ((queryAction n k).perm g q) = table n k K x q := by
  simp only [table,Matrix.of_apply]
  exact if_congr (g.property x q) rfl rfl

theorem query_count (n k : ℕ) : Fintype.card (Query n k) = n.choose k * 2^k := by
  rw [Fintype.card_sigma]
  have he (x : Slice n k) : x.val.card = k := x.property
  simp [he]

end FourierEndpoint.WireNetwork.PartialMatch
