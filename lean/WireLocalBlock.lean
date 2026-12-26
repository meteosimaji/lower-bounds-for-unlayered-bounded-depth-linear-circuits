import WireQueries
import Mathlib.Data.Finset.Sum

open Finset

namespace FourierEndpoint.WireNetwork.LocalBlock

open PartialMatch

abbrev Slice (n i : ℕ) := {x : Finset (Fin n) // x.card = i}

abbrev Pattern (n r s : ℕ) :=
  {q : Slice n r × Slice n s // Disjoint q.1.val q.2.val}

variable {n i j r s a u v : ℕ}

def Agrees (x : Slice n i) (q : Pattern n r s) : Prop :=
  Disjoint x.val q.val.1.val ∧ q.val.2.val ⊆ x.val

instance (x : Slice n i) (q : Pattern n r s) : Decidable (Agrees x q) := by
  unfold Agrees
  infer_instance

def matchBlock (n i r s : ℕ) (K : Type) [Field K] :
    Matrix (Slice n i) (Pattern n r s) K :=
  Matrix.of fun x q => if Agrees x q then 1 else 0

def disjointBlock (n i j : ℕ) (K : Type) [Field K] :
    Matrix (Slice n i) (Slice n j) K :=
  Matrix.of fun x y => if Disjoint x.val y.val then 1 else 0

abbrev Anchors (r s : ℕ) := Fin r ⊕ Fin s

abbrev Slots (a r s u v : ℕ) :=
  Anchors r s ⊕ Fin a ⊕ Fin a ⊕ Fin u ⊕ Fin v

def color : Anchors r s → ZMod 2
  | .inl _ => 0
  | .inr _ => 1

def value (x : Bits a) : Slots a r s u v → ZMod 2
  | .inl c => color c
  | .inr (.inl t) => x t
  | .inr (.inr (.inl t)) => x t + 1
  | .inr (.inr (.inr (.inl _))) => 1
  | .inr (.inr (.inr (.inr _))) => 0

def hot (r s u v : ℕ) (x : Bits a) : Finset (Slots a r s u v) :=
  univ.filter fun z => value x z ≠ 0

theorem hot_card (r s u v : ℕ) (x : Bits a) :
    (hot r s u v x).card = s + a + u := by
  have hs : ∑ t, (if x t ≠ 0 then 1 else 0) + ∑ t, (if x t + 1 ≠ 0 then 1 else 0) = a := by
    rw [← sum_add_distrib]
    have bit (z : ZMod 2) : (if z ≠ 0 then 1 else 0) +
        (if z+1 ≠ 0 then 1 else 0) = (1:ℕ) := by revert z; decide
    simp only [bit,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
  rw [hot,card_filter]
  simp only [Fintype.sum_sum_type]
  simp [value, color]
  rw [← add_assoc _ _ u, add_assoc s a u]
  exact congrArg (fun b => s+(b+u)) hs

variable (e : Fin a ↪ Anchors r s)

def owner : Slots a r s u v → Option (Anchors r s)
  | .inl c => some c
  | .inr (.inl t) => some (e t)
  | .inr (.inr (.inl t)) => some (e t)
  | _ => none

noncomputable def pick (b : Bits a) (c : Anchors r s) : Slots a r s u v :=
  if h : ∃ t, e t = c ∧ b t ≠ 0 then
    if color c = 0 then .inr (.inl h.choose) else .inr (.inr (.inl h.choose))
  else .inl c

theorem owner_pick (b : Bits a) (c : Anchors r s) :
    owner e (pick (u:=u) (v:=v) e b c) = some c := by
  unfold pick
  split
  · rename_i h
    split <;> exact congrArg some h.choose_spec.1
  · rfl

noncomputable def pickEmb (b : Bits a) : Anchors r s ↪ Slots a r s u v where
  toFun := pick e b
  inj' := by
    intro p q hpq
    have h := congrArg (owner e) hpq
    rw [owner_pick, owner_pick] at h
    exact Option.some.inj h

theorem pick_value_iff (x b : Bits a) (c : Anchors r s) :
    value x (pick (u:=u) (v:=v) e b c) = color c ↔
      ∀ t, e t = c → b t ≠ 0 → x t = 0 := by
  unfold pick
  split
  · rename_i h
    have he (t : Fin a) (ht : e t = c) : t = h.choose :=
      e.injective (ht.trans h.choose_spec.1.symm)
    have hx : (∀ t, e t = c → b t ≠ 0 → x t = 0) ↔ x h.choose = 0 :=
      ⟨fun h' => h' _ h.choose_spec.1 h.choose_spec.2, fun h' t ht _ => (he t ht).symm ▸ h'⟩
    rw [hx]
    rcases c with left | right <;> simp [color,value]
  · rename_i h
    exact iff_of_true rfl (fun t ht hb => False.elim (h ⟨t,ht,hb⟩))

def anchorZero : Fin r ↪ Anchors r s := ⟨Sum.inl, Sum.inl_injective⟩

def anchorOne : Fin s ↪ Anchors r s := ⟨Sum.inr, Sum.inr_injective⟩

variable (f : Slots a r s u v ≃ Fin n)

noncomputable def queryEmb (b : Bits a) : Anchors r s ↪ Fin n :=
  (pickEmb e b).trans f.toEmbedding

noncomputable def query (b : Bits a) : Pattern n r s := by
  let g := queryEmb e f b
  refine ⟨(⟨univ.map (anchorZero.trans g), by simp⟩,
    ⟨univ.map (anchorOne.trans g), by simp⟩), ?_⟩
  apply Finset.disjoint_left.mpr
  intro z hz hy
  obtain ⟨p,_,hp⟩ := mem_map.mp hz
  obtain ⟨q,_,hq⟩ := mem_map.mp hy
  have h : (Sum.inl p : Anchors r s) = Sum.inr q := g.injective (hp.trans hq.symm)
  contradiction

def point (hi : s+a+u = i) (x : Bits a) : Slice n i :=
  ⟨(hot r s u v x).map f.toEmbedding, by rw [card_map,hot_card,hi]⟩

theorem point_mem (hi : s+a+u = i) (x : Bits a) (z : Slots a r s u v) :
    f z ∈ (point f hi x).val ↔ value x z ≠ 0 := by
  change f.toEmbedding z ∈ (hot r s u v x).map f.toEmbedding ↔ _
  rw [mem_map',hot,mem_filter]
  simp

theorem agrees_point (hi : s+a+u = i) (x b : Bits a) :
    Agrees (point f hi x) (query e f b) ↔ ∀ t, b t = 0 ∨ x t = 0 := by
  let g := queryEmb e f b
  have at_pick (c : Anchors r s) :
      g c ∈ (point f hi x).val ↔ value x (pick (u:=u) (v:=v) e b c) ≠ 0 :=
    point_mem f hi x _
  have he : Agrees (point f hi x) (query e f b) ↔
      ∀ c, value x (pick (u:=u) (v:=v) e b c) = color c := by
    change (Disjoint (point f hi x).val (univ.map (anchorZero.trans g)) ∧
      univ.map (anchorOne.trans g) ⊆ (point f hi x).val) ↔ _
    rw [Finset.disjoint_right]
    constructor
    · rintro ⟨hz,ho⟩ (p | q)
      · exact not_not.mp ((at_pick (.inl p)).not.mp (hz (mem_map.mpr ⟨p, mem_univ _, rfl⟩)))
      · have hne := (at_pick (.inr q)).mp (ho (mem_map.mpr ⟨q,mem_univ _,rfl⟩))
        exact (show ∀ t : ZMod 2, t ≠ 0 → t = 1 by decide) _ hne
    · intro h
      constructor
      · intro z hz
        obtain ⟨p,_,rfl⟩ := mem_map.mp hz
        exact (at_pick (.inl p)).not.mpr (not_not.mpr (h (.inl p)))
      · intro z hz
        obtain ⟨q,_,rfl⟩ := mem_map.mp hz
        apply (at_pick (.inr q)).mpr
        rw [h, color]
        exact one_ne_zero
  rw [he]
  simp_rw [pick_value_iff]
  exact ⟨fun h t => or_iff_not_imp_left.mpr (h (e t) t rfl),
    fun h _ t _ ht => (h t).resolve_left ht⟩

end FourierEndpoint.WireNetwork.LocalBlock
