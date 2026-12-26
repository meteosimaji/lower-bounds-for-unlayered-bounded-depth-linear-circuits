import WireQueryOrbit
import WireTranslateMean

open Finset

namespace FourierEndpoint.WireNetwork.PartialMatch

open LocalBlock

variable {a i j m k u v : ℕ}

private abbrev MaskSlots (m u v : ℕ) := (Fin m × ZMod 2) ⊕ Fin u ⊕ Fin v

private def inputTokens (x : Bits m) : Finset (Fin m × ZMod 2) :=
  univ.map ⟨fun l => (l,x l),fun _ _ h => congrArg Prod.fst h⟩

private def queryTokens (q : Query m k) : Finset (Fin m × ZMod 2) :=
  q.1.val.attach.map ⟨fun l => (l.val,q.2 l + 1),fun _ _ h => Subtype.ext (congrArg Prod.fst h)⟩

private theorem token_iff (x : Bits m) (q : Query m k) :
    Disjoint (inputTokens x) (queryTokens q) ↔ aligns x q := by
  have flip : ∀ y z : ZMod 2, y ≠ z + 1 ↔ y = z := by decide
  constructor
  · intro h l
    apply (flip _ _).mp
    intro he
    exact disjoint_left.mp h (show (l.val,x l.val) ∈ inputTokens x from
      mem_map.mpr ⟨l.val,mem_univ _,rfl⟩)
      (mem_map.mpr ⟨l,mem_attach _ _,Prod.ext rfl he.symm⟩)
  intro h
  apply disjoint_left.mpr
  intro p hx hq
  obtain ⟨l,_,rfl⟩ := mem_map.mp hx
  obtain ⟨b,_,hb⟩ := mem_map.mp hq
  change (b.val,q.2 b + 1) = (l,x l) at hb
  have e : b.val = l := congrArg Prod.fst hb
  subst l
  exact (flip _ _).mpr (h b) (congrArg Prod.snd hb.symm)

private def leftSlice (e : MaskSlots m u v ↪ Fin a) (hi : m + u = i) (x : Bits m) : Slice a i :=
  ⟨((inputTokens x).disjSum (univ.disjSum ∅)).map e, by
    simp [inputTokens,hi]⟩

private def rightSlice (e : MaskSlots m u v ↪ Fin a) (hj : k + v = j) (q : Query m k) : Slice a j :=
  ⟨((queryTokens q).disjSum ((∅ : Finset (Fin u)).disjSum univ)).map e, by
    simp [queryTokens,q.1.property,hj]⟩

theorem slice_masks (hk : k ≤ m) (hi : m ≤ i) (hj : k ≤ j) (ha : i+j+(m-k) ≤ a) :
    ∃ (f : Bits m → Slice a i) (g : Query m k → Slice a j),
      ∀ x q, Avoids (f x) (g q) ↔ aligns x q := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (MaskSlots m (i-m) (j-k)) ≤ Fintype.card (Fin a) by
      simp [MaskSlots]
      omega)
  refine ⟨leftSlice e (by omega), rightSlice e (by omega), ?_⟩
  intro x q
  rw [Avoids,leftSlice,rightSlice,← token_iff]
  simp only [disjoint_map]
  constructor
  · intro h
    exact disjoint_left.mpr fun _ hx hq =>
      disjoint_left.mp h (inl_mem_disjSum.mpr hx) (inl_mem_disjSum.mpr hq)
  intro h
  apply disjoint_left.mpr
  rintro (z | z | z) hx hq
  · exact disjoint_left.mp h (inl_mem_disjSum.mp hx) (inl_mem_disjSum.mp hq)
  · exact notMem_empty _ (inl_mem_disjSum.mp (inr_mem_disjSum.mp hq))
  exact notMem_empty _ (inr_mem_disjSum.mp (inr_mem_disjSum.mp hx))

variable {K J : Type} [Field K] [DecidableEq K] [Fintype J]

theorem slice_transport (hk : k ≤ m) (hi : m ≤ i) (hj : k ≤ j) (ha : i+j+(m-k) ≤ a)
    {Q : Matrix (Slice a i) J K} {A : Matrix J (Slice a j) K}
    (h : ∀ x y, (Q*A) x y ≠ 0 ↔ Avoids x y) :
    ∃ (L : Matrix (Bits m) J K) (R : Matrix J (Query m k) K),
      (∀ x q, (L*R) x q ≠ 0 ↔ aligns x q) ∧
      mean L * mean R.transpose ≤ mean Q * mean A.transpose := by
  classical
  let : Nonempty (Query m k) :=
    Fintype.card_pos_iff.mp (by rw [query_count]; exact Nat.mul_pos (Nat.choose_pos hk) (by positivity))
  obtain ⟨f,g,hfg⟩ := slice_masks hk hi hj ha
  obtain ⟨p,hp⟩ := simultaneous_means (slices a i) (slices a j) Q A f g
  let F := (slices a i).perm p ∘ f
  let H := (slices a j).perm p ∘ g
  refine ⟨Q.submatrix F id,A.submatrix id H,?_,hp⟩
  intro x q
  change (Q*A) (F x) (H q) ≠ 0 ↔ _
  rw [h,← hfg]
  exact disjoint_map _

end FourierEndpoint.WireNetwork.PartialMatch
