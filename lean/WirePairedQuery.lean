import WireQueryOrbit

open Finset

namespace FourierEndpoint.WireNetwork.LocalBlock

open PartialMatch

variable {n i j k m : ℕ}

abbrev PairSlots (i m : ℕ) := (Fin i × ZMod 2) ⊕ Fin m

def pairPoint (e : PairSlots i m ≃ Fin n) (x : Bits i) : Fin i ↪ Fin n where
  toFun t := e (Sum.inl (t,x t))
  inj' := by intro t s h; exact congrArg Prod.fst (Sum.inl.inj (e.injective h))

def pairQuery (e : PairSlots i m ≃ Fin n) (q : Query i k) :
    (↥q.1.val ⊕ Fin m) ↪ Fin n where
  toFun
    | .inl t => e (.inl (t.val,q.2 t+1))
    | .inr z => e (.inr z)
  inj' := by
    rintro (t|z) (s|w) h
    · exact congrArg Sum.inl (Subtype.ext (congrArg Prod.fst (Sum.inl.inj (e.injective h))))
    · exact False.elim (Sum.inl_ne_inr (e.injective h))
    · exact False.elim (Sum.inr_ne_inl (e.injective h))
    · exact congrArg Sum.inr (Sum.inr.inj (e.injective h))

theorem pair_agrees (e : PairSlots i m ≃ Fin n) (x : Bits i) (q : Query i k) :
    Disjoint (univ.map (pairPoint e x)) (univ.map (pairQuery e q)) ↔ aligns x q := by
  have bit (x y : ZMod 2) : x ≠ y+1 ↔ x=y := by revert x y; decide
  rw [disjoint_left]
  constructor
  · intro h t
    rw [← bit]
    intro eq
    apply h (mem_map.mpr ⟨t.val,mem_univ _,rfl⟩)
    exact mem_map.mpr ⟨.inl t,mem_univ _,by
      change e (.inl (t.val,q.2 t+1)) = e (.inl (t.val,x t.val))
      rw [eq]⟩
  · intro h a ha hb
    obtain ⟨t,_,rfl⟩ := mem_map.mp ha
    obtain ⟨s|z,_,he⟩ := mem_map.mp hb
    · have e' : (s.val,q.2 s + 1) = (t,x t) := Sum.inl.inj (e.injective he)
      have et : s.val = t := congrArg Prod.fst e'
      subst t
      exact (bit _ _).mpr (h s) (congrArg Prod.snd e').symm
    · exact Sum.inr_ne_inl (e.injective he)

theorem disjoint_contains_queries (hn : 2*i+m = n) (hj : k+m = j) :
    ∃ (f : Bits i → Slice n i) (g : Query i k → Slice n j),
      ∀ x q, Avoids (f x) (g q) ↔ aligns x q := by
  let e : PairSlots i m ≃ Fin n := Fintype.equivOfCardEq (by
    simp [PairSlots,ZMod.card]; omega)
  refine ⟨fun x => ⟨univ.map (pairPoint e x),by simp⟩,
    fun q => ⟨univ.map (pairQuery e q),by
      simp only [card_map,card_univ,Fintype.card_sum,Fintype.card_fin,Fintype.card_coe,
        q.1.property,hj]⟩,pair_agrees e⟩

end FourierEndpoint.WireNetwork.LocalBlock
