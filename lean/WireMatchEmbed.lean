import WireMatchColor

namespace FourierEndpoint.WireNetwork.PartialMatch

open LocalBlock

theorem mask_pullback (n k : ℕ) :
    ∃ (f : Bits n → Bits (2*n)) (g : Query n k → Bits (2*n)),
      ∀ x q, Orthogonal (f x) (g q) ↔ aligns x q := by
  classical
  let e : Fin n × ZMod 2 ≃ Fin (2*n) := Fintype.equivOfCardEq (by simp [mul_comm])
  let f (x : Bits n) : Bits (2*n) := fun t =>
    if x (e.symm t).1 = (e.symm t).2 then 1 else 0
  let g (q : Query n k) : Bits (2*n) := fun t =>
    if hi : (e.symm t).1 ∈ q.1.val then
      if (e.symm t).2 = q.2 ⟨_,hi⟩ then 0 else 1
    else 0
  refine ⟨f,g,fun x q => ?_⟩
  constructor
  · intro h i
    have h0 := h (e (i.val,x i.val))
    by_contra hs
    simp [f,g,i.property,hs] at h0
  intro h t
  by_cases hx : x (e.symm t).1 = (e.symm t).2
  · left
    by_cases hi : (e.symm t).1 ∈ q.1.val
    · have e0 := hx.symm.trans (h ⟨_,hi⟩)
      simp [g,hi,e0]
    simp [g,hi]
  right
  exact ite_eq_right hx

end FourierEndpoint.WireNetwork.PartialMatch
