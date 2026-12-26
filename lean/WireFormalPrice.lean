import WireFormalRank
import WireFormalPair
import WireMarkedMain

open Finset

namespace FourierEndpoint.WireNetwork.Marked

universe u

variable {K I O : Type} [Field K] {d : ℕ} {A : Type u} [Fintype A] [Fintype I] [Fintype O] [DecidableEq K]

theorem formal_powers (p : TensorPrice.{0,0} K ℝ d) {T : Finset (Tag d)}
    {w : A → Tag d} {F : A → Matrix O I K}
    (hw : ∀ a, w a ∈ T) (pos : ∀ a h, 0 < w a h) (n : ℕ) :
    ∃ (B : Type u) (I' O' : Type) (_ : Fintype B) (_ : Fintype I') (_ : Fintype O')
      (v : B → Tag d) (G : B → Matrix O' I' K),
      p.value (∑ a, F a) ^ (n+1) ≤ p.value (∑ a, G a) ∧
      (∀ a, v a ∈ pool T (n+1)) ∧ (∀ a h, 0 < v a h) ∧
      mass v G ≤ mass w F ^ (n+1) ∧
      ∀ h, formalCost v G h ≤ formalCost w F h ^ (n+1) := by
  induction n with
  | zero =>
    simp only [zero_add,pow_one]
    exact ⟨A,I,O,inferInstance,inferInstance,inferInstance,w,F,le_rfl,
      fun a => pool_one (hw a),pos,le_rfl,fun _ => le_rfl⟩
  | succ n ih =>
    obtain ⟨B,I',O',_,_,_,v,G,hp,hv,hpos,hb,hh⟩ := ih
    refine ⟨A × B,I × I',O × O',inferInstance,inferInstance,inferInstance,
      pairTag w v,pairMatrix F G,?_,?_,?_,?_,?_⟩
    · rw [pow_succ',pair_sum]
      exact (mul_le_mul_of_nonneg_left hp (p.unit.pos _)).trans (p.lower _ _)
    · intro a
      exact pool_step (hw a.1) (hv a.2)
    · intro a h
      exact Nat.mul_pos (pos a.1 h) (hpos a.2 h)
    · rw [pow_succ']
      exact (mass_pair _ _ _ _).trans (mul_le_mul_of_nonneg_left hb (mass_nonneg _ _))
    intro h
    rw [pow_succ']
    exact (formalCost_pair F G pos hpos h).trans (Nat.mul_le_mul_left _ (hh h))

theorem formal_price (hd : 2 ≤ d) (p : TensorPrice.{0,0} K ℝ d) (cap : Cap p)
    (w : A → Tag d) (F : A → Matrix O I K) (pos : ∀ a h, 0 < w a h) :
    p.value (∑ a, F a) ^ d ≤ mass w F * ∏ h, (formalCost w F h : ℝ) := by
  let T := univ.image w
  apply sharp_of_powers.{u} hd p cap _ T _ (mass_nonneg _ _) _
  intro m
  obtain ⟨B,I',O',iB,iI,iO,v,G,hv,ht,hp,hm,hc⟩ :=
    formal_powers (F:=F) p (fun a => mem_image_of_mem w (mem_univ a)) pos m
  refine ⟨B,I',O',iB,iI,iO,v,G,hv,ht,hp,hm,?_⟩
  exact fun h t => (formal_piece_bound G ht hp h t).trans (Nat.mul_le_mul_left _ (hc h))

end FourierEndpoint.WireNetwork.Marked
