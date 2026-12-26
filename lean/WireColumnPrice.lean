import WireColumnBudget

open Finset

namespace FourierEndpoint.WireNetwork.Marked

variable {K I O A : Type} [Field K] [DecidableEq K] [Fintype A] [Fintype I] [Fintype O]
    {d : ℕ} {w : A → Tag d} {F : A → Matrix O I K} {c : Fin (d - 1) → ℕ}

theorem column_powers (p : TensorPrice.{0,0} K ℝ d) {T : Finset (Tag d)}
    (hw : ∀ a, w a ∈ T) (pos : ∀ a h, 0 < w a h)
    (cert : ∀ h, ColumnBudget w F h (c h)) (n : ℕ) :
    ∃ (B I' O' : Type) (_ : Fintype B) (_ : Fintype I') (_ : Fintype O')
      (v : B → Tag d) (G : B → Matrix O' I' K),
      p.value (∑ a, F a) ^ (n + 1) ≤ p.value (∑ a, G a) ∧
      (∀ a, v a ∈ pool T (n + 1)) ∧ (∀ a h, 0 < v a h) ∧
      mass v G ≤ mass w F ^ (n + 1) ∧
      ∀ h, ColumnBudget v G h (c h ^ (n + 1)) := by
  induction n with
  | zero =>
    simp only [zero_add, pow_one]
    exact ⟨A, I, O, inferInstance, inferInstance, inferInstance, w, F, le_rfl,
      fun a => pool_one (hw a), pos, le_rfl, cert⟩
  | succ n ih =>
    obtain ⟨B, I', O', _, _, _, v, G, hp, hv, hpos, hb, hh⟩ := ih
    refine ⟨A × B, I × I', O × O', inferInstance, inferInstance, inferInstance,
      pairTag w v, pairMatrix F G, ?_, ?_, ?_, ?_, ?_⟩
    · rw [pow_succ', pair_sum]
      exact (mul_le_mul_of_nonneg_left hp (p.unit.pos _)).trans (p.lower _ _)
    · intro a
      exact pool_step (hw a.1) (hv a.2)
    · intro a h
      exact Nat.mul_pos (pos a.1 h) (hpos a.2 h)
    · rw [pow_succ']
      exact (mass_pair _ _ _ _).trans (mul_le_mul_of_nonneg_left hb (mass_nonneg _ _))
    intro h
    rw [pow_succ']
    exact (cert h).pair (hh h)

theorem column_price (hd : 2 ≤ d) (p : TensorPrice.{0,0} K ℝ d) (cap : Cap p)
    (pos : ∀ a h, 0 < w a h) (cert : ∀ h, ColumnBudget w F h (c h)) :
    p.value (∑ a, F a) ^ d ≤ mass w F * ∏ h, (c h : ℝ) := by
  let T := univ.image w
  apply sharp_of_powers.{0} hd p cap _ T _ (mass_nonneg _ _) _
  intro m
  obtain ⟨B, I', O', iB, iI, iO, v, G, hv, ht, hp, hm, hc⟩ :=
    column_powers p (fun a => mem_image_of_mem w (mem_univ a)) pos cert m
  refine ⟨B, I', O', iB, iI, iO, v, G, hv, ht, hp, hm, ?_⟩
  intro h t
  exact ((hc h).piece_rank t).trans (Nat.le_mul_of_pos_left _
    (card_pos.mpr (pool_nonempty T _)))

end FourierEndpoint.WireNetwork.Marked
