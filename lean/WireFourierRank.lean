import WireFourierDistance

open Finset

namespace FourierEndpoint.WireNetwork

open OAI.LinearAlgebra.FiniteFourier

variable {G K : Type} [Field K] [AddCommGroup G] [Fintype G]

theorem character_independent (h : Admissible G K) :
    LinearIndependent K (fourierMatrix G K).col := by
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank,
    ← Matrix.rank_eq_finrank_span_cols, character_rank h]

theorem character_distance_transpose [DecidableEq K] {r : ℕ} (h : Admissible G K)
    (hr : 2*r ≤ Fintype.card G + 1) : RowDistance (fourierMatrix G K).transpose r := by
  classical
  intro i j hne c
  obtain ⟨a,ha⟩ : ∃ a : Character G K, fourierMatrix G K a i ≠ fourierMatrix G K a j := by
    by_contra! eq
    exact hne ((character_independent h).injective (funext eq))
  let good (χ : Character G K) := fourierMatrix G K χ i = c * fourierMatrix G K χ j
  have sub : (univ.filter good).card ≤ (univ.filter (fun χ => ¬ good χ)).card := by
    apply card_le_card_of_injOn (fun χ => χ * a)
    · intro χ hχ
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      intro he
      have hh := (mem_filter.mp hχ).2
      apply ha
      apply mul_left_cancel₀ (character_nonzero χ i)
      change fourierMatrix G K χ i * fourierMatrix G K a i =
        c * (fourierMatrix G K χ j * fourierMatrix G K a j) at he
      rw [he,← mul_assoc,← hh]
    · exact (mul_left_injective a).injOn
  have sum := card_filter_add_card_filter_not (s:=univ) good
  rw [card_univ, card_character _ _ h] at sum
  simp only [nnz,nz,ne_eq,sub_eq_zero]
  change r ≤ (univ.filter (fun χ => ¬ good χ)).card
  omega

theorem character_subrank (h : Admissible G K) (s : Finset (Character G K)) (t : Finset G) :
    s.card * t.card ≤ Fintype.card G *
      ((fourierMatrix G K).submatrix ((↑) : s → Character G K) ((↑) : t → G)).rank := by
  classical
  let A := (fourierMatrix G K).submatrix id ((↑) : t → G)
  let B := A.submatrix ((↑) : s → Character G K) id
  have hf : A.rank = t.card := by
    have hi : LinearIndependent K A.col := (character_independent h).comp _ Subtype.val_injective
    have he := linearIndependent_iff_card_eq_finrank_span.mp hi
    rwa [Set.finrank,← Matrix.rank_eq_finrank_span_cols,Fintype.card_coe,eq_comm] at he
  obtain ⟨κ,b,hb,hsp,hli⟩ := exists_linearIndependent' K A.row
  let _ := Fintype.ofInjective b hb
  have hc : Fintype.card κ = t.card := by
    rw [← hf, Matrix.rank_eq_finrank_span_row, ← hsp]
    exact linearIndependent_iff_card_eq_finrank_span.mp hli
  let kept (χ : Character G K) := univ.filter fun i => b i * χ ∈ s
  have cut (χ : Character G K) : (kept χ).card ≤ B.rank := by
    let pick (i : kept χ) : s := ⟨b i * χ, (mem_filter.mp i.2).2⟩
    let C := A.submatrix (fun i : kept χ => b i) id
    let D := Matrix.diagonal (fun j : t => (fourierMatrix G K χ j)⁻¹)
    have hid : B.submatrix pick id * D = C := by
      ext i j
      rw [Matrix.mul_diagonal]
      change (fourierMatrix G K (b i) j * fourierMatrix G K χ j) *
        (fourierMatrix G K χ j)⁻¹ = fourierMatrix G K (b i) j
      rw [mul_assoc,mul_inv_cancel₀ (character_nonzero χ j),mul_one]
    have hi : LinearIndependent K C.row := hli.comp _ Subtype.val_injective
    rw [← Fintype.card_coe,← hi.rank_matrix,← hid]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_submatrix_le _ _ _)
  have count (i : κ) :
      (∑ χ : Character G K, if b i * χ ∈ s then 1 else 0) = s.card := by
    calc
      _ = ∑ χ : Character G K, if χ ∈ s then 1 else 0 :=
        Equiv.sum_comp (Equiv.mulLeft (b i)) (fun χ => if χ ∈ s then (1:ℕ) else 0)
      _ = _ := by rw [← sum_filter]; simp
  calc
    s.card * t.card = ∑ i : κ, ∑ χ : Character G K, if b i * χ ∈ s then 1 else 0 := by
      simp [count,hc,Nat.mul_comm]
    _ = ∑ χ, (kept χ).card := by
      rw [sum_comm]
      apply sum_congr rfl
      intro χ _
      rw [← sum_filter]
      simp [kept]
    _ ≤ ∑ _χ : Character G K, B.rank := sum_le_sum fun χ _ => cut χ
    _ = Fintype.card G * B.rank := by simp [card_character G K h]

end FourierEndpoint.WireNetwork
