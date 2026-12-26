import WireSmall
import WireDenseOptimum
import OAI.LinearAlgebra.FiniteFourier.Transform

open Finset

namespace FourierEndpoint.WireNetwork

open OAI.LinearAlgebra.FiniteFourier

variable {G K I O V : Type} [Field K] [AddCommGroup G] [Fintype G]
    [Fintype I] [Fintype O] [Fintype V] {d : ℕ}

theorem character_rank (h : Admissible G K) :
    (fourierMatrix G K).rank = Fintype.card G := by
  classical
  have e := Matrix.rank_mul_le_right (inverseFourierMatrix G K) (fourierMatrix G K)
  rw [inverse_mul_fourier G K h,Matrix.rank_one] at e
  exact (fourierMatrix G K).rank_le_card_width.antisymm e

omit [Fintype G] in
theorem character_nonzero (χ : Character G K) (g : G) : fourierMatrix G K χ g ≠ 0 :=
  Units.ne_zero _

variable [DecidableEq K]

theorem character_distance {r : ℕ} (h : 2*r ≤ Fintype.card G + 1) :
    RowDistance (fourierMatrix G K) r := by
  classical
  intro χ ψ hne c
  obtain ⟨a,ha⟩ : ∃ a : G, (χ (Multiplicative.ofAdd a) : K) ≠ ψ (Multiplicative.ofAdd a) := by
    by_contra! eq
    apply hne
    ext x
    exact eq (Multiplicative.toAdd x)
  let good (i : G) := fourierMatrix G K χ i = c * fourierMatrix G K ψ i
  have sub : (univ.filter good).card ≤ (univ.filter (fun i => ¬ good i)).card := by
    apply card_le_card_of_injOn (fun i => i + a)
    · intro i hi
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      intro he
      have hi' := (mem_filter.mp hi).2
      simp only [good,fourierMatrix,Matrix.of_apply,ofAdd_add,map_mul,Units.val_mul] at he hi'
      apply ha
      apply mul_left_cancel₀ (χ (Multiplicative.ofAdd i)).ne_zero
      rw [he,← mul_assoc,← hi']
    · exact (add_left_injective a).injOn
  have sum := card_filter_add_card_filter_not (s:=univ) good
  rw [card_univ] at sum
  simp only [nnz,nz,ne_eq,sub_eq_zero]
  change r ≤ (univ.filter (fun i => ¬ good i)).card
  omega

def wireCosts (M : Matrix O I K) (d : ℕ) : Set ℕ :=
  {s | ∃ (V : Type) (_ : Fintype V) (C : Unleveled K I O V),
    C.DepthAtMost d ∧ C.Computes M ∧ C.wires = s}

theorem Net.mem_wireCosts (C : Net K I O V d) :
    C.wires univ ∈ wireCosts (C.transfer univ) d :=
  ⟨V,inferInstance,C.forgetLevels,C.forgetLevels_depth,C.forgetLevels_computes,
    C.wires_eq_forgetLevels.symm⟩

theorem direct_upper (M : Matrix O I K) (hf : ∀ o i, M o i ≠ 0) (hd : 0 < d) :
    Fintype.card I * Fintype.card O ∈ wireCosts M d := by
  have h := (Dense.completeNet hd M).mem_wireCosts
  rwa [Dense.complete_transfer,Dense.complete_wires hd hf] at h

theorem fourier_triple (h : Admissible G K) (hN : 3 ≤ Fintype.card G)
    (C : Unleveled K G (Character G K) V) (hd : C.DepthAtMost d)
    (hm : C.Computes (fourierMatrix G K)) :
    3 * Fintype.card G ≤ C.wires :=
  C.triple_lower hd hm hN (card_character G K h).symm character_nonzero
    (character_distance (by omega)) (character_rank h)

theorem fourier_quadruple (h : Admissible G K) (hN : 5 ≤ Fintype.card G)
    (C : Unleveled K G (Character G K) V) (hd : C.DepthAtMost d)
    (hm : C.Computes (fourierMatrix G K)) :
    4 * Fintype.card G - 3 ≤ C.wires := by
  have he := C.distance_lower hd hm (by omega) character_nonzero (character_distance (by omega))
  rw [card_character G K h,character_rank h] at he
  omega

theorem fourier_small_exact (h : Admissible G K) (hN : Fintype.card G ≤ 3)
    (hd : 0 < d) : IsLeast (wireCosts (fourierMatrix G K) d) (Fintype.card G ^ 2) := by
  constructor
  · have hu := direct_upper (fourierMatrix G K) character_nonzero hd
    rwa [card_character G K h,← pow_two] at hu
  rintro _ ⟨V,_,C,hC,hm,rfl⟩
  have hn := Fintype.card_pos (α:=G)
  by_cases ht : 3 ≤ Fintype.card G
  · have hl := fourier_triple h ht C hC hm
    rw [show Fintype.card G = 3 by omega] at hl ⊢
    exact hl
  have hl := C.dense_lower hC hm hn character_nonzero
  rw [card_character G K h,character_rank h] at hl
  interval_cases e : Fintype.card G <;> norm_num at hl ⊢ <;> omega

end FourierEndpoint.WireNetwork
