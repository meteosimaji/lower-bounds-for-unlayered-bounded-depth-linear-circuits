import WireAmplify
import WirePadCount
import WirePadTransfer

/-! Every circuit of depth d satisfies `d φ(M) ≤ c_0 + ... + c_{d-1}`, where
`c_j` counts the wires that cross the cut between levels j and j+1. -/
namespace FourierEndpoint.WireNetwork
open Finset

universe u v w
variable {K R : Type*} [CommRing K] [DecidableEq K]
  [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Archimedean R] {d : ℕ}

namespace Net
variable {I : Type u} {O : Type v} {V : Type w}
  [DecidableEq I] [DecidableEq O] [DecidableEq V] [Fintype I] [Fintype O] [Fintype V] [Nontrivial K]
  (G : Net K I O V d)

/-- **Cut bound.** Subdividing every wire gives a layered circuit with
`c_j` wires between levels j and j+1. -/
theorem price_cut (hd : 2 ≤ d) (p : TensorPrice K R d) (U : Finset V) :
    (d : R) * p.value (G.transfer U) ≤ ∑ j ∈ range d, (G.cutCount U j : R) := by
  have hd0 : (0 : R) < d := Nat.cast_pos.mpr (by omega)
  have le := (G.pad U).price_volume p (G.pad_layered U) univ
  rw [G.pad_transfer U hd, Net.volume, Nat.cast_prod] at le
  have hprod : ∏ k ∈ range d, ((G.pad U).layer univ k : R) ≤
      ∏ k ∈ range d, (G.cutCount U k : R) :=
    Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
      (fun k _ => Nat.cast_le.mpr (G.pad_layer_le_cutCount U k hd))
  have bound := (le.trans hprod).trans
    (product_le_mean_pow (fun k => (G.cutCount U k : R)) (fun _ => Nat.cast_nonneg _) d)
  have estimate := (pow_le_pow_iff_left₀ (p.unit.pos _)
    (div_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _) hd0.le) (by omega)).mp bound
  rw [mul_comm]
  exact (le_div_iff₀ hd0).mp estimate


/-- The total number of skipped levels: a wire from level `a` to level
`b` contributes `b - a - 1`. -/
def excess (U : Finset V) : ℕ :=
  ∑ e : PadEdge I O V, if G.padWeight U e ≠ 0 then G.padEnd e.2 - G.padStart e.1 - 1 else 0

omit [DecidableEq
  K] [DecidableEq I] [DecidableEq O] [DecidableEq V] [Fintype I] [Fintype O] [Fintype V] [Nontrivial K] in
theorem padEnd_le (t : V ⊕ O) : G.padEnd t ≤ d := by
  rcases t with v | o
  · exact (G.below v).le
  · exact le_rfl

omit [DecidableEq I] [DecidableEq O] [Nontrivial K] in
/-- The cut counts sum to the wires plus the skipped levels. -/
theorem cut_sum (U : Finset V) :
    ∑ j ∈ range d, G.cutCount U j = G.wires U + G.excess U := by
  rw [← G.labelCount_eq U, card_filter, excess, ← sum_add_distrib]
  simp only [cutCount, card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  by_cases h : G.padWeight U e ≠ 0
  · have lt := G.padWeight_forward U e h
    have le := G.padEnd_le e.2
    have hc : ∑ j ∈ range d,
        (if G.padWeight U e ≠ 0 ∧ G.padStart e.1 ≤ j ∧ j < G.padEnd e.2 then 1 else 0) =
        G.padEnd e.2 - G.padStart e.1 := by
      rw [← card_filter]
      have : (range d).filter (fun j => G.padWeight U e ≠ 0 ∧ G.padStart e.1 ≤ j ∧
          j < G.padEnd e.2) = Ico (G.padStart e.1) (G.padEnd e.2) := by
        ext j; simp only [mem_filter, mem_range, mem_Ico]; constructor
        · rintro ⟨_, _, a, b⟩; exact ⟨a, b⟩
        · rintro ⟨a, b⟩; exact ⟨by omega, h, a, b⟩
      rw [this, Nat.card_Ico]
    rw [hc]
    simp only [h, ne_eq, not_false_eq_true, ↓reduceIte]
    omega
  · simp only [h, false_and, ↓reduceIte, add_zero]
    rw [sum_const_zero]

/-- **Cut bound in wire form.** `d φ(M) ≤ S + (skipped levels)`. -/
theorem price_excess (hd : 2 ≤ d) (p : TensorPrice K R d) (U : Finset V) :
    (d : R) * p.value (G.transfer U) ≤ (G.wires U : R) + (G.excess U : R) := by
  have h := G.price_cut hd p U
  rw [← Nat.cast_sum, G.cut_sum U, Nat.cast_add] at h
  exact h

end Net
end FourierEndpoint.WireNetwork
