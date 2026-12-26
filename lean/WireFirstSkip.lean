import WireAmplify
import WireFirstSkipArith

/-! Classify the paths that skip a level by the first level they skip.
`G.trim h` keeps a wire that starts below level `h` only if it joins
consecutive levels. Then `G.trim 0 = G` and `G.trim (d-1) = G.adjacent`,
and the difference of the transfers of `G.trim i` and `G.trim (i+1)` is
carried by the paths whose first skipped level is `i+1`. The number of wires
that start at level `i` and skip level `i+1` is `G.skips U i`, and these
numbers add up to the wires that are not adjacent. -/

namespace FourierEndpoint.WireNetwork

open Finset

universe u v w

variable {K : Type*} {I : Type u} {O : Type v} {V : Type w} {d : ℕ}

private theorem ite_of {α : Type*} {c : Prop} [Decidable c] (h : c) (a b : α) :
    (if c then a else b) = a := by simp [h]

private theorem ite_of_not {α : Type*} {c : Prop} [Decidable c] (h : ¬ c) (a b : α) :
    (if c then a else b) = b := by simp [h]

namespace Side

variable [CommRing K] (A : Side K I V)

/-- Keep a step that starts below level `h` only if it has length one. -/
def trim (h : ℕ) : Side K I V where
  level := A.level
  pos := A.pos
  external v i := if 0 < h → A.level v = 1 then A.external v i else 0
  edge v u := if A.level u < h → A.level u + 1 = A.level v then A.edge v u else 0
  earlier v u hne := by
    by_cases c : A.level u < h → A.level u + 1 = A.level v
    · rw [ite_of c] at hne
      exact A.earlier v u hne
    · rw [ite_of_not c] at hne
      exact absurd rfl hne

theorem trim_zero : A.trim 0 = A := by
  cases A
  simp [trim]

end Side

namespace Net

variable [CommRing K] (G : Net K I O V d)

/-- Keep a wire that starts below level `h` only if it joins consecutive
levels. Inputs have level `0` and outputs level `d`. -/
def trim (h : ℕ) : Net K I O V d where
  depth := G.depth
  forward := G.forward.trim h
  below := G.below
  sink o v := if G.forward.level v < h → G.forward.level v + 1 = d then G.sink o v else 0
  direct o i := if 0 < h → d = 1 then G.direct o i else 0

theorem trim_zero : G.trim 0 = G := by
  cases G with
  | mk depth forward below sink direct =>
    simp [trim, Side.trim_zero]

theorem trim_top (hd : 2 ≤ d) : G.trim (d-1) = G.adjacent := by
  unfold trim adjacent Side.trim Side.adjacent
  congr 1
  · congr 1
    · funext v i
      have := G.forward.pos v
      by_cases c : G.forward.level v = 1
      · have : 0 < d - 1 → G.forward.level v = 1 := fun _ => c
        rw [ite_of this, ite_of c]
      · have : ¬ (0 < d - 1 → G.forward.level v = 1) := by omega
        rw [ite_of_not this, ite_of_not c]
    · funext v u
      by_cases z : G.forward.edge v u = 0
      · simp [z]
      · have lt := G.forward.earlier v u z
        have := G.below v
        by_cases c : G.forward.level u + 1 = G.forward.level v
        · have : G.forward.level u < d - 1 → G.forward.level u + 1 = G.forward.level v :=
            fun _ => c
          rw [ite_of this, ite_of c]
        · have : ¬ (G.forward.level u < d - 1 → G.forward.level u + 1 = G.forward.level v) := by
            omega
          rw [ite_of_not this, ite_of_not c]
  · funext o v
    have := G.below v
    by_cases c : G.forward.level v + 1 = d
    · have : G.forward.level v < d - 1 → G.forward.level v + 1 = d := fun _ => c
      rw [ite_of this, ite_of c]
    · have : ¬ (G.forward.level v < d - 1 → G.forward.level v + 1 = d) := by omega
      rw [ite_of_not this, ite_of_not c]
  · funext o i
    have : ¬ (0 < d - 1 → d = 1) := by omega
    rw [ite_of_not this]
    rfl

/-- The paths that skip some level, sorted by the first level they skip. -/
theorem transfer_split (hd : 2 ≤ d) (U : Finset V) :
    G.transfer U = G.adjacent.transfer U +
      ∑ i ∈ range (d-1), ((G.trim i).transfer U - (G.trim (i+1)).transfer U) := by
  rw [Finset.sum_range_sub' (fun i => (G.trim i).transfer U), G.trim_zero, G.trim_top hd]
  abel

section Count

variable [DecidableEq K] [Fintype I] [Fintype O]

private theorem nnz_ite_le {X : Type*} [Fintype X] (x : X → K) (c c' : X → Prop)
    [DecidablePred c] [DecidablePred c'] (imp : ∀ j, c' j → c j) :
    nnz (fun j => if c' j then x j else 0) ≤ nnz (fun j => if c j then x j else 0) := by
  apply card_le_card
  intro j hj
  rw [mem_nz] at hj ⊢
  by_cases h' : c' j
  · rw [ite_of (imp j h')]
    rw [ite_of h'] at hj
    exact hj
  · rw [ite_of_not h'] at hj
    exact absurd rfl hj

/-- Imposing the condition on one more level removes wires. -/
theorem wires_trim_succ (U : Finset V) (i : ℕ) :
    (G.trim (i+1)).wires U ≤ (G.trim i).wires U := by
  unfold wires bypass inside
  apply Nat.add_le_add
  · apply sum_le_sum
    intro o _
    exact nnz_ite_le (G.direct o) (fun _ => 0 < i → d = 1) (fun _ => 0 < i+1 → d = 1)
      (fun _ h hi => h (by omega))
  · apply sum_le_sum
    intro v _
    apply Nat.add_le_add
    · unfold Side.degree
      apply Nat.add_le_add
      · exact nnz_ite_le (G.forward.external v) (fun _ => 0 < i → G.forward.level v = 1)
          (fun _ => 0 < i+1 → G.forward.level v = 1) (fun _ h hi => h (by omega))
      · apply card_le_card
        intro u hu
        rw [Side.parents, mem_filter] at hu ⊢
        dsimp only [trim, Side.trim] at hu ⊢
        refine ⟨hu.1, ?_⟩
        by_cases c : G.forward.level u < i + 1 → G.forward.level u + 1 = G.forward.level v
        · have c' : G.forward.level u < i → G.forward.level u + 1 = G.forward.level v :=
            fun h => c (by omega)
          rw [ite_of c']
          rw [ite_of c] at hu
          exact hu.2
        · rw [ite_of_not c] at hu
          exact absurd rfl hu.2
    · exact nnz_ite_le (fun o => G.sink o v)
        (fun _ => G.forward.level v < i → G.forward.level v + 1 = d)
        (fun _ => G.forward.level v < i+1 → G.forward.level v + 1 = d)
        (fun _ h hi => h (by omega))

/-- The wires that start at level `i` and skip level `i+1`. -/
def skips (U : Finset V) (i : ℕ) : ℕ := (G.trim i).wires U - (G.trim (i+1)).wires U

theorem sum_skips (hd : 2 ≤ d) (U : Finset V) :
    (∑ i ∈ range (d-1), (G.skips U i : ℝ)) = (G.wires U : ℝ) - G.adjacent.wires U := by
  have e : ∀ i, (G.skips U i : ℝ) = (G.trim i).wires U - (G.trim (i+1)).wires U := by
    intro i
    rw [skips, Nat.cast_sub (G.wires_trim_succ U i)]
  simp_rw [e]
  rw [Finset.sum_range_sub' (fun i => ((G.trim i).wires U : ℝ)), G.trim_zero, G.trim_top hd]

end Count

section Price

variable [DecidableEq K] [Fintype I] [Fintype O] [DecidableEq V]

theorem value_sum_le (p : TensorPrice K ℝ d) {ι : Type*} (s : Finset ι)
    (f : ι → Matrix O I K) : p.value (∑ i ∈ s, f i) ≤ ∑ i ∈ s, p.value (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [p.unit.zero]
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (p.unit.add _ _).trans (add_le_add le_rfl ih)

/-- **First skipped level.** If the paths whose first skipped level is `i+1`
satisfy the local bound, which charges them to the `skips U i` wires that
start at level `i` and skip level `i+1`, then the circuit loses at most
`(d-1)^2 (N S^(d-2))^(1/(d-1))` against the layered bound. -/
theorem price_first_skip (hd : 2 ≤ d) (p : TensorPrice K ℝ d) (U : Finset V)
    (local_bound : ∀ i ∈ range (d-1),
      p.value ((G.trim i).transfer U - (G.trim (i+1)).transfer U) ^ d ≤
        (G.skips U i : ℝ) * ((Fintype.card O : ℝ) * (G.wires U : ℝ)^(d-2))) :
    (d : ℝ) * p.value (G.transfer U) ≤ (G.wires U : ℝ) +
      ((d-1 : ℕ) : ℝ)^2 *
        ((Fintype.card O : ℝ) * (G.wires U : ℝ)^(d-2)) ^ (1 / ((d-1 : ℕ) : ℝ)) := by
  apply FirstSkip.first_missing_deficit d hd (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (fun i => p.value ((G.trim i).transfer U - (G.trim (i+1)).transfer U))
    (fun i => (G.skips U i : ℝ)) (fun _ _ => p.unit.pos _) (fun _ _ => Nat.cast_nonneg _)
    local_bound (A := p.value (G.adjacent.transfer U))
  · rw [G.transfer_split hd U]
    exact (p.unit.add _ _).trans (add_le_add le_rfl (value_sum_le p _ _))
  · rw [G.sum_skips hd U]
    have := G.adjacent.price_layered p G.isLayered_adjacent U
    linarith

/-- The same with the local bound reduced, by interpolation and
`rank ≤ N`, to a bound at depth `d-1`: the remaining step is to show that
the paths whose first skipped level is `i+1` have price at most
`(skips U i) S^(d-2)` at depth `d-1`. -/
theorem price_first_skip_of_short [Nontrivial K] (hd : 2 ≤ d) (p : TensorPrice K ℝ d)
    (U : Finset V) {ψ : Matrix O I K → ℝ} (hψ : ∀ M, 0 ≤ ψ M)
    (interpolate : ∀ M : Matrix O I K, p.value M ^ d ≤ (M.rank : ℝ) * ψ M ^ (d-1))
    (short : ∀ i ∈ range (d-1),
      ψ ((G.trim i).transfer U - (G.trim (i+1)).transfer U) ^ (d-1) ≤
        (G.skips U i : ℝ) * (G.wires U : ℝ)^(d-2)) :
    (d : ℝ) * p.value (G.transfer U) ≤ (G.wires U : ℝ) +
      ((d-1 : ℕ) : ℝ)^2 *
        ((Fintype.card O : ℝ) * (G.wires U : ℝ)^(d-2)) ^ (1 / ((d-1 : ℕ) : ℝ)) := by
  apply G.price_first_skip hd p U
  intro i hi
  set B := (G.trim i).transfer U - (G.trim (i+1)).transfer U
  calc p.value B ^ d ≤ (B.rank : ℝ) * ψ B ^ (d-1) := interpolate B
    _ ≤ (Fintype.card O : ℝ) * ((G.skips U i : ℝ) * (G.wires U : ℝ)^(d-2)) :=
        mul_le_mul (Nat.cast_le.mpr B.rank_le_card_height) (short i hi)
          (pow_nonneg (hψ _) _) (Nat.cast_nonneg _)
    _ = (G.skips U i : ℝ) * ((Fintype.card O : ℝ) * (G.wires U : ℝ)^(d-2)) := by ring

end Price

end Net

end FourierEndpoint.WireNetwork
