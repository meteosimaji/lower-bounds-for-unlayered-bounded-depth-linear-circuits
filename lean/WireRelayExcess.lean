import WireRelayCount
import WireCut

/-! Interior skips. After the relay chains, every wire that skips a level
joins two original interior vertices, so the cut bound charges only the
levels skipped by such wires. -/
namespace FourierEndpoint.WireNetwork.Net
open Finset

universe u v w
variable {K : Type*} {I : Type u} {O : Type v} {V : Type w}
  [CommRing K] [DecidableEq I] [DecidableEq O] {d : ℕ}
variable (G : Net K I O V d)

/-- A wire of the relay circuit joins two original vertices or is adjacent. -/
theorem relay_edge_cases (x y : RelayVertex I O V d) (ne : G.relay.forward.edge y x ≠ 0) :
    (∃ u v, x = .inl u ∧ y = .inl v) ∨
      G.relay.forward.level x + 1 = G.relay.forward.level y := by
  rcases x with u|p'|q' <;> rcases y with v|p|q <;>
    simp only [relay, relayEdge, relayLevel] at ne ⊢
  · exact .inl ⟨u, v, rfl, rfl⟩
  all_goals first
    | exact absurd rfl ne
    | (right; split_ifs at ne with c
       · omega
       · exact absurd rfl ne)

/-- The levels skipped by wires between two interior vertices. -/
def interiorExcess [Fintype V] [DecidableEq V] [DecidableEq K] (U : Finset V) : ℕ :=
  ∑ u : V, ∑ v : V, if (if u ∈ U ∧ v ∈ U then G.forward.edge v u else 0) ≠ 0 then
    G.forward.level v - G.forward.level u - 1 else 0

variable [Fintype I] [Fintype O] [Fintype V] [DecidableEq V] [DecidableEq K]

theorem relay_excess (U : Finset V) :
    G.relay.excess (relayActive U) = G.interiorExcess U := by
  rw [excess, Fintype.sum_prod_type, Fintype.sum_sum_type]
  have hA : ∑ i : I, ∑ t : RelayVertex I O V d ⊕ O,
      (if G.relay.padWeight (relayActive U) (.inl i, t) ≠ 0 then
        G.relay.padEnd t - G.relay.padStart (.inl i : I ⊕ RelayVertex I O V d) - 1 else 0) = 0 := by
    apply sum_eq_zero; intro i _; apply sum_eq_zero; intro t _
    split_ifs with h
    · rcases t with x | o
      · have hx : G.relay.forward.external x i ≠ 0 := by
          intro c; apply h; simp [padWeight, c]
        have := G.relay_source_level x i hx
        simp [padEnd, padStart, this]
      · exfalso; apply h; simp [padWeight, G.relay_direct]
    · rfl
  have hD : ∀ x : RelayVertex I O V d, ∑ o : O,
      (if G.relay.padWeight (relayActive U) (.inr x, .inr o) ≠ 0 then
        G.relay.padEnd (.inr o : RelayVertex I O V d ⊕ O) - G.relay.padStart (.inr x : I ⊕ _) - 1
        else 0) = 0 := by
    intro x; apply sum_eq_zero; intro o _
    split_ifs with h
    · have hx : G.relay.sink o x ≠ 0 := by
        intro c; apply h; simp [padWeight, c]
      have := G.relay_sink_level o x hx
      simp only [padEnd, padStart]; omega
    · rfl
  have hC : ∀ x y : RelayVertex I O V d,
      (if G.relay.padWeight (relayActive U) (.inr x, .inl y) ≠ 0 then
        G.relay.padEnd (.inl y : RelayVertex I O V d ⊕ O) - G.relay.padStart (.inr x : I ⊕ _) - 1
        else 0) =
      match x, y with
      | .inl u, .inl v => if (if u ∈ U ∧ v ∈ U then G.forward.edge v u else 0) ≠ 0 then
          G.forward.level v - G.forward.level u - 1 else 0
      | _, _ => 0 := by
    intro x y
    have zero : ¬(∃ u v, x = .inl u ∧ y = .inl v) →
        (if G.relay.padWeight (relayActive U) (.inr x, .inl y) ≠ 0 then
          G.relay.padEnd (.inl y : RelayVertex I O V d ⊕ O) -
            G.relay.padStart (.inr x : I ⊕ RelayVertex I O V d) - 1 else 0) = 0 := by
      intro no
      split_ifs with h
      · have he : G.relay.forward.edge y x ≠ 0 := by
          intro c; apply h; simp [padWeight, c]
        rcases G.relay_edge_cases x y he with o | a
        · exact absurd o no
        · simp only [padEnd, padStart]; omega
      · rfl
    rcases x with u | p' <;> rcases y with v | p
    · simp [padWeight, padEnd, padStart, relayActive, relay, relayEdge, relayLevel]
    all_goals exact zero (by rintro ⟨_, _, h1, h2⟩; cases h1 <;> cases h2)
  rw [hA, zero_add]
  have split : ∀ x : RelayVertex I O V d,
      ∑ t : RelayVertex I O V d ⊕ O,
        (if G.relay.padWeight (relayActive U) (.inr x, t) ≠ 0 then
          G.relay.padEnd t - G.relay.padStart (.inr x : I ⊕ RelayVertex I O V d) - 1 else 0) =
      ∑ y : RelayVertex I O V d,
        (if G.relay.padWeight (relayActive U) (.inr x, .inl y) ≠ 0 then
          G.relay.padEnd (.inl y : RelayVertex I O V d ⊕ O) -
            G.relay.padStart (.inr x : I ⊕ RelayVertex I O V d) - 1 else 0) := by
    intro x
    rw [Fintype.sum_sum_type, hD x, add_zero]
  rw [sum_congr rfl (fun x _ => split x)]
  simp only [hC]
  rw [Fintype.sum_sum_type]
  simp only [Fintype.sum_sum_type, sum_const_zero, add_zero]
  rfl


/-- The number of wires that skip a level between two interior vertices. -/
def interiorSkips (U : Finset V) : ℕ :=
  ∑ u : V, ∑ v : V, if (if u ∈ U ∧ v ∈ U then G.forward.edge v u else 0) ≠ 0 ∧
    G.forward.level u + 1 < G.forward.level v then 1 else 0

omit [DecidableEq I] [DecidableEq O] [Fintype I] [Fintype O] in
theorem interiorExcess_le (U : Finset V) :
    G.interiorExcess U ≤ (d - 3) * G.interiorSkips U := by
  unfold interiorExcess interiorSkips
  rw [mul_sum]
  apply sum_le_sum; intro u _
  rw [mul_sum]
  apply sum_le_sum; intro v _
  have hu := G.forward.pos u
  have hv := G.below v
  by_cases a : G.forward.level u + 1 < G.forward.level v
  · simp only [a, and_true]
    split_ifs <;> omega
  · simp only [a, and_false, ↓reduceIte, mul_zero]
    split_ifs <;> omega

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Archimedean R]
  [Nontrivial K]

/-- **Additive bound with interior skips.** Every circuit of depth `d ≥ 3`
satisfies `d φ(M) ≤ S + (d-2)(|I|+N) + E`, where `E` is the number of
levels skipped by wires between two interior vertices. -/
theorem price_interior (hd : 3 ≤ d) (p : TensorPrice K R d) (U : Finset V) :
    (d : R) * p.value (G.transfer U) ≤
      (G.wires U : R) + ((d-2 : ℕ) : R) * (Fintype.card I + Fintype.card O) +
        (G.interiorExcess U : R) := by
  have h := G.relay.price_excess (by omega) p (relayActive U)
  rw [G.relay_transfer hd, G.relay_wires hd, G.relay_excess] at h
  simpa only [Nat.cast_add, Nat.cast_mul] using h

end FourierEndpoint.WireNetwork.Net
