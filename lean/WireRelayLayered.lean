import WireRelayCount

/-! Circuits without interior skips. If every wire that skips a level
touches an input or an output, the relay circuit is layered, so the
additive error is `(d-2)(|I|+N)`. -/
namespace FourierEndpoint.WireNetwork.Net
open Finset

universe u v w
variable {K : Type*} {I : Type u} {O : Type v} {V : Type w}
  [CommRing K] [DecidableEq I] [DecidableEq O] {d : ℕ}
variable (G : Net K I O V d)

/-- Every wire between two interior vertices joins consecutive levels. -/
def NoInteriorSkip : Prop :=
  ∀ v u, G.forward.edge v u ≠ 0 → G.forward.level u + 1 = G.forward.level v

variable {G}

theorem relay_steps (h : G.NoInteriorSkip) : G.relay.forward.Steps where
  source := G.relay_source_level
  step := by
    intro x y ne
    rcases x with v|p'|q' <;> rcases y with u|p|q <;>
      simp only [relay, relayEdge, relayLevel] at ne ⊢
    · exact h v u ne
    · split_ifs at ne with c
      · omega
      · exact absurd rfl ne
    · exact absurd rfl ne
    · exact absurd rfl ne
    · split_ifs at ne with c
      · omega
      · exact absurd rfl ne
    · exact absurd rfl ne
    · split_ifs at ne with c
      · omega
      · exact absurd rfl ne
    · split_ifs at ne with c
      · omega
      · exact absurd rfl ne
    · split_ifs at ne with c
      · omega
      · exact absurd rfl ne

theorem relay_layered (h : G.NoInteriorSkip) : G.relay.Layered where
  first := relay_steps h
  last := {
    source := by
      intro x o ne
      have e := G.relay_sink_level o x ne
      change d - G.relay.forward.level x = 1
      omega
    step := by
      intro x y ne
      have e := (relay_steps h).step y x ne
      have hx := G.relay.below x
      have hy := G.relay.below y
      change d - G.relay.forward.level y + 1 = d - G.relay.forward.level x
      omega
  }
  nodirect := rfl

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Archimedean R]
  [DecidableEq K] [Nontrivial K] [Fintype I] [Fintype O] [DecidableEq V]

/-- **Additive error without interior skips.** If every wire that skips a
level touches an input or an output, then
`d φ(M) ≤ S + (d-2)(|I| + N)`. -/
theorem price_no_interior (hd : 3 ≤ d) (h : G.NoInteriorSkip) (p : TensorPrice K R d)
    (U : Finset V) :
    (d : R) * p.value (G.transfer U) ≤
      (G.wires U : R) + ((d-2 : ℕ) : R) * (Fintype.card I + Fintype.card O) := by
  have hl := G.relay.price_layered p (relay_layered h) (relayActive (I:=I) (O:=O) (d:=d) U)
  rw [G.relay_transfer hd, G.relay_wires hd] at hl
  simpa only [Nat.cast_add, Nat.cast_mul] using hl

end FourierEndpoint.WireNetwork.Net
