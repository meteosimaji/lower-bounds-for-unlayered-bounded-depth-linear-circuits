import WireAmplify

/-! Explicit edge-labelled relay padding of a finite acyclic network.
A relay is indexed by one original wire and its intermediate level.
Only the first segment carries the old weight; subsequent segments
carry one. The outer level tests make the new network layered. -/
namespace FourierEndpoint.WireNetwork
open Finset

variable {K I O V : Type*} {d : ℕ}

abbrev PadEdge (I O V : Type*) := (I ⊕ V) × (V ⊕ O)
abbrev PadRelay (I O V : Type*) (d : ℕ) := PadEdge I O V × Fin (d-1)
abbrev PadVertex (I O V : Type*) (d : ℕ) := V ⊕ PadRelay I O V d

namespace Net
variable [CommRing K] [DecidableEq K] [DecidableEq I] [DecidableEq O] [DecidableEq V]
    (G : Net K I O V d)

def padStart : I ⊕ V → ℕ
  | .inl _ => 0
  | .inr v => G.forward.level v

def padEnd : V ⊕ O → ℕ
  | .inl v => G.forward.level v
  | .inr _ => d

def padWeight (U : Finset V) : PadEdge I O V → K
  | (.inl i,.inl v) => if v ∈ U then G.forward.external v i else 0
  | (.inr u,.inl v) => if u ∈ U ∧ v ∈ U then G.forward.edge v u else 0
  | (.inr u,.inr o) => if u ∈ U then G.sink o u else 0
  | (.inl i,.inr o) => G.direct o i

def padRelayLevel (r : PadRelay I O V d) : ℕ := r.2.val + 1

def padLive (U : Finset V) (r : PadRelay I O V d) : Prop :=
  G.padWeight U r.1 ≠ 0 ∧ G.padStart r.1.1 < padRelayLevel r ∧ padRelayLevel r < G.padEnd r.1.2

instance decPadLive (U : Finset V) (r : PadRelay I O V d) : Decidable (G.padLive U r) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def padLevel : PadVertex I O V d → ℕ
  | .inl v => G.forward.level v
  | .inr r => padRelayLevel r

omit [DecidableEq K] [DecidableEq I] [DecidableEq O] [DecidableEq V] in
theorem padLevel_pos (v : PadVertex I O V d) : 0 < G.padLevel v := by
  cases v with
  | inl v => exact G.forward.pos v
  | inr r => simp [padLevel,padRelayLevel]

omit [DecidableEq K] [DecidableEq I] [DecidableEq O] [DecidableEq V] in
theorem padLevel_below (v : PadVertex I O V d) : G.padLevel v < d := by
  cases v with
  | inl v => exact G.below v
  | inr r =>
    have h := r.2.isLt
    change r.2.val + 1 < d
    omega

def padExternalRaw (U : Finset V) : PadVertex I O V d → I → K
  | .inl v,i => G.padWeight U (.inl i,.inl v)
  | .inr r,i => if G.padLive U r ∧ r.1.1 = .inl i then G.padWeight U r.1 else 0

def padEdgeRaw (U : Finset V) : PadVertex I O V d → PadVertex I O V d → K
  | .inl v,.inl u => G.padWeight U (.inr u,.inl v)
  | .inl v,.inr r => if G.padLive U r ∧ r.1.2 = .inl v then 1 else 0
  | .inr r,.inl u => if G.padLive U r ∧ r.1.1 = .inr u then G.padWeight U r.1 else 0
  | .inr r,.inr s => if G.padLive U r ∧ G.padLive U s ∧ r.1 = s.1 then 1 else 0

def padSinkRaw (U : Finset V) : O → PadVertex I O V d → K
  | o,.inl v => G.padWeight U (.inr v,.inr o)
  | o,.inr r => if G.padLive U r ∧ r.1.2 = .inr o then 1 else 0

def pad (U : Finset V) : Net K I O (PadVertex I O V d) d where
  depth := G.depth
  forward := {
    level := G.padLevel
    pos := G.padLevel_pos
    external := fun v i => if G.padLevel v = 1 then G.padExternalRaw U v i else 0
    edge := fun v u => if G.padLevel u + 1 = G.padLevel v then G.padEdgeRaw U v u else 0
    earlier := by
      intro v u h
      by_contra ne
      have he : ¬ G.padLevel u + 1 = G.padLevel v := by omega
      simp [he] at h
  }
  below := G.padLevel_below
  sink := fun o v => if G.padLevel v + 1 = d then G.padSinkRaw U o v else 0
  direct := 0

theorem pad_first (U : Finset V) : (G.pad U).forward.Steps where
  source v i ne := by
    change (if G.padLevel v = 1 then _ else 0) ≠ _ at ne
    by_contra h
    change G.padLevel v ≠ 1 at h
    simp [h] at ne
  step v u ne := by
    change (if G.padLevel u + 1 = G.padLevel v then _ else 0) ≠ _ at ne
    by_contra h
    change G.padLevel u + 1 ≠ G.padLevel v at h
    simp [h] at ne

theorem pad_last (U : Finset V) : (G.pad U).backward.Steps where
  source v o ne := by
    change (if G.padLevel v + 1 = d then _ else 0) ≠ _ at ne
    have h : G.padLevel v + 1 = d := by
      by_contra h
      simp [h] at ne
    change d-G.padLevel v = 1
    omega
  step v u ne := by
    change (if G.padLevel v + 1 = G.padLevel u then _ else 0) ≠ _ at ne
    have h : G.padLevel v + 1 = G.padLevel u := by
      by_contra h
      simp [h] at ne
    have hu := G.padLevel_below u
    have hv := G.padLevel_below v
    change d-G.padLevel u + 1 = d-G.padLevel v
    omega

theorem pad_layered (U : Finset V) : (G.pad U).Layered :=
  ⟨G.pad_first U,G.pad_last U,rfl⟩

omit [DecidableEq K] [DecidableEq I] [DecidableEq O] in
/-- Nonzero original wires are strictly forward (including endpoint
wires), so the intermediate levels really lie between their ends. -/
theorem padWeight_forward (U : Finset V) (e : PadEdge I O V)
    (h : G.padWeight U e ≠ 0) : G.padStart e.1 < G.padEnd e.2 := by
  rcases e with ⟨s,t⟩
  cases s with
  | inl i =>
    cases t with
    | inl v => exact G.forward.pos v
    | inr o => exact G.depth
  | inr u =>
    cases t with
    | inl v =>
      have he : G.forward.edge v u ≠ 0 := by
        by_contra he
        simp [padWeight,he] at h
      exact G.forward.earlier v u he
    | inr o => exact G.below u

omit [DecidableEq I] [DecidableEq O] [DecidableEq V] in
theorem padRelay_unique {r s : PadRelay I O V d}
    (he : r.1 = s.1) (hl : padRelayLevel r = padRelayLevel s) : r = s := by
  apply Prod.ext he
  apply Fin.ext
  change r.2.val + 1 = s.2.val + 1 at hl
  omega

end Net
end FourierEndpoint.WireNetwork
