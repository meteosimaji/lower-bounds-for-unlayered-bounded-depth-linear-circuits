import WirePad

namespace FourierEndpoint.WireNetwork

open Finset
variable {K I O V : Type*} {d : ℕ}

inductive PadPoint (I O V : Type*) (d : ℕ) where
  | source : I → PadPoint I O V d
  | original : V → PadPoint I O V d
  | relay : PadRelay I O V d → PadPoint I O V d
  | output : O → PadPoint I O V d

namespace Net

variable [CommRing K] [DecidableEq K] [DecidableEq I] [DecidableEq O] [DecidableEq V]
  (G : Net K I O V d)

def padSourcePoint (e : PadEdge I O V) : PadPoint I O V d :=
  match e.1 with
  | .inl i => .source i
  | .inr v => .original v

def padTargetPoint (e : PadEdge I O V) : PadPoint I O V d :=
  match e.2 with
  | .inl v => .original v
  | .inr o => .output o

def padVertexPoint : PadVertex I O V d → PadPoint I O V d
  | .inl v => .original v
  | .inr r => .relay r

/-- Representation of an original edge at a particular layer. -/
def padAt (e : PadEdge I O V) (k : ℕ) (p : PadPoint I O V d) : Prop :=
  (k = G.padStart e.1 ∧ p = padSourcePoint e) ∨
    (k = G.padEnd e.2 ∧ p = padTargetPoint e) ∨
    ∃ r : PadRelay I O V d, r.1 = e ∧ padRelayLevel r = k ∧
       G.padStart e.1 < k ∧ k < G.padEnd e.2 ∧ p = .relay r

omit [DecidableEq K] [DecidableEq I] [DecidableEq O] [DecidableEq V] in
theorem padAt_unique (e : PadEdge I O V) (k : ℕ)
    (h : G.padStart e.1 < G.padEnd e.2) {p q : PadPoint I O V d}
    (hp : G.padAt e k p) (hq : G.padAt e k q) : p = q := by
  rcases hp with ⟨hs,hp⟩ | ⟨ht,hp⟩ | ⟨r,hr,hl,ha,hb,hp⟩ <;>
    rcases hq with ⟨hs',hq⟩ | ⟨ht',hq⟩ | ⟨s,hs,hl',ha',hb',hq⟩
  · exact hp.trans hq.symm
  · omega
  · omega
  · omega
  · exact hp.trans hq.symm
  · omega
  · omega
  · omega
  · have eq : r = s := padRelay_unique (hr.trans hs.symm) (hl.trans hl'.symm)
    rw [hp,hq,eq]

omit [DecidableEq K] [DecidableEq I] [DecidableEq O] [DecidableEq V] in
theorem padAt_start (e : PadEdge I O V) : G.padAt e (G.padStart e.1) (padSourcePoint e) :=
  Or.inl ⟨rfl,rfl⟩

omit [DecidableEq K] [DecidableEq I] [DecidableEq O] [DecidableEq V] in
theorem padAt_end (e : PadEdge I O V) : G.padAt e (G.padEnd e.2) (padTargetPoint e) :=
  Or.inr (Or.inl ⟨rfl,rfl⟩)

omit [DecidableEq K] [DecidableEq I] [DecidableEq O] in
theorem padAt_relay (U : Finset V) (r : PadRelay I O V d) (h : G.padLive U r) :
    G.padAt r.1 (padRelayLevel r) (.relay r) :=
  Or.inr (Or.inr ⟨r,rfl,rfl,h.2.1,h.2.2,rfl⟩)

theorem padExternal_trace (U : Finset V) (v : PadVertex I O V d) (i : I)
    (h : (G.pad U).forward.external v i ≠ 0) :
    ∃ e : PadEdge I O V, G.padWeight U e ≠ 0 ∧
      G.padAt e 0 (.source i) ∧ G.padAt e 1 (padVertexPoint v) := by
  have hl := (G.pad_first U).source v i h
  cases v with
  | inl v =>
    have hv : G.forward.level v = 1 := hl
    change (if G.forward.level v = 1 then G.padWeight U (.inl i,.inl v) else 0) ≠ 0 at h
    rw [ite_eq_left hv] at h
    refine ⟨(.inl i,.inl v),h,Or.inl ⟨rfl,rfl⟩,Or.inr (Or.inl ⟨?_,rfl⟩)⟩
    exact hv.symm
  | inr r =>
    have hv : padRelayLevel r = 1 := hl
    change (if padRelayLevel r = 1 then G.padExternalRaw U (.inr r) i else 0) ≠ 0 at h
    rw [ite_eq_left hv] at h
    have hlive : G.padLive U r ∧ r.1.1 = .inl i := by
      by_contra hn
      simp [padExternalRaw,hn] at h
    refine ⟨r.1,hlive.1.1,Or.inl ⟨?_,?_⟩,?_⟩
    · rw [hlive.2]; rfl
    · simp [padSourcePoint,hlive.2]
    · have ha := hlive.1.2.1
      have hb := hlive.1.2.2
      exact Or.inr (Or.inr ⟨r,rfl,hv,by omega,by omega,rfl⟩)

theorem padSink_trace (U : Finset V) (o : O) (v : PadVertex I O V d)
    (h : (G.pad U).sink o v ≠ 0) :
    ∃ e : PadEdge I O V, G.padWeight U e ≠ 0 ∧
      G.padAt e (d-1) (padVertexPoint v) ∧ G.padAt e d (.output o) := by
  have hl : G.padLevel v + 1 = d := by
    by_contra hn
    simp [pad,hn] at h
  cases v with
  | inl v =>
    have hv : G.forward.level v + 1 = d := hl
    change (if G.forward.level v + 1 = d then G.padWeight U (.inr v,.inr o) else 0) ≠ 0 at h
    rw [ite_eq_left hv] at h
    refine ⟨(.inr v,.inr o),h,Or.inl ⟨?_,rfl⟩,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
    change d-1=G.forward.level v
    omega
  | inr r =>
    have hv : padRelayLevel r + 1 = d := hl
    change (if padRelayLevel r + 1 = d then G.padSinkRaw U o (.inr r) else 0) ≠ 0 at h
    rw [ite_eq_left hv] at h
    have hlive : G.padLive U r ∧ r.1.2 = .inr o := by
      by_contra hn
      simp [padSinkRaw,hn] at h
    refine ⟨r.1,hlive.1.1,?_,Or.inr (Or.inl ⟨?_,?_⟩)⟩
    · have ha := hlive.1.2.1
      have hb := hlive.1.2.2
      exact Or.inr (Or.inr ⟨r,rfl,by omega,by omega,by omega,rfl⟩)
    · rw [hlive.2]; rfl
    · simp [padTargetPoint,hlive.2]

end Net
end FourierEndpoint.WireNetwork
