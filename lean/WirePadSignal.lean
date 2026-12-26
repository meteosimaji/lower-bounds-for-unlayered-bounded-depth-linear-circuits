import WirePad

namespace FourierEndpoint.WireNetwork
open Finset
variable {K I O V : Type*} {d : ℕ}

namespace Net
variable [CommRing K] [Nontrivial K] [DecidableEq K] [DecidableEq I] [DecidableEq O] [DecidableEq V]
  [Fintype V] [Fintype I] [Fintype O] (G : Net K I O V d)

def padSourceValue (U : Finset V) (i : I) : I ⊕ V → K
  | .inl j => if j = i then 1 else 0
  | .inr v => G.forward.signal U v i

def padExpected (U : Finset V) (i : I) : PadVertex I O V d → K
  | .inl v => if v ∈ U then G.forward.signal U v i else 0
  | .inr r => if G.padLive U r then G.padWeight U r.1 * G.padSourceValue U i r.1.1 else 0

theorem padRelay_recurrence (U : Finset V) (i : I) (r : PadRelay I O V d) :
    G.padExpected U i (.inr r) = (G.pad U).forward.external (.inr r) i +
      ∑ u : PadVertex I O V d, (G.pad U).forward.edge (.inr r) u * G.padExpected U i u := by
  classical
  by_cases live : G.padLive U r
  · by_cases first : G.padStart r.1.1 + 1 = padRelayLevel r
    · cases src : r.1.1 with
      | inl j =>
        have hlevel : padRelayLevel r = 1 := by
          simpa [padStart,src] using first.symm
        have zeroEdge (u : PadVertex I O V d) : (G.pad U).forward.edge (.inr r) u = 0 := by
          have h := G.padLevel_pos u
          have ne : G.padLevel u + 1 ≠ padRelayLevel r := by omega
          change (if G.padLevel u + 1 = padRelayLevel r then _ else 0) = 0
          rw [ite_eq_right ne]
        simp only [zeroEdge,zero_mul,sum_const_zero,add_zero]
        simp [padExpected,padSourceValue,pad,padLevel,padExternalRaw,live,src,hlevel]
      | inr v =>
        have hlevel : G.forward.level v + 1 = padRelayLevel r := by
          simpa [padStart,src] using first
        have one : padRelayLevel r ≠ 1 := by
          have h := G.forward.pos v
          omega
        have active : v ∈ U := by
          have hw := live.1
          rcases he : r.1 with ⟨s,t⟩
          rw [he] at src
          simp only at src
          subst s
          rw [he] at hw
          cases t <;> by_contra hn <;> simp [padWeight,hn] at hw
        have sumEq : (∑ u : PadVertex I O V d, (G.pad U).forward.edge (.inr r) u * G.padExpected U i u) =
          (G.pad U).forward.edge (.inr r) (.inl v) * G.padExpected U i (.inl v) := by
          apply sum_eq_single (Sum.inl v)
          · intro u _ hu
            cases u with
            | inl w =>
              have hne : r.1.1 ≠ .inr w := by
                intro e
                have h := Sum.inr.inj (src.symm.trans e)
                subst w
                exact hu rfl
              simp [pad,padLevel,padEdgeRaw,hne]
            | inr s =>
              by_cases h : (G.pad U).forward.edge (.inr r) (.inr s) = 0
              · simp [h]
              exfalso
              have hz : padRelayLevel s + 1 = padRelayLevel r ∧ G.padLive U s ∧ r.1 = s.1 := by
                simpa [pad,padLevel,padEdgeRaw,live] using h
              have hs := hz.2.1.2.1
              rw [← hz.2.2, src] at hs
              change G.forward.level v < padRelayLevel s at hs
              omega
          · simp
        rw [sumEq]
        simp [padExpected,padSourceValue,pad,padLevel,padExternalRaw,padEdgeRaw,live,src,hlevel,one,active]
    · have hstart := live.2.1
      have hn : 1 < padRelayLevel r := by omega
      have hnval : 0 < r.2.val := by
        unfold padRelayLevel at hn
        omega
      let s : PadRelay I O V d := (r.1, ⟨r.2.val-1, by have h := r.2.isLt; omega⟩)
      have hsstep : padRelayLevel s + 1 = padRelayLevel r := by
        change (r.2.val-1)+1+1 = r.2.val+1
        omega
      have slive : G.padLive U s := by
        have hend := live.2.2
        exact ⟨live.1, by change G.padStart r.1.1 < padRelayLevel s; omega,
          by change padRelayLevel s < G.padEnd r.1.2; omega⟩
      have sumEq : (∑ u : PadVertex I O V d, (G.pad U).forward.edge (.inr r) u * G.padExpected U i u) =
          (G.pad U).forward.edge (.inr r) (.inr s) * G.padExpected U i (.inr s) := by
        apply sum_eq_single (Sum.inr s)
        · intro u _ hu
          cases u with
          | inl v =>
            by_cases h : (G.pad U).forward.edge (.inr r) (.inl v) = 0
            · simp [h]
            exfalso
            have hz : G.forward.level v + 1 = padRelayLevel r ∧ r.1.1 = .inr v ∧ G.padWeight U r.1 ≠ 0 := by
              simpa [pad,padLevel,padEdgeRaw,live] using h
            apply first
            simpa [padStart,hz.2.1] using hz.1
          | inr t =>
            by_cases h : (G.pad U).forward.edge (.inr r) (.inr t) = 0
            · simp [h]
            exfalso
            have hz : padRelayLevel t + 1 = padRelayLevel r ∧ G.padLive U t ∧ r.1 = t.1 := by
              simpa [pad,padLevel,padEdgeRaw,live] using h
            have teq : t = s := padRelay_unique hz.2.2.symm (by omega)
            exact hu (congrArg Sum.inr teq)
        · simp
      rw [sumEq]
      have one : padRelayLevel r ≠ 1 := by omega
      have he : s.1 = r.1 := rfl
      simp [padExpected,pad,padLevel,padExternalRaw,padEdgeRaw,live,slive,hsstep,one,he]
  · simp [padExpected,pad,padLevel,padExternalRaw,padEdgeRaw,live]

/-- The relay equations already proved above and the original-vertex
equations determine the unique weighted signal in the padded network. -/
theorem padSignal_eq_of_original (U : Finset V)
    (orig : ∀ (v : V) (i : I), G.padExpected U i (.inl v) =
      (G.pad U).forward.external (.inl v) i +
      ∑ u : PadVertex I O V d, (G.pad U).forward.edge (.inl v) u * G.padExpected U i u)
    (v : PadVertex I O V d) (i : I) :
    (G.pad U).forward.signal univ v i = G.padExpected U i v := by
  let g : PadVertex I O V d → I → K := fun v i => G.padExpected U i v
  have eq : g = (G.pad U).forward.signal univ := by
    apply (G.pad U).forward.signal_unique
    intro v i
    cases v with
    | inl v => exact orig v i
    | inr r => exact G.padRelay_recurrence U i r
  exact congrFun (congrFun eq.symm v) i

end Net
end FourierEndpoint.WireNetwork
