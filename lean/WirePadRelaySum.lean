import WirePad

/-! Finite sums across the last relay of each original edge. -/
namespace FourierEndpoint.WireNetwork
open Finset
namespace Net

variable {K I O V : Type*} {d : ℕ} [CommRing K] [DecidableEq K]
    [Fintype I] [Fintype O] [Fintype V]
    [DecidableEq I] [DecidableEq O] [DecidableEq V]
    (G : Net K I O V d)

omit [DecidableEq I] in
theorem padRelaySum (U : Finset V) (t : V ⊕ O) (q : ℕ)
    (hq : 0 < q) (hqd : q < d) (f : I ⊕ V → K) :
    (∑ r : PadRelay I O V d, if padRelayLevel r = q ∧ r.1.2 = t ∧ G.padLive U r
        then G.padWeight U r.1 * f r.1.1 else 0) =
      ∑ s : I ⊕ V, if G.padStart s < q ∧ q < G.padEnd t
        then G.padWeight U (s,t) * f s else 0 := by
  classical
  let r0 : Fin (d-1) := ⟨q-1, by omega⟩
  have r0eq : r0.val + 1 = q := by dsimp [r0]; omega
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro s _
  calc
    (∑ t' : V ⊕ O, ∑ r : Fin (d-1),
        if padRelayLevel ((s,t'),r) = q ∧ t' = t ∧ G.padLive U ((s,t'),r)
        then G.padWeight U (s,t') * f s else 0) =
       ∑ r : Fin (d-1), if padRelayLevel ((s,t),r) = q ∧ t = t ∧ G.padLive U ((s,t),r)
        then G.padWeight U (s,t) * f s else 0 := by
      apply sum_eq_single t
      · intro b _ hne
        exact sum_eq_zero (fun r _ => by simp [hne])
      · intro h; exact (h (mem_univ _)).elim
    _ = (if padRelayLevel ((s,t),r0) = q ∧ t = t ∧ G.padLive U ((s,t),r0)
        then G.padWeight U (s,t) * f s else 0) := by
      apply sum_eq_single r0
      · intro b _ hne
        have hn : ¬ padRelayLevel ((s,t),b) = q := by
          intro h
          apply hne
          apply Fin.ext
          change b.val+1=q at h
          omega
        simp [hn]
      · intro h; exact (h (mem_univ _)).elim
    _ = _ := by
      have hq' : padRelayLevel ((s,t),r0) = q := r0eq
      by_cases hw : G.padWeight U (s,t)=0
      · simp [padLive,hq',hw]
      · simp [padLive,hq',hw]

end Net
end FourierEndpoint.WireNetwork
