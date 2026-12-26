import WireFirstSkip
import WireFirstComplete

set_option maxHeartbeats 1000000

/-! The trimmed circuits `trim j` and the first-missing subnets compute the
same classes `B_j`. -/
namespace FourierEndpoint.WireNetwork
open Finset
universe u v w
variable {K : Type*} {I : Type u} {O : Type v} {V : Type w} {d : ℕ}

private theorem side_eq [Zero K] (A B : Side K I V)
    (hl : A.level = B.level) (hx : A.external = B.external)
    (he : A.edge = B.edge) : A = B := by
  cases A
  cases B
  cases hl
  cases hx
  cases he
  rfl

private theorem net_eq [Zero K] (A B : Net K I O V d)
    (hf : A.forward = B.forward) (hs : A.sink = B.sink)
    (hd : A.direct = B.direct) : A = B := by
  cases A
  cases B
  cases hf
  cases hs
  cases hd
  rfl

private theorem ite_same {T : Type*} {p q : Prop} [Decidable p] [Decidable q]
    (h : p ↔ q) (a b : T) : (if p then a else b) = if q then a else b := by
  by_cases hp : p
  · rw [ite_eq_left hp,ite_eq_left (h.mp hp)]
  · rw [ite_eq_right hp,ite_eq_right (fun hq => hp (h.mpr hq))]

namespace Net
variable [Field K] (G : Net K I O V d)

/-- Trim and successive mandatory-level cuts retain exactly the same
weighted wires for valid prefix depths. -/
theorem trim_eq_requireThrough (hd : 2 ≤ d) (j : ℕ) (hj : j ≤ d-1) :
    G.trim j = G.requireThrough j := by
  apply net_eq
  · apply side_eq
    · funext v
      exact (G.requireThrough_level j v).symm
    · funext v i
      rw [G.requireThrough_external]
      change (if 0<j → G.forward.level v=1 then G.forward.external v i else 0) = _
      have hmask : (0<j → G.forward.level v=1) ↔ (j=0 ∨ G.forward.level v=1) := by
        constructor
        · intro h; by_cases hz : j=0
          · exact Or.inl hz
          · exact Or.inr (h (by omega))
        · intro h hj; rcases h with h|h
          · omega
          · exact h
      exact ite_same hmask _ _
    · funext v u
      rw [G.requireThrough_edge]
      change (if G.forward.level u<j → G.forward.level u+1=G.forward.level v
        then G.forward.edge v u else 0) = _
      by_cases hz : G.forward.edge v u=0
      · simp [hz]
      have hlt := G.forward.earlier v u hz
      have hmask : (G.forward.level u<j → G.forward.level u+1=G.forward.level v) ↔
          (j≤G.forward.level u ∨ G.forward.level v≤G.forward.level u+1) := by
        constructor
        · intro h
          by_cases hh : G.forward.level u<j
          · exact Or.inr (by have := h hh; omega)
          · exact Or.inl (by omega)
        · intro h hh
          rcases h with h|h <;> omega
      exact ite_same hmask _ _
  · funext o v
    rw [G.requireThrough_sink]
    change (if G.forward.level v<j → G.forward.level v+1=d then G.sink o v else 0) = _
    have hmask : (G.forward.level v<j → G.forward.level v+1=d) ↔ j≤G.forward.level v := by
      constructor
      · intro h
        by_contra hn
        have hh := h (by omega)
        omega
      · intro h hh
        omega
    exact ite_same hmask _ _
  · funext o i
    rw [G.requireThrough_direct]
    change (if 0<j → d=1 then G.direct o i else 0) = _
    have hmask : (0<j → d=1) ↔ j=0 := by
      constructor
      · intro h
        by_contra hn
        have hh := h (by omega)
        omega
      · intro h hh; omega
    exact ite_same hmask _ _

theorem trim_difference_eq_firstMissing [DecidableEq K] [Fintype I] [Fintype O] [DecidableEq V] (hd : 2 ≤ d) (U : Finset V)
    (j : ℕ) (hj : j+1<d) :
    (G.trim j).transfer U - (G.trim (j+1)).transfer U =
      G.firstMissingTransfer U j := by
  rw [G.trim_eq_requireThrough hd j (by omega),
    G.trim_eq_requireThrough hd (j+1) (by omega)]
  have h := (G.requireThrough j).transfer_cut_split U (j+1)
  simp only [requireThrough_level] at h
  change (G.requireThrough j).transfer U = (G.requireThrough (j+1)).transfer U +
    G.firstMissingTransfer U j at h
  rw [h]
  abel

variable [DecidableEq K] [Fintype I] [Fintype O] [DecidableEq V]

omit [DecidableEq K] [Fintype I] [Fintype O] in
/-- The trim mask applies to each of the four endpoint classes. -/
theorem padWeight_trim (U : Finset V) (j : ℕ) (e : PadEdge I O V) :
    (G.trim j).padWeight U e =
    if G.padStart e.1 < j → G.padStart e.1+1 = G.padEnd e.2
      then G.padWeight U e else 0 := by
  rcases e with ⟨s,t⟩
  cases s <;> cases t <;> simp only [padWeight, padStart,padEnd,trim,Side.trim]
  all_goals split_ifs <;> simp_all

variable [Fintype V]

theorem skips_eq_kAt (U : Finset V) (j : ℕ) (hj : j+1<d) :
    G.skips U j = G.kAt U j := by
  classical
  let A := (univ : Finset (PadEdge I O V)).filter (fun e => (G.trim j).padWeight U e ≠ 0)
  let B := (univ : Finset (PadEdge I O V)).filter (fun e => (G.trim (j+1)).padWeight U e ≠ 0)
  have sub : B ⊆ A := by
    intro e he
    have h := (mem_filter.mp he).2
    rw [G.padWeight_trim] at h
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rw [G.padWeight_trim]
    by_cases hc : G.padStart e.1<j+1 → G.padStart e.1+1=G.padEnd e.2
    · rw [ite_eq_left hc] at h
      rw [ite_eq_left (fun hh => hc (by omega))]
      exact h
    · rw [ite_eq_right hc] at h; exact (h rfl).elim
  have eq : A \ B = G.markedEdges U j := by
    ext e
    simp only [mem_sdiff,A,B,markedEdges,mem_filter,mem_univ,true_and,
      G.padWeight_trim]
    by_cases hw : G.padWeight U e=0
    · simp [hw]
    have he := G.padWeight_forward U e hw
    have m (k : ℕ) :
      (if G.padStart e.1<k → G.padStart e.1+1=G.padEnd e.2 then G.padWeight U e else 0) ≠ 0 ↔
        (G.padStart e.1<k → G.padStart e.1+1=G.padEnd e.2) := by
      by_cases hc : G.padStart e.1<k → G.padStart e.1+1=G.padEnd e.2
      · rw [ite_eq_left hc]; exact ⟨fun _ => hc,fun _ => hw⟩
      · rw [ite_eq_right hc]; simp [hc]
    rw [m j,m (j+1)]
    try simp only [hw,true_and]
    constructor
    · intro h
      have hh : G.padStart e.1<j+1 := by
        by_contra hn
        exact h.2 (fun ht => (hn ht).elim)
      have hne : G.padStart e.1+1 ≠ G.padEnd e.2 := fun heq => h.2 (fun _ => heq)
      have hh' : ¬G.padStart e.1<j := fun ht => hne (h.1 ht)
      exact ⟨hw,by omega,by omega⟩
    · intro h
      refine ⟨fun ht => by omega,?_⟩
      intro hc
      have hd' := hc (by omega)
      omega
  unfold skips
  rw [← (G.trim j).labelCount_eq U,← (G.trim (j+1)).labelCount_eq U,
    ← G.markedEdges_card U j hj,← eq]
  change A.card - B.card = (A \ B).card
  rw [card_sdiff,inter_eq_left.mpr sub]

/-- The local bound in the notation of `price_first_skip`,
for finite vertex types, obtained from the marked-volume theorem. -/
theorem first_skip_short_finite (hd : 3 ≤ d) (U : Finset V)
    (q : TensorPrice K ℝ (d-1))
    (j : ℕ) (hj : j ∈ range (d-1)) :
    q.value ((G.trim j).transfer U - (G.trim (j+1)).transfer U) ^ (d-1) ≤
        (G.skips U j : ℝ) * (G.wires U : ℝ)^(d-2) := by
  classical
  have hJ := mem_range.mp hj
  have hj' : j+1<d := by omega
  let H := (G.requireThrough j).compress (j+1) (by omega) hj'
  let T := U.subtype (fun v => (G.requireThrough j).forward.level v ≠ j+1)
  have hv : (H.pad T).volume univ ≤ G.wires U ^ (d-2) * G.kAt U j :=
    G.firstCut_volume U hd j hj
  have ht : (H.pad T).transfer univ = G.firstMissingTransfer U j := by
    rw [H.pad_transfer T (by omega : 2 ≤ d-1)]
    calc
      H.transfer T = (G.requireThrough j).transfer
        (U.filter fun v => (G.requireThrough j).forward.level v ≠ j+1) :=
        (G.requireThrough j).compress_transfer (j+1) (by omega) hj' U
      _ = G.firstMissingTransfer U j := by simp only [requireThrough_level,firstMissingTransfer]
  have hq := (H.pad T).price_volume q (H.pad_layered T) univ
  rw [ht] at hq
  rw [G.trim_difference_eq_firstMissing (by omega) U j hj',
    G.skips_eq_kAt U j hj']
  apply hq.trans
  rw [mul_comm]
  exact_mod_cast hv

omit [Fintype V] [DecidableEq K] [Fintype I] [Fintype O] [DecidableEq V] in
theorem trim_restrictActive (U : Finset V) (j : ℕ) :
    (G.restrictActive U).trim j = (G.trim j).restrictActive U := rfl

omit [Fintype V] in
/-- The local bound for all Nets, even with infinite ambient vertex types. -/
theorem first_skip_short (hd : 3 ≤ d) (U : Finset V)
    (q : TensorPrice K ℝ (d-1)) (j : ℕ) (hj : j ∈ range (d-1)) :
    q.value ((G.trim j).transfer U - (G.trim (j+1)).transfer U) ^ (d-1) ≤
      (G.skips U j : ℝ) * (G.wires U : ℝ)^(d-2) := by
  classical
  have h := (G.restrictActive U).first_skip_short_finite hd univ q j hj
  simp only [trim_restrictActive,restrictActive_transfer,skips,restrictActive_wires] at h
  exact h

omit [Fintype V] in
/-- The first-skip bound with the local bound
supplied by `first_skip_short`. -/
theorem price_first_skip_complete (hd : 3 ≤ d) (p : TensorPrice K ℝ d)
    (q : TensorPrice K ℝ (d-1)) (U : Finset V)
    (interpolate : ∀ M : Matrix O I K, p.value M ^ d ≤ (M.rank : ℝ) * q.value M ^ (d-1)) :
    (d : ℝ) * p.value (G.transfer U) ≤ (G.wires U : ℝ) +
      ((d-1 : ℕ) : ℝ)^2 *
        ((Fintype.card O : ℝ) * (G.wires U : ℝ)^(d-2)) ^ (1 / ((d-1 : ℕ) : ℝ)) := by
  exact G.price_first_skip_of_short (by omega) p U q.unit.pos interpolate
    (fun j hj => G.first_skip_short hd U q j hj)

end Net
end FourierEndpoint.WireNetwork

#print axioms FourierEndpoint.WireNetwork.Net.trim_eq_requireThrough
#print axioms FourierEndpoint.WireNetwork.Net.trim_difference_eq_firstMissing
#print axioms FourierEndpoint.WireNetwork.Net.padWeight_trim
#print axioms FourierEndpoint.WireNetwork.Net.skips_eq_kAt
#print axioms FourierEndpoint.WireNetwork.Net.first_skip_short_finite
#print axioms FourierEndpoint.WireNetwork.Net.trim_restrictActive
#print axioms FourierEndpoint.WireNetwork.Net.first_skip_short
#print axioms FourierEndpoint.WireNetwork.Net.price_first_skip_complete
