import WireAmplify
import Mathlib.Data.Finset.Sum

namespace FourierEndpoint.WireNetwork.Net
open Finset

universe u v w
variable {K : Type*} {I : Type u} {O : Type v} {V : Type w}
  [CommRing K] [DecidableEq I] [DecidableEq O]

abbrev ThreeVertex (I O V : Type*) := V ⊕ (I ⊕ O)

private theorem sum_disjSum_three {α β T : Type*} [AddCommMonoid T]
    (s : Finset α) (t : Finset β) (f : α ⊕ β → T) :
    (∑ x ∈ s.disjSum t, f x) = (∑ x ∈ s, f (.inl x)) + ∑ y ∈ t, f (.inr y) := by
  rw [← map_inl_disjUnion_map_inr, sum_disjUnion]
  simp only [sum_map, Function.Embedding.inl_apply, Function.Embedding.inr_apply]

section Arbitrary
variable {d : ℕ} (G : Net K I O V d)

private def threeLevel : ThreeVertex I O V → ℕ
  | .inl v => G.forward.level v
  | .inr (.inl _) => 1
  | .inr (.inr _) => d - 1

private def threeSource : ThreeVertex I O V → I → K
  | .inl v, i => if G.forward.level v = 1 then G.forward.external v i else 0
  | .inr (.inl j), i => if j=i then 1 else 0
  | .inr (.inr _), _ => 0

private def threeEdge : ThreeVertex I O V → ThreeVertex I O V → K
  | .inl v, .inl u => G.forward.edge v u
  | .inl v, .inr (.inl i) => if G.forward.level v ≠ 1 then G.forward.external v i else 0
  | .inr (.inr o), .inl v => if G.forward.level v + 1 ≠ d then G.sink o v else 0
  | .inr (.inr o), .inr (.inl i) => G.direct o i
  | _,_ => 0

private def threeSink : O → ThreeVertex I O V → K
  | o,.inl v => if G.forward.level v + 1 = d then G.sink o v else 0
  | _,.inr (.inl _) => 0
  | o,.inr (.inr j) => if o=j then 1 else 0

def singleRelay (hd : 3 ≤ d) : Net K I O (ThreeVertex I O V) d where
  depth := G.depth
  forward := {
    level := G.threeLevel
    pos := by
      intro x
      rcases x with v|i|o
      · exact G.forward.pos v
      · exact Nat.zero_lt_one
      · simp only [threeLevel]; omega
    external := G.threeSource
    edge := G.threeEdge
    earlier := by
      intro v u ne
      rcases v with v|i|o <;> rcases u with u|j|p <;>
        simp only [threeEdge,threeLevel] at ne ⊢ <;> try contradiction
      · exact G.forward.earlier v u ne
      · have := G.forward.pos v
        split at ne <;> first | contradiction | omega
      · have := G.below u
        split at ne <;> first | contradiction | omega
      · omega
  }
  below := by
    intro x
    rcases x with v|i|o
    · exact G.below v
    · simp only [threeLevel]; omega
    · simp only [threeLevel]; omega
  sink := G.threeSink
  direct := 0

theorem singleRelay_source (hd : 3 ≤ d) (v : ThreeVertex I O V) (i : I)
    (h : (G.singleRelay hd).forward.external v i ≠ 0) :
    (G.singleRelay hd).forward.level v = 1 := by
  rcases v with v|j|o <;> simp [singleRelay,threeSource,threeLevel] at h ⊢
  exact h.1

theorem singleRelay_sink (hd : 3 ≤ d) (o : O) (v : ThreeVertex I O V)
    (h : (G.singleRelay hd).sink o v ≠ 0) :
    (G.singleRelay hd).forward.level v + 1 = d := by
  rcases v with v|i|j <;> simp [singleRelay,threeSink,threeLevel] at h ⊢
  · exact h.1
  · omega

variable [Fintype I] [Fintype O]

def threeActive (U : Finset V) : Finset (ThreeVertex I O V) :=
  U.disjSum ((univ : Finset I).disjSum (univ : Finset O))

omit [DecidableEq I] [DecidableEq O] in
private theorem sum_threeActive {T : Type*} [AddCommMonoid T]
    (U : Finset V) (f : ThreeVertex I O V → T) :
    (∑ x ∈ threeActive (I:=I) (O:=O) U,f x) =
       (∑ x ∈ U,f (.inl x)) + (∑ i : I,f (.inr (.inl i))) + ∑ o : O,f (.inr (.inr o)) := by
  unfold threeActive
  rw [sum_disjSum_three,sum_disjSum_three,add_assoc]

private def threeSignal (U : Finset V) : ThreeVertex I O V → I → K
  | .inl v,i => G.forward.signal U v i
  | .inr (.inl j),i => if j=i then 1 else 0
  | .inr (.inr o),i => G.direct o i +
      ∑ v ∈ U, (if G.forward.level v + 1 ≠ d then G.sink o v else 0) * G.forward.signal U v i

variable (hd : 3 ≤ d)

theorem singleRelay_signal (U : Finset V) :
    (G.singleRelay hd).forward.signal (threeActive (I:=I) (O:=O) U) = G.threeSignal U := by
  symm
  apply (G.singleRelay hd).forward.signal_unique
  intro x i
  rw [sum_threeActive]
  rcases x with v|j|o
  · simp only [singleRelay,threeEdge,threeSignal,zero_mul,sum_const_zero,add_zero]
    rw [G.forward.signal_eq]
    by_cases h : G.forward.level v = 1 <;> simp [threeSource,h,mul_ite,add_comm]
  · simp [singleRelay,threeSource,threeEdge,threeSignal]
  · simp only [singleRelay,threeSource,threeEdge,threeSignal,zero_mul,sum_const_zero,add_zero,zero_add]
    simp [mul_ite,add_comm]

theorem singleRelay_transfer (U : Finset V) :
    (G.singleRelay hd).transfer (threeActive (I:=I) (O:=O) U) = G.transfer U := by
  ext o i
  simp only [transfer,Matrix.of_apply,G.singleRelay_signal hd,sum_threeActive]
  simp [singleRelay,threeSink,threeSignal,ite_mul]
  rw [← add_assoc,add_comm _ (G.direct o i),add_assoc,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro v _
  by_cases h : G.forward.level v + 1 = d <;> simp [h]

section Count
variable [DecidableEq K] [Nontrivial K]

private theorem nnz_threeDelta {α : Type*} [Fintype α] [DecidableEq α] (j : α) :
    nnz (fun i : α => if j=i then (1:K) else 0)=1 := by
  classical
  unfold nnz nz
  have eq : (univ.filter fun i : α => (if j=i then (1:K) else 0)≠0) = {j} := by
    ext i
    simp [eq_comm]
  rw [eq]
  simp

omit [Nontrivial K] in
private theorem sum_ne_indicator {α : Type*} (U : Finset α) (f : α → K) :
    (∑ x ∈ U, if f x=0 then 0 else 1 : ℕ) = ∑ x ∈ U, if f x≠0 then 1 else 0 := by
  apply sum_congr rfl
  intro x hx
  by_cases h : f x=0 <;> simp [h]

omit [Nontrivial K] in
private theorem threeDegree_orig (U : Finset V) (v : V) :
    (G.singleRelay hd).forward.degree (threeActive (I:=I) (O:=O) U) (.inl v) = G.forward.degree U v := by
  unfold Side.degree Side.parents
  rw [card_filter,sum_threeActive,card_filter]
  by_cases h : G.forward.level v = 1
  · simp [singleRelay,threeSource,threeEdge,h,nnz,nz,card_filter,ite_not]
    congr 1
    funext x
    by_cases hz : G.forward.edge v x=0 <;> simp [hz]
  · simp [singleRelay,threeSource,threeEdge,h,nnz,nz,card_filter,ite_not]
    rw [add_comm]
    congr 1
    apply sum_congr rfl
    intro x _
    by_cases hz : G.forward.edge v x=0 <;> simp [hz]

private theorem threeDegree_input (U : Finset V) (i : I) :
    (G.singleRelay hd).forward.degree (threeActive (I:=I) (O:=O) U) (.inr (.inl i)) = 1 := by
  unfold Side.degree Side.parents
  rw [card_filter,sum_threeActive]
  change nnz (fun j => if i=j then (1:K) else 0) + _ = _
  simp [singleRelay,threeEdge,nnz_threeDelta]

omit [Nontrivial K] in
private theorem threeDegree_output (U : Finset V) (o : O) :
    (G.singleRelay hd).forward.degree (threeActive (I:=I) (O:=O) U) (.inr (.inr o)) =
    nnz (G.direct o) + ∑ v ∈ U, if G.forward.level v + 1 ≠ d ∧ G.sink o v≠0 then 1 else 0 := by
  unfold Side.degree Side.parents
  rw [card_filter,sum_threeActive]
  simp [singleRelay,threeSource,threeEdge,nnz,nz,card_filter,ite_not,-sum_boole]
  rw [add_comm]
  congr 1
  apply sum_congr rfl
  intro x _
  by_cases hz : G.direct o x=0 <;> simp [hz]

omit [Fintype I] [Nontrivial K] in
private theorem threeSink_orig (v : V) :
    nnz ((G.singleRelay hd).backward.external (.inl v)) =
      if G.forward.level v + 1 = d then nnz (G.backward.external v) else 0 := by
  change nnz (fun o : O => if G.forward.level v + 1 = d then G.sink o v else 0) = _
  by_cases h : G.forward.level v + 1 = d
  · have he : (fun o : O => if G.forward.level v + 1 = d then G.sink o v else 0) = G.backward.external v := by
      funext o; simp [h,backward]
    rw [he,ite_eq_left h]
  · have he : (fun o : O => if G.forward.level v + 1 = d then G.sink o v else 0) = 0 := by
      funext o; simp [h]
    rw [he,ite_eq_right h]
    simp [nnz,nz]

omit [Fintype I] [Nontrivial K] in
private theorem threeSink_input (i : I) : nnz ((G.singleRelay hd).backward.external (.inr (.inl i)))=0 := by
  simp [singleRelay,backward,threeSink,nnz,nz]

omit [Fintype I] in
private theorem threeSink_output (o : O) : nnz ((G.singleRelay hd).backward.external (.inr (.inr o)))=1 := by
  change nnz (fun j : O => if j=o then (1:K) else 0)=1
  simpa only [eq_comm] using (nnz_threeDelta (K:=K) o)

theorem singleRelay_wires (U : Finset V) :
    (G.singleRelay hd).wires (threeActive (I:=I) (O:=O) U) = G.wires U + Fintype.card I + Fintype.card O := by
  unfold wires inside bypass
  rw [sum_threeActive]
  simp_rw [G.threeDegree_orig hd,G.threeDegree_input hd,G.threeDegree_output hd,
    G.threeSink_orig hd,G.threeSink_input hd,G.threeSink_output hd]
  have hzero : ∑ o : O, nnz ((G.singleRelay hd).direct o)=0 := by simp [singleRelay,nnz,nz]
  rw [hzero,zero_add]
  simp only [add_zero,sum_const,nsmul_eq_mul,card_univ,mul_one]
  simp_rw [sum_add_distrib]
  have counts : (∑ o : O, ∑ v ∈ U, if G.forward.level v + 1 ≠ d ∧ G.sink o v≠0 then 1 else 0) =
      ∑ v ∈ U, if G.forward.level v + 1 ≠ d then nnz (G.backward.external v) else 0 := by
    rw [sum_comm]
    apply sum_congr rfl
    intro v _
    by_cases h : G.forward.level v + 1 ≠ d
    · simp only [ne_eq,h,not_false_eq_true,true_and,ite_true]
      change _ = (univ.filter fun o : O => G.sink o v ≠ 0).card
      rw [card_filter]
    · simp [h]
  rw [counts]
  have part : (∑ v ∈ U, if G.forward.level v + 1 = d then nnz (G.backward.external v) else 0) +
      (∑ v ∈ U, if G.forward.level v + 1 ≠ d then nnz (G.backward.external v) else 0) =
      ∑ v ∈ U, nnz (G.backward.external v) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro v _
    by_cases h : G.forward.level v + 1 = d <;> simp [h]
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one,Nat.cast_id]
  omega

end Count

end Arbitrary

variable (G : Net K I O V 3) [Fintype I] [Fintype O]

def threeShared : Net K I O (ThreeVertex I O V) 3 := G.singleRelay le_rfl

theorem threeShared_signal (U : Finset V) :
    G.threeShared.forward.signal (threeActive (I:=I) (O:=O) U) = G.threeSignal U :=
  G.singleRelay_signal le_rfl U

theorem threeShared_transfer (U : Finset V) :
    G.threeShared.transfer (threeActive (I:=I) (O:=O) U) = G.transfer U :=
  G.singleRelay_transfer le_rfl U

theorem threeShared_wires [DecidableEq K] [Nontrivial K] (U : Finset V) :
    G.threeShared.wires (threeActive (I:=I) (O:=O) U) = G.wires U + Fintype.card I + Fintype.card O :=
  G.singleRelay_wires le_rfl U

omit [Fintype I] [Fintype O] in
private theorem threeShared_steps : G.threeShared.forward.Steps where
  source := by
    intro v i ne
    rcases v with v|j|o <;> simp [threeShared,singleRelay,threeSource,threeLevel] at ne ⊢
    exact ne.1
  step := by
    intro v u ne
    rcases v with v|i|o <;> rcases u with u|j|p <;>
      simp [threeShared,singleRelay,threeEdge,threeLevel] at ne ⊢
    · have h := G.forward.earlier v u ne
      have hv := G.below v
      have hu := G.forward.pos u
      omega
    · have hv := G.below v
      have lv := G.forward.pos v
      have h := ne.1
      omega
    · have hu := G.forward.pos u
      have lu := G.below u
      have h := ne.1
      omega

omit [Fintype I] [Fintype O] in
/-- The resulting network is layered. -/
theorem threeShared_layered : G.threeShared.Layered where
  first := G.threeShared_steps
  last := {
    source := by
      intro v o ne
      change G.threeSink o v ≠ 0 at ne
      change 3-G.threeLevel v=1
      rcases v with v|j|i <;> simp [threeSink,threeLevel] at ne ⊢
      have h := ne.1
      omega
    step := by
      intro v u ne
      have h := G.threeShared_steps.step u v ne
      have hv := G.threeShared.below v
      have hu := G.threeShared.below u
      change 3-G.threeShared.forward.level u+1=3-G.threeShared.forward.level v
      omega
  }
  nodirect := rfl

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Archimedean R]
  [DecidableEq K] [Nontrivial K] [DecidableEq V]

/-- At depth three all layer skips touch the boundary. Sharing one relay
per input and output therefore gives the additive error `I+O`. -/
theorem price_three_shared (p : TensorPrice K R 3) (U : Finset V) :
    3*p.value (G.transfer U) ≤ (G.wires U:R) + Fintype.card I + Fintype.card O := by
  have h := G.threeShared.price_layered p G.threeShared_layered (threeActive (I:=I) (O:=O) U)
  rw [G.threeShared_transfer U,G.threeShared_wires U] at h
  simpa only [Nat.cast_add,Nat.cast_ofNat] using h

end FourierEndpoint.WireNetwork.Net
