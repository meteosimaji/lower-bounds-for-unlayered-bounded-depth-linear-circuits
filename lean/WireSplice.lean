import WireRestrictActive
import WireSeries

open Finset

namespace FourierEndpoint.WireNetwork

variable {K I O V : Type} {d : ℕ} [CommRing K]

theorem Side.no_loop (A : Side K I V) (p : V) : A.edge p p = 0 := by
  by_contra ne
  exact (lt_irrefl _) (A.earlier _ _ ne)

namespace Net

variable (C : Net K I O V d)

def splice (p : V) : Net K I O V d where
  depth := C.depth
  forward := {
    level := C.forward.level
    pos := C.forward.pos
    external v i := C.forward.external v i + C.forward.edge v p * C.forward.external p i
    edge v u := C.forward.edge v u + C.forward.edge v p * C.forward.edge p u
    earlier v u h := by
      by_cases e : C.forward.edge v u = 0
      · rw [e,zero_add] at h
        obtain ⟨a,b⟩ := ne_zero_and_ne_zero_of_mul h
        exact (C.forward.earlier _ _ b).trans (C.forward.earlier _ _ a)
      exact C.forward.earlier _ _ e
  }
  below := C.below
  sink o v := C.sink o v + C.sink o p * C.forward.edge p v
  direct o i := C.direct o i + C.sink o p * C.forward.external p i

variable [DecidableEq V]

theorem splice_row {U : Finset V} {p : V} (hp : p ∈ U) (x : I → K) (b : V → K) (i : I) :
    x i + ∑ v ∈ U, b v * C.forward.signal U v i =
      x i + b p * C.forward.external p i + ∑ v ∈ U.erase p,
        (b v + b p * C.forward.edge p v) * C.forward.signal U v i := by
  have e := C.forward.signal_eq U p i
  rw [← add_sum_erase _ _ hp, C.forward.no_loop, zero_mul, zero_add] at e
  rw [← add_sum_erase _ _ hp,e]
  simp only [mul_add,add_mul,sum_add_distrib,mul_sum,mul_assoc]
  abel

theorem splice_signal {U : Finset V} {p : V} (hp : p ∈ U) :
    (C.splice p).forward.signal (U.erase p) = C.forward.signal U := by
  symm
  apply Side.signal_unique
  intro v i
  rw [C.forward.signal_eq U v i]
  exact C.splice_row hp (C.forward.external v) (C.forward.edge v) i

theorem splice_transfer {U : Finset V} {p : V} (hp : p ∈ U) :
    (C.splice p).transfer (U.erase p) = C.transfer U := by
  ext o i
  simp only [transfer, Matrix.of_apply,C.splice_signal hp]
  exact (C.splice_row hp (C.direct o) (C.sink o) i).symm

variable [DecidableEq K] [Fintype I] [Fintype O]

private theorem splice_count {α : Type} (s : Finset α) (x y : α → K) (c : K) :
    (s.filter fun i => x i + c * y i ≠ 0).card ≤
      (s.filter fun i => x i ≠ 0).card +
      (if c ≠ 0 then 1 else 0) * (s.filter fun i => y i ≠ 0).card := by
  classical
  by_cases e : c = 0
  · simp [e]
  rw [ite_eq_left e,one_mul]
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro a ha
  simp only [mem_filter, mem_union] at ha ⊢
  by_contra! h
  exact ha.2 (by rw [h.1 ha.1, h.2 ha.1, mul_zero, add_zero])

omit [Fintype O] [DecidableEq V] in
theorem splice_degree (p v : V) (W : Finset V) :
    (C.splice p).forward.degree W v ≤ C.forward.degree W v +
      (if C.forward.edge v p ≠ 0 then 1 else 0) * C.forward.degree W p := by
  have x := splice_count univ (C.forward.external v) (C.forward.external p) (C.forward.edge v p)
  have y := splice_count W (C.forward.edge v) (C.forward.edge p) (C.forward.edge v p)
  rw [Side.degree,Side.degree,Side.degree,Nat.mul_add,add_add_add_comm]
  exact Nat.add_le_add x y

omit [DecidableEq V] in
theorem splice_wires (p : V) (W : Finset V) :
    (C.splice p).wires W ≤ C.wires W + C.backward.degree W p * C.forward.degree W p := by
  have ho (o : O) : nnz ((C.splice p).direct o) ≤ nnz (C.direct o) +
      (if C.sink o p ≠ 0 then 1 else 0) * nnz (C.forward.external p) :=
    splice_count univ (C.direct o) (C.forward.external p) (C.sink o p)
  have hv (v : V) : nnz ((C.splice p).backward.external v) ≤ nnz (C.backward.external v) +
      (if C.forward.edge p v ≠ 0 then 1 else 0) * nnz (C.backward.external p) := by
    simp only [nnz,nz,splice,backward,mul_comm (C.sink _ p)]
    exact splice_count univ (fun o => C.sink o v) (fun o => C.sink o p) (C.forward.edge p v)
  have d₀ := sum_le_sum (s:=univ) fun o _ => ho o
  have d₁ := sum_le_sum (s:=W) fun v _ => C.splice_degree p v W
  have d₂ := sum_le_sum (s:=W) fun v _ => hv v
  have c₁ : (∑ v ∈ W, if C.forward.edge v p ≠ 0 then 1 else 0) =
      (C.backward.parents W p).card := (card_filter _ _).symm
  have c₂ : (∑ v ∈ W, if C.forward.edge p v ≠ 0 then 1 else 0) =
      (C.forward.parents W p).card := (card_filter _ _).symm
  have c₀ : (∑ o, if C.sink o p ≠ 0 then 1 else 0) =
      nnz (C.backward.external p) := (card_filter _ _).symm
  simp only [sum_add_distrib,←sum_mul,c₀,c₁,c₂] at d₀ d₁ d₂
  have h : C.backward.degree W p * C.forward.degree W p =
      nnz (C.backward.external p) * nnz (C.forward.external p) +
      (C.backward.parents W p).card * C.forward.degree W p +
      (C.forward.parents W p).card * nnz (C.backward.external p) := by
    unfold Side.degree
    ring
  simp only [wires,inside,bypass,sum_add_distrib,h]
  omega

theorem splice_cheaper {p : V} {U : Finset V} (hp : p ∈ U)
    (h : C.backward.degree U p * C.forward.degree U p ≤
      C.backward.degree U p + C.forward.degree U p) :
    (C.splice p).wires (U.erase p) ≤ C.wires U := by
  refine (C.splice_wires p _).trans ?_
  have le := (Nat.mul_le_mul (C.backward.degree_mono (erase_subset p U) p)
    (C.forward.degree_mono (erase_subset p U) p)).trans h
  unfold wires
  rw [C.inside_erase hp,peak,other]
  omega

end Net
end FourierEndpoint.WireNetwork
