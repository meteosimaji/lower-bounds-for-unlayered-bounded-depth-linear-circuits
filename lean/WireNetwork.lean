import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Weighted acyclic networks with separate sources, interior vertices
and terminal outputs. A wire may skip any number of levels. -/

namespace FourierEndpoint.WireNetwork

open Finset

variable {K I O V : Type*} {d : ℕ}

/-- One orientation of the network. Rows are receivers.
Sources have implicit level zero. Each interior level is positive. -/
structure Side (K I V : Type*) [Zero K] where
  level : V → ℕ
  pos : ∀ v, 0 < level v
  external : Matrix V I K
  edge : Matrix V V K
  earlier : ∀ v u, edge v u ≠ 0 → level u < level v

section Side

variable [CommRing K] (A : Side K I V)

/-- Coefficient of source i at v, using only U as intermediate vertices.
The receiving vertex itself need not belong to U. -/
def Side.signal (U : Finset V) (v : V) (i : I) : K :=
  A.external v i + ∑ u ∈ U, if _h : A.level u < A.level v then
    A.edge v u * Side.signal U u i else 0
termination_by A.level v

theorem Side.signal_eq (U : Finset V) (v : V) (i : I) :
    A.signal U v i = A.external v i + ∑ u ∈ U, A.edge v u * A.signal U u i := by
  rw [Side.signal]
  apply congrArg (_ + ·)
  apply sum_congr rfl
  intro u _
  by_cases h : A.edge v u = 0
  · simp [h]
  rw [dite_eq_left (A.earlier v u h)]

/-- The recurrence determines the interpretation uniquely. -/
theorem Side.signal_unique (U : Finset V) (g : V → I → K)
    (hg : ∀ v i, g v i = A.external v i + ∑ u ∈ U, A.edge v u * g u i) :
    g = A.signal U := by
  funext v i
  induction hn : A.level v using Nat.strong_induction_on generalizing v with
  | h n ih =>
    rw [hg, A.signal_eq]
    apply congrArg (_ + ·)
    apply sum_congr rfl
    intro u _
    by_cases hu : A.edge v u = 0
    · rw [hu,zero_mul,zero_mul]
    rw [ih (A.level u) (by rw [← hn]; exact A.earlier _ _ hu) u rfl]

end Side

/-- A depth-d linear circuit. Sources have level 0, sinks have level d.
Zero weights do not count as wires. -/
structure Net (K I O V : Type*) [Zero K] (d : ℕ) where
  depth : 0 < d
  forward : Side K I V
  below : ∀ v, forward.level v < d
  sink : Matrix O V K
  direct : Matrix O I K

namespace Net

variable [CommRing K] (G : Net K I O V d)

/-- Read the same circuit from the outputs. -/
def backward : Side K O V where
  level v := d - G.forward.level v
  pos v := Nat.sub_pos_of_lt (G.below v)
  external o := fun i => G.sink i o
  edge v := fun u => G.forward.edge u v
  earlier v u h := by
    have := G.forward.earlier u v h
    have := G.below u
    omega

def transfer (U : Finset V) : Matrix O I K := Matrix.of fun o i =>
  G.direct o i + ∑ v ∈ U, G.sink o v * G.forward.signal U v i

/-- In particular, no surviving interior vertices leaves only the
direct source-to-sink wires. -/
theorem transfer_empty : G.transfer ∅ = G.direct := by
  ext o i
  simp [transfer]

/-- Expand at both ends and exchange the two finite sums. Using different
active sets is what makes the single-vertex deletion formula possible. -/
private theorem balance (U W : Finset V) (o : O) (i : I) :
    (∑ v ∈ U, G.backward.signal U v o * G.forward.signal W v i) -
      (∑ v ∈ U, G.backward.signal U v o * G.forward.external v i) =
    (∑ w ∈ W, G.backward.signal U w o * G.forward.signal W w i) -
      (∑ w ∈ W, G.sink o w * G.forward.signal W w i) := by
  have left (v : V) : G.forward.signal W v i - G.forward.external v i =
      ∑ w ∈ W, G.forward.edge v w * G.forward.signal W w i := by
    rw [Side.signal_eq,add_sub_cancel_left]
  have right (w : V) : G.backward.signal U w o - G.sink o w =
      ∑ v ∈ U, G.forward.edge v w * G.backward.signal U v o := by
    change _ - G.backward.external w o = _
    rw [Side.signal_eq,add_sub_cancel_left]
    rfl
  simp only [← sum_sub_distrib, ← mul_sub, ← sub_mul, left, right, mul_sum, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  apply sum_congr rfl
  intro v _
  ring

theorem transfer_eq_backward (U : Finset V) (o : O) (i : I) :
    G.transfer U o i = G.direct o i +
      ∑ v ∈ U, G.backward.signal U v o * G.forward.external v i := by
  unfold transfer
  rw [Matrix.of_apply]
  linear_combination G.balance U U o i

/-- Deleting an arbitrary active interior vertex changes the transfer by
one outer product. This includes edges skipping levels and cancellations. -/
theorem transfer_erase [DecidableEq V] {U : Finset V} {p : V} (hp : p ∈ U) :
    G.transfer U = Matrix.vecMulVec (G.backward.signal U p)
        (G.forward.signal (U.erase p) p) + G.transfer (U.erase p) := by
  ext o i
  have h := G.balance U (U.erase p) o i
  rw [← add_sum_erase U (fun v => G.backward.signal U v o *
    G.forward.signal (U.erase p) v i) hp] at h
  rw [G.transfer_eq_backward, Matrix.add_apply, Matrix.vecMulVec_apply]
  change _ = _ + (G.direct o i + ∑ v ∈ U.erase p, G.sink o v *
    G.forward.signal (U.erase p) v i)
  linear_combination -h

theorem transfer_filter (U : Finset V) (P : V → Prop) [DecidablePred P] :
    G.transfer U =
      (∑ v ∈ U with P v,
        Matrix.vecMulVec (G.backward.signal U v)
          (G.forward.signal (U.filter (fun w => ¬ P w)) v)) +
        G.transfer (U.filter (fun w => ¬ P w)) := by
  let W := U.filter fun w => ¬ P w
  ext o i
  have h := G.balance U W o i
  rw [← sum_filter_add_sum_filter_not U P
    (fun v => G.backward.signal U v o * G.forward.signal W v i)] at h
  rw [G.transfer_eq_backward,Matrix.add_apply,Matrix.sum_apply]
  simp only [Matrix.vecMulVec_apply]
  change _ = (∑ v ∈ U with P v, G.backward.signal U v o * G.forward.signal W v i) +
    (G.direct o i + ∑ v ∈ W, G.sink o v * G.forward.signal W v i)
  linear_combination -h

end Net

end FourierEndpoint.WireNetwork
