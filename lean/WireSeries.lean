import WireSupport
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Matrix.Mul

namespace FourierEndpoint.WireNetwork.Net

open Finset

variable {K I O J V W : Type} [CommRing K] {d e : ℕ}
    (G : Net K I O V d) (F : Net K J I W e) (z : I → K)

def reversed : Net K O I V d where
  depth := G.depth
  forward := G.backward
  below v := by
    change d - G.forward.level v < d
    have := G.forward.pos v
    have := G.depth
    omega
  sink i v := G.forward.external v i
  direct := G.direct.transpose

theorem reversed_transfer (U : Finset V) :
    G.reversed.transfer U = (G.transfer U).transpose := by
  ext i o
  rw [Matrix.transpose_apply, G.transfer_eq_backward]
  simp only [reversed, transfer, Matrix.of_apply, Matrix.transpose_apply, mul_comm]

def seriesLevel : W ⊕ I ⊕ V → ℕ
  | .inl w => F.forward.level w
  | .inr (.inl _) => e
  | .inr (.inr v) => e + G.forward.level v

def seriesSource : W ⊕ I ⊕ V → J → K
  | .inl w, j => F.forward.external w j
  | .inr (.inl i), j => z i * F.direct i j
  | .inr (.inr _), _ => 0

def seriesEdge : W ⊕ I ⊕ V → W ⊕ I ⊕ V → K
  | .inl w, .inl x => F.forward.edge w x
  | .inr (.inl i), .inl w => z i * F.sink i w
  | .inr (.inr v), .inr (.inl i) => G.forward.external v i
  | .inr (.inr v), .inr (.inr u) => G.forward.edge v u
  | _, _ => 0

def seriesSink : O → W ⊕ I ⊕ V → K
  | _, .inl _ => 0
  | o, .inr (.inl i) => G.direct o i
  | o, .inr (.inr v) => G.sink o v

def series : Net K J O (W ⊕ I ⊕ V) (e + d) where
  depth := Nat.add_pos_left F.depth d
  forward := {
    level := seriesLevel G F
    pos := by
      rintro (w | i | v)
      · exact F.forward.pos w
      · exact F.depth
      · exact Nat.add_pos_left F.depth _
    external := seriesSource F z
    edge := seriesEdge G F z
    earlier := by
      rintro (w | i | v) (x | j | u) hn <;> simp only [seriesEdge, seriesLevel] at hn ⊢
      · exact F.forward.earlier w x hn
      · exact absurd rfl hn
      · exact absurd rfl hn
      · exact F.below x
      · exact absurd rfl hn
      · exact absurd rfl hn
      · exact absurd rfl hn
      · exact Nat.lt_add_of_pos_right (G.forward.pos v)
      · exact Nat.add_lt_add_left (G.forward.earlier v u hn) _
  }
  below := by
    rintro (w | i | v)
    · exact (F.below w).trans_le (Nat.le_add_right _ _)
    · exact Nat.lt_add_of_pos_right G.depth
    · exact Nat.add_lt_add_left (G.below v) _
  sink := seriesSink (W := W) G
  direct := 0

private theorem series_expand {A B : Type} [Fintype A] [Fintype B]
    (b : A → K) (u : B → K) (s : B → A → K) (x : A → K) :
    (∑ i, (b i + ∑ k, u k * s k i) * x i) =
      (∑ i, b i * x i) + ∑ k, u k * ∑ i, s k i * x i := by
  simp only [add_mul, sum_add_distrib, sum_mul, mul_assoc, mul_sum]
  exact congrArg (_ + ·) sum_comm

section Transfer

variable [Fintype W] [Fintype I] [Fintype V]

def seriesSignal : W ⊕ I ⊕ V → J → K
  | .inl w, j => F.forward.signal univ w j
  | .inr (.inl i), j => z i * F.transfer univ i j
  | .inr (.inr v), j => ∑ i, G.forward.signal univ v i * (z i * F.transfer univ i j)

theorem series_signal :
    (G.series F z).forward.signal univ = G.seriesSignal F z := by
  symm
  apply Side.signal_unique
  rintro (w | i | v) j
  · simp only [seriesSignal, series, seriesSource, seriesEdge, Fintype.sum_sum_type,
      zero_mul, sum_const_zero, add_zero]
    exact F.forward.signal_eq univ w j
  · simp only [seriesSignal, series, seriesSource, seriesEdge, Fintype.sum_sum_type,
      zero_mul, sum_const_zero, add_zero, transfer, Matrix.of_apply, mul_add, mul_sum, mul_assoc]
  · simp only [seriesSignal, series, seriesSource, seriesEdge, Fintype.sum_sum_type,
      zero_mul, sum_const_zero, zero_add]
    simp only [G.forward.signal_eq univ v]
    exact series_expand _ _ _ _

theorem series_transfer [DecidableEq I] :
    (G.series F z).transfer univ =
      G.transfer univ * Matrix.diagonal z * F.transfer univ := by
  ext o j
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp only [Matrix.diagonal_mul, transfer, Matrix.of_apply, series_signal]
  simp only [series, seriesSink, seriesSignal, Fintype.sum_sum_type, Matrix.zero_apply, zero_mul, sum_const_zero, zero_add]
  exact (series_expand (G.direct o) (G.sink o) (G.forward.signal univ)
    (fun i => z i * F.transfer univ i j)).symm

end Transfer

section Count

variable [DecidableEq K]

private def wireMark (x : K) : ℕ := if x ≠ 0 then 1 else 0

private theorem wireMark_zero : wireMark (0 : K) = 0 := by simp [wireMark]

private theorem wireMark_mul_le (z x : K) : wireMark (z * x) ≤ wireMark x := by
  by_cases hx : x = 0
  · simp [hx]
  · simp [wireMark, hx]
    split <;> omega

variable [Fintype V] [Fintype O] [Fintype I]

private theorem wires_sum_marks :
    G.wires univ = (∑ o, ∑ i, wireMark (G.direct o i)) +
      ∑ v, ((∑ i, wireMark (G.forward.external v i)) + (∑ u, wireMark (G.forward.edge v u)) +
        ∑ o, wireMark (G.sink o v)) := by
  simp only [wires, bypass, inside, Side.degree, Side.parents, backward, nnz, nz,
    wireMark, card_filter]
  simp only [sum_boole, Nat.cast_id]
  rfl

theorem reversed_wires : G.reversed.wires univ = G.wires univ := by
  simp only [wires_sum_marks, reversed, backward, Matrix.transpose_apply, sum_add_distrib]
  rw [sum_comm (f := fun i o => wireMark (G.direct o i)),
      sum_comm (f := fun v u => wireMark (G.forward.edge u v))]
  omega

theorem series_wires [Fintype W] [Fintype J] :
    (G.series F z).wires univ ≤ G.wires univ + F.wires univ := by
  have hd : (∑ i, ∑ j, wireMark (z i * F.direct i j)) ≤
      ∑ i, ∑ j, wireMark (F.direct i j) :=
    sum_le_sum fun _ _ => sum_le_sum fun _ _ => wireMark_mul_le _ _
  have hs : (∑ i, ∑ w, wireMark (z i * F.sink i w)) ≤
      ∑ i, ∑ w, wireMark (F.sink i w) :=
    sum_le_sum fun _ _ => sum_le_sum fun _ _ => wireMark_mul_le _ _
  simp only [wires_sum_marks, series, seriesSource, seriesSink, seriesEdge, Matrix.zero_apply,
    Fintype.sum_sum_type, wireMark_zero, sum_const_zero, zero_add, add_zero, sum_add_distrib]
  rw [sum_comm (f := fun i o => wireMark (G.direct o i)),
      sum_comm (f := fun w i => wireMark (F.sink i w))]
  omega

end Count

end FourierEndpoint.WireNetwork.Net
