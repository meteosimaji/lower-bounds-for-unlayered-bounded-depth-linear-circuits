import WireSkipDirect
import WireFirstSplit
import WireFirstCounts
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! From the concrete first-missing decomposition to the sharp coefficient.
The local volume certificate is an explicit premise of this intermediate
theorem; a padding construction must discharge it. -/
namespace FourierEndpoint.WireNetwork
open Finset
namespace Net

universe u v w
variable {K : Type*} {I : Type u} {O : Type v} {V : Type w} {d : ℕ}
    [Field K] [DecidableEq K] [Fintype I] [Fintype O] [DecidableEq V]
    (G : Net K I O V d) (U : Finset V)

private theorem unit_sum {φ : Matrix O I K → ℝ} (p : UnitPrice φ d)
    {α : Type*} (s : Finset α) (B : α → Matrix O I K) :
    φ (∑ i ∈ s, B i) ≤ ∑ i ∈ s, φ (B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [p.zero]
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (p.add _ _).trans (add_le_add_right ih _)

abbrev firstMissingTransfer (j : ℕ) : Matrix O I K :=
  (G.requireThrough j).transfer (U.filter fun v => G.forward.level v ≠ j+1)

/-- If each first-missing class has the stated local price-power bound,
the exact sharpened coefficient follows on the original weighted Net. -/
theorem price_first_certificate (hd : 2 ≤ d) (p : TensorPrice K ℝ d)
    (k : ℕ → ℕ)
    (budget : G.wires U = G.adjacent.wires U + ∑ j ∈ range (d-1), k j)
    {c : ℝ} (hc : 0 ≤ c)
    (local_bound : ∀ j ∈ range (d-1),
      p.value (G.firstMissingTransfer U j)^d ≤ c^(d-1)*(k j : ℝ)) :
    (d : ℝ)*p.value (G.transfer U) ≤ (G.wires U : ℝ) + (((d-1 : ℕ) : ℝ)^2)*c := by
  let A := G.adjacent.transfer U
  let B := fun j => G.firstMissingTransfer U j
  let J := range (d-1)
  have split : G.transfer U = A + ∑ j ∈ J, B j := G.transfer_adjacent_first_missing U hd
  have hp : p.value (G.transfer U) ≤ p.value A + ∑ j ∈ J, p.value (B j) := by
    rw [split]
    exact (p.unit.add _ _).trans (add_le_add_right (unit_sum p.unit J B) _)
  have total := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg d : (0:ℝ) ≤ d)
  rw [mul_add,mul_sum] at total
  have long := G.adjacent.price_layered p G.isLayered_adjacent U
  change (d:ℝ)*p.value A ≤ (G.adjacent.wires U : ℝ) at long
  have piece : ∀ j ∈ J, (d:ℝ)*p.value (B j) ≤ (k j : ℝ) + ((d-1:ℕ):ℝ)*c := by
    intro j hj
    exact young_nat hd (p.unit.pos _) hc (Nat.cast_nonneg _) (local_bound j hj)
  have sum := sum_le_sum piece
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at sum
  have card : J.card = d-1 := card_range _
  rw [card] at sum
  have budgetR : (G.wires U : ℝ) = (G.adjacent.wires U : ℝ) +
      ∑ j ∈ J, (k j : ℝ) := by exact_mod_cast budget
  nlinarith only [total,long,sum,budgetR]

/-- The explicit error once the local cut product estimate is supplied. -/
theorem price_first_general_of_local (hd : 2 ≤ d) (p : TensorPrice K ℝ d)
    (k : ℕ → ℕ)
    (budget : G.wires U = G.adjacent.wires U + ∑ j ∈ range (d-1), k j)
    (local_bound : ∀ j ∈ range (d-1),
      p.value (G.firstMissingTransfer U j)^d ≤
        (Fintype.card O : ℝ)*(G.wires U : ℝ)^(d-2)*(k j : ℝ)) :
    (d : ℝ)*p.value (G.transfer U) ≤ (G.wires U : ℝ) +
      (((d-1 : ℕ) : ℝ)^2) *
      ((Fintype.card O : ℝ)*(G.wires U : ℝ)^(d-2)) ^ (1/((d-1 : ℕ) : ℝ)) := by
  let a : ℝ := (Fintype.card O : ℝ)*(G.wires U : ℝ)^(d-2)
  let c : ℝ := a^(1/((d-1:ℕ):ℝ))
  have ha : 0≤a := by dsimp [a]; positivity
  have hc : 0≤c := Real.rpow_nonneg ha _
  have h : c^(d-1) = a := by
    dsimp only [c]
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha]
    have eq : 1 / ((d-1:ℕ):ℝ) * ((d-1:ℕ):ℝ) = 1 := by
      exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))
    rw [eq, Real.rpow_one]
  exact G.price_first_certificate U hd p k budget hc (fun j hj => by
    rw [h]; exact local_bound j hj)

/-- Only the local volume-to-price estimates remain as premises. The
weighted decomposition and the skip budget are both theorems of Net. -/
theorem price_first_general (hd : 2 ≤ d) (p : TensorPrice K ℝ d)
    (local_bound : ∀ j ∈ range (d-1),
      p.value (G.firstMissingTransfer U j)^d ≤
        (Fintype.card O : ℝ)*(G.wires U : ℝ)^(d-2)*(G.kAt U j : ℝ)) :
    (d : ℝ)*p.value (G.transfer U) ≤ (G.wires U : ℝ) +
      (((d-1 : ℕ) : ℝ)^2) *
      ((Fintype.card O : ℝ)*(G.wires U : ℝ)^(d-2)) ^ (1/((d-1 : ℕ) : ℝ)) := by
  apply G.price_first_general_of_local U hd p (G.kAt U) _ local_bound
  rw [G.sum_kAt hd U, G.wires_split_skip U]
  omega

end Net
end FourierEndpoint.WireNetwork

#print axioms FourierEndpoint.WireNetwork.Net.price_first_certificate
#print axioms FourierEndpoint.WireNetwork.Net.price_first_general_of_local

#print axioms FourierEndpoint.WireNetwork.Net.price_first_general
