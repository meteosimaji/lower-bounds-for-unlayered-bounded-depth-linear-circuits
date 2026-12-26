import WireSkipDirect
import Mathlib.Basic.Real.Basic

namespace FourierEndpoint.WireNetwork

open Finset

variable {K I O V : Type*} {d : ℕ} [Field K] [DecidableEq K]
  [Fintype I] [Fintype O] {φ : Matrix O I K → ℝ}

theorem UnitPrice.transpose (p : UnitPrice φ d) :
    UnitPrice (fun X : Matrix I O K => φ X.transpose) d where
  pos _ := p.pos _
  zero := by simp [p.zero]
  add _ _ := by rw [Matrix.transpose_add]; exact p.add _ _
  outer x y := by
    have ht : (Matrix.vecMulVec x y).transpose = Matrix.vecMulVec y x := by
      ext i j
      simp [Matrix.vecMulVec_apply, mul_comm]
    rw [ht, mul_comm]
    exact p.outer _ _

private theorem nnz_sum {α : Type*} [Fintype α] (x : α → K) :
    nnz x = ∑ i, if x i ≠ 0 then 1 else 0 := by rw [nnz, nz, card_filter]

theorem UnitPrice.direct_min (p : UnitPrice φ d) (hd : 0 < d) (Z : Matrix O I K) :
    (d : ℝ) * φ Z ≤ ((∑ o, nnz (Z o) : ℕ) : ℝ) +
      ((d-1 : ℕ) : ℝ) * ↑(min (Fintype.card I) (Fintype.card O)) := by
  rcases le_total (Fintype.card I) (Fintype.card O) with h | h
  · rw [min_eq_left h]
    have ht := p.transpose.direct_price hd Z.transpose
    have eq : (∑ i, nnz (Z.transpose i)) = ∑ o, nnz (Z o) := by
      calc
        _ = ∑ i, ∑ o, if Z o i ≠ 0 then (1:ℕ) else 0 :=
          sum_congr rfl fun i _ => nnz_sum (fun o => Z o i)
        _ = ∑ o, ∑ i, if Z o i ≠ 0 then (1:ℕ) else 0 := sum_comm
        _ = _ := sum_congr rfl fun o _ => (nnz_sum (Z o)).symm
    rwa [Matrix.transpose_transpose, eq] at ht
  · rw [min_eq_right h]
    exact p.direct_price hd Z

theorem UnitPrice.scaled_priced (p : UnitPrice φ d) (hd : 2 ≤ d) {c : ℝ} (hc : 0 < c)
    (bound : ((d-1:ℕ):ℝ)^(d-1) ≤ c^d) :
    Priced (fun X => ((d : ℝ) * φ X) / c) (scaledBound d) where
  zero := by simp [p.zero]
  add A B := by
    rw [← add_div, ← mul_add]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (p.add A B) (Nat.cast_nonneg _)) hc.le
  outer x y n area := by
    rw [div_le_iff₀ hc, mul_comm (n:ℝ)]
    apply (pow_le_pow_iff_left₀ (mul_nonneg (Nat.cast_nonneg _) (p.pos _))
      (by positivity) (by omega : d ≠ 0)).mp
    rw [mul_pow, mul_pow]
    refine (mul_le_mul_of_nonneg_left (p.outer x y) (by positivity : 0 ≤ (d:ℝ)^d)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right bound (by positivity : 0 ≤ (n:ℝ)^d))
    unfold scaledBound at area
    exact_mod_cast area

namespace Net

variable [DecidableEq V] (G : Net K I O V d) (U : Finset V)

theorem price_all_sizes (hd : 2 ≤ d) (p : UnitPrice φ d) {c : ℝ}
    (hc : 1 ≤ c) (hc' : c ≤ d) (bound : ((d-1:ℕ):ℝ)^(d-1) ≤ c^d) :
    (d:ℝ)*φ (G.transfer U) ≤ c*(G.wires U : ℝ) +
      ((d:ℝ)-c)*↑(min (Fintype.card I) (Fintype.card O)) := by
  have hc0 := zero_lt_one.trans_le hc
  have hr := G.scaled_residual U hd (p.scaled_priced hd hc0 bound)
  rw [div_le_iff₀ hc0] at hr
  let R := min (Fintype.card I) (Fintype.card O)
  have hz : (d:ℝ)*φ G.direct ≤ c*G.bypass + ((d:ℝ)-c)*R := by
    rcases le_total (G.bypass:ℝ) (R:ℝ) with h | h
    · have h₁ : φ G.direct ≤ (G.bypass:ℝ) :=
        (p.priced G.depth).at_rows G.direct id (fun _ => Nat.le_pow G.depth)
      linarith only [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg d),
        mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hc')]
    · have h₂ : (d:ℝ)*φ G.direct ≤ (G.bypass:ℝ) + ((d-1:ℕ):ℝ)*R :=
        p.direct_min G.depth G.direct
      rw [Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one] at h₂
      linarith only [h₂, mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hc)]
  have h := p.add G.direct (G.transfer U - G.direct)
  rw [add_sub_cancel] at h
  rw [wires,Nat.cast_add]
  dsimp only [R] at hz
  linarith only [hz,hr,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg d)]

theorem price_all_sizes_simple (hd : 2 ≤ d) (p : UnitPrice φ d) :
    (d:ℝ)*φ (G.transfer U) ≤ ((d:ℝ)-1)*(G.wires U : ℝ) +
      ↑(min (Fintype.card I) (Fintype.card O)) := by
  have hc : 1 ≤ ((d-1:ℕ):ℝ) := by exact_mod_cast (by omega : 1 ≤ d-1)
  have h := G.price_all_sizes U hd p hc (Nat.cast_le.mpr (by omega))
    (pow_le_pow_right₀ hc (by omega))
  rw [Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one,sub_sub_cancel,one_mul] at h
  exact h

end Net
end FourierEndpoint.WireNetwork
