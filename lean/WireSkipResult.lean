import WireSkipEliminate
import WireSkipDirect
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The normalized skip-price estimate improves the additive term in
the nonlayered wire lower bound. First give a root-free certificate
form, then extract an explicit nonnegative real root. -/
namespace FourierEndpoint.WireNetwork

open Finset

private theorem root_pow_nat (a : ℝ) (ha : 0 ≤ a) {m : ℕ} (hm : 0 < m) :
    (a ^ (1 / (m : ℝ))) ^ m = a := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha]
  have h : (1 / (m : ℝ)) * (m : ℝ) = 1 := by
    exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hm.ne')
  rw [h, Real.rpow_one]

namespace Net

universe u v w

variable {K : Type*} {I : Type u} {O : Type v} {V : Type w} {d : ℕ}
  [Field K] [DecidableEq K] [Fintype I] [Fintype O] [DecidableEq V]
  (G : Net K I O V d) (U : Finset V)

/-- The normalized estimate in integer powers, including the empty/zero
skip case. Only the output rank and wire counts enter later. -/
theorem short_inside_price_pow (hd : 3 ≤ d) {ψ : Matrix O I K → ℝ}
    (price : UnitPrice ψ (d-1)) :
    let C := G.transfer U - G.adjacent.transfer U - G.direct
    ψ C ^ (d-1) ≤ (4 : ℝ)^(d-1) * (((d-2 : ℕ) : ℝ) *
      (G.skipInside U : ℝ) * (G.wires U : ℝ)^(d-2)) := by
  intro C
  by_cases hz : G.skipInside U = 0
  · have he := G.short_inside_zero U hd hz price
    change ψ C = 0 at he
    simp [he,hz,show d-1 ≠ 0 by omega]
  let S : ℝ := G.wires U
  let k : ℝ := G.skipInside U
  let B : ℝ := ((d-2 : ℕ) : ℝ)*k*S^(d-2)
  let c : ℝ := B^(1/((d-1 : ℕ) : ℝ))
  have hk : 0<k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)
  have hski : G.skipInside U ≤ G.wires U := by
    rw [G.wires_split_skip U]
    omega
  have hs : 0<S := hk.trans_le (Nat.cast_le.mpr hski)
  have hb : 0≤B := by dsimp [B]; positivity
  have hc : 0≤c := Real.rpow_nonneg hb _
  have hinside : (G.inside U : ℝ) ≤ S := by
    change (G.inside U : ℝ) ≤ (G.wires U : ℝ)
    exact Nat.cast_le.mpr (by unfold wires; omega)
  have hroot : c^(d-1) = B := root_pow_nat B hb (by omega)
  have hpow : ((d-2 : ℕ) : ℝ)*k*S^(d-2) ≤ c^(d-1) := by rw [hroot]
  have bound := G.short_inside_price U hd hs hk hinside le_rfl hc hpow price
  change ψ C ≤ 4*c at bound
  calc
    ψ C ^ (d-1) ≤ (4*c)^(d-1) :=
      pow_le_pow_left₀ (price.pos _) bound _
    _ = 4^(d-1)*B := by rw [mul_pow,hroot]
    _ = _ := rfl

/-- Root-free form. Any certified upper bound on the displayed
(d−1)-st power can be used as the correction budget. -/
theorem price_skip_certificate (hd : 3 ≤ d) (p : TensorPrice K ℝ d)
    {ψ : Matrix O I K → ℝ} (q : UnitPrice ψ (d-1))
    (interpolate : ∀ M : Matrix O I K, p.value M ^ d ≤ (M.rank : ℝ) * ψ M ^ (d-1))
    {c : ℝ} (hc : 0 ≤ c)
    (certificate : (4 : ℝ)^(d-1) * ((d-2 : ℕ) : ℝ) *
      (Fintype.card O : ℝ) * (G.wires U : ℝ)^(d-2) ≤ c^(d-1)) :
    (d : ℝ) * p.value (G.transfer U) ≤
      (G.wires U : ℝ) + ((d-1 : ℕ) : ℝ)*(Fintype.card O : ℝ) +
        ((d-1 : ℕ) : ℝ)*c := by
  let A := G.adjacent.transfer U
  let C := G.transfer U - G.adjacent.transfer U - G.direct
  let N : ℝ := Fintype.card O
  let S : ℝ := G.wires U
  let k : ℝ := G.skipInside U
  have hκ : 0≤k := Nat.cast_nonneg _
  have hN : 0≤N := Nat.cast_nonneg _
  have hP := G.short_inside_price_pow U hd q
  change ψ C^(d-1) ≤ (4:ℝ)^(d-1)*(((d-2:ℕ):ℝ)*k*S^(d-2)) at hP
  have hC : p.value C ^ d ≤ c^(d-1)*k := by
    calc
      p.value C ^ d ≤ (C.rank : ℝ)*ψ C^(d-1) := interpolate _
      _ ≤ N*ψ C^(d-1) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr C.rank_le_card_height)
          (pow_nonneg (q.pos _) _)
      _ ≤ N*((4:ℝ)^(d-1)*(((d-2:ℕ):ℝ)*k*S^(d-2))) :=
        mul_le_mul_of_nonneg_left hP hN
      _ = ((4:ℝ)^(d-1)*((d-2:ℕ):ℝ)*N*S^(d-2))*k := by ring
      _ ≤ c^(d-1)*k := mul_le_mul_of_nonneg_right certificate hκ
  have chargeC := young_nat (by omega : 2≤d) (p.unit.pos C) hc hκ hC
  have chargeA := G.adjacent.price_layered p G.isLayered_adjacent U
  change (d:ℝ)*p.value A ≤ (G.adjacent.wires U : ℝ) at chargeA
  have chargeZ := p.unit.direct_price G.depth G.direct
  change (d:ℝ)*p.value G.direct ≤ (G.bypass : ℝ)+((d-1:ℕ):ℝ)*N at chargeZ
  have eq : A + C + G.direct = G.transfer U := by
    dsimp only [A,C]
    abel
  have hM : p.value (G.transfer U) ≤ p.value A + p.value C + p.value G.direct := by
    rw [← eq]
    exact (p.unit.add _ _).trans (add_le_add (p.unit.add _ _) le_rfl)
  have chargeM := mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg d : (0:ℝ)≤d)
  rw [mul_add,mul_add] at chargeM
  have hsplit : S = (G.bypass : ℝ)+k+(G.adjacent.wires U : ℝ) := by
    dsimp only [S,k]
    exact_mod_cast G.wires_split_skip U
  change (d:ℝ)*p.value (G.transfer U) ≤ S+((d-1:ℕ):ℝ)*N+((d-1:ℕ):ℝ)*c
  linarith only [chargeM,chargeA,chargeC,chargeZ,hsplit]

/-- The explicit improved error for depth d≥3. Equivalently the final
term is C_d*(N*S^(d−2))^(1/(d−1)), where C_d =
4(d−1)*(d−2)^(1/(d−1)). -/
theorem price_skip_general (hd : 3 ≤ d) (p : TensorPrice K ℝ d)
    {ψ : Matrix O I K → ℝ} (q : UnitPrice ψ (d-1))
    (interpolate : ∀ M : Matrix O I K, p.value M ^ d ≤ (M.rank : ℝ) * ψ M ^ (d-1)) :
    (d : ℝ) * p.value (G.transfer U) ≤
      (G.wires U : ℝ) + ((d-1 : ℕ) : ℝ)*(Fintype.card O : ℝ) +
        ((d-1 : ℕ) : ℝ) * (4 * ((((d-2 : ℕ) : ℝ) *
          (Fintype.card O : ℝ) * (G.wires U : ℝ)^(d-2)) ^
          (1 / ((d-1 : ℕ) : ℝ)))) := by
  let B := ((d-2:ℕ):ℝ)*(Fintype.card O:ℝ)*(G.wires U:ℝ)^(d-2)
  let c : ℝ := 4 * B^(1/((d-1:ℕ):ℝ))
  have hB : 0≤B := by dsimp [B]; positivity
  have hc : 0≤c := mul_nonneg (by norm_num) (Real.rpow_nonneg hB _)
  have cert : (4:ℝ)^(d-1)*((d-2:ℕ):ℝ)*(Fintype.card O:ℝ)*(G.wires U:ℝ)^(d-2)
      ≤ c^(d-1) := by
    dsimp only [c]
    rw [mul_pow,root_pow_nat B hB (by omega : 0<d-1)]
    dsimp only [B]
    exact le_of_eq (by ring)
  exact G.price_skip_certificate U hd p q interpolate hc cert

/-- An explicit size lower bound without the wire count in the
correction term, using a power certificate for the relative deficit. -/
theorem price_skip_deficit (hd : 3 ≤ d) (p : TensorPrice K ℝ d)
    {ψ : Matrix O I K → ℝ} (q : UnitPrice ψ (d-1))
    (interpolate : ∀ M : Matrix O I K, p.value M ^ d ≤ (M.rank : ℝ) * ψ M ^ (d-1))
    {δ : ℝ} (hδ : 0≤δ)
    (large : (4:ℝ)^(d-1)*((d-2:ℕ):ℝ)*(Fintype.card O:ℝ)*(d:ℝ)^(d-2)
      ≤ δ^(d-1) * p.value (G.transfer U)) :
    ((d:ℝ)-((d-1:ℕ):ℝ)*δ)*p.value (G.transfer U) ≤
      (G.wires U:ℝ)+((d-1:ℕ):ℝ)*(Fintype.card O:ℝ) := by
  let P := p.value (G.transfer U)
  let S : ℝ := G.wires U
  let N : ℝ := Fintype.card O
  have hP : 0≤P := p.unit.pos _
  have hN : 0≤N := Nat.cast_nonneg _
  have hS : 0≤S := Nat.cast_nonneg _
  change ((d:ℝ)-((d-1:ℕ):ℝ)*δ)*P ≤ S+((d-1:ℕ):ℝ)*N
  by_cases high : (d:ℝ)*P ≤ S
  · have nonneg : 0≤((d-1:ℕ):ℝ)*δ*P := by positivity
    have nn : 0≤((d-1:ℕ):ℝ)*N := by positivity
    linarith only [high,nonneg,nn]
  let c := δ*P
  have hc : 0≤c := mul_nonneg hδ hP
  have cert : (4:ℝ)^(d-1)*((d-2:ℕ):ℝ)*N*S^(d-2) ≤ c^(d-1) := by
    calc
      _ ≤ (4:ℝ)^(d-1)*((d-2:ℕ):ℝ)*N*((d:ℝ)*P)^(d-2) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hS (le_of_not_ge high) _) (by positivity)
      _ = ((4:ℝ)^(d-1)*((d-2:ℕ):ℝ)*N*(d:ℝ)^(d-2))*P^(d-2) := by rw [mul_pow]; ring
      _ ≤ (δ^(d-1)*P)*P^(d-2) := mul_le_mul_of_nonneg_right large (pow_nonneg hP _)
      _ = c^(d-1) := by
        dsimp only [c]
        rw [mul_pow, mul_assoc, ← pow_succ', show d-2+1=d-1 by omega]
  have h := G.price_skip_certificate U hd p q interpolate hc cert
  change (d:ℝ)*P ≤ S+((d-1:ℕ):ℝ)*N+((d-1:ℕ):ℝ)*c at h
  dsimp only [c] at h
  linarith only [h]

end Net
end FourierEndpoint.WireNetwork
