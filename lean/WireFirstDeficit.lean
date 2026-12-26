import WireFirstComplete
import WireFirstSkipArith
import WireTwo

/-! Relative deficit and the depth-two boundary of the complete
first-missing-layer wire inequality. -/
namespace FourierEndpoint.FirstSkip

/-- Convert the sharp first-missing estimate into a wire lower bound
without the wire count on its right-hand side. The parameter δ here is
the relative loss of the leading coefficient d. -/
theorem relative_complete (d : ℕ) (hd : 2 ≤ d) {P S N δ : ℝ}
    (hP : 0≤P) (hS : 0≤S) (hN : 0≤N) (hδ : 0≤δ)
    (estimate : (d:ℝ)*P ≤ S+(((d-1:ℕ):ℝ)^2)*
      (N*S^(d-2))^(1/((d-1:ℕ):ℝ)))
    (large : (((d-1:ℕ):ℝ)^2)^(d-1)*N ≤ δ^(d-1)*(d:ℝ)*P) :
    (d:ℝ)*(1-δ)*P ≤ S := by
  let r : ℝ := ((d-1:ℕ):ℝ)^2
  let t : ℝ := (N*S^(d-2))^(1/((d-1:ℕ):ℝ))
  have hr : 0≤r := sq_nonneg _
  have hNS : 0≤N*S^(d-2) := mul_nonneg hN (pow_nonneg hS _)
  have ht : 0≤t := Real.rpow_nonneg hNS _
  have hdcast : (0:ℝ)≤d := Nat.cast_nonneg _
  by_cases high : (d:ℝ)*P≤S
  · exact (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (sub_le_self 1 hδ) hdcast).trans_eq (mul_one _)) hP).trans high
  have hcoef : (r*t)^(d-1) ≤ ((d:ℝ)*δ*P)^(d-1) := calc
    _ = r^(d-1)*(N*S^(d-2)) := by rw [mul_pow,show t^(d-1)=N*S^(d-2) by exact root_pow d hd hNS]
    _ ≤ r^(d-1)*(N*((d:ℝ)*P)^(d-2)) := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hr _)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hS (le_of_not_ge high) _) hN
    _ = (r^(d-1)*N)*((d:ℝ)^ (d-2)*P^(d-2)) := by rw [mul_pow,mul_assoc]
    _ ≤ (δ^(d-1)*(d:ℝ)*P)*((d:ℝ)^(d-2)*P^(d-2)) :=
      mul_le_mul_of_nonneg_right large (by positivity)
    _ = ((d:ℝ)*δ*P)^(d-1) := by
      rw [mul_pow,mul_pow,show d-1=d-2+1 by omega]
      simp only [pow_succ]
      ring
  have hcharge : r*t ≤ (d:ℝ)*δ*P :=
    (pow_le_pow_iff_left₀ (mul_nonneg hr ht) (by positivity)
      (by omega : d-1≠0)).mp hcoef
  change (d:ℝ)*P ≤ S+r*t at estimate
  linarith only [estimate,hcharge]

/-- At d=2 the sharp error is exactly N, independent of the wire count.
This includes S=0 because the natural power is S^0=1. -/
theorem depth_two_error (N S : ℝ) :
    (((2-1:ℕ):ℝ)^2)*(N*S^(2-2:ℕ))^(1/((2-1:ℕ):ℝ))=N := by
  norm_num [Real.rpow_one]

/-- Explicit dimension-dependent relative loss; E is the spectral
exponent, kept abstract here to separate real arithmetic from geometry. -/
noncomputable def delta (d : ℕ) (N E : ℝ) : ℝ :=
  (((d-1:ℕ):ℝ)^2)*(d:ℝ)^(-1/((d-1:ℕ):ℝ))*N^(-(E-1)/((d-1:ℕ):ℝ))

theorem delta_nonneg (d : ℕ) {N E : ℝ} (hN : 0≤N) : 0≤delta d N E := by
  unfold delta
  exact mul_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    (Real.rpow_nonneg hN _)

/-- The explicit δ meets the sharp relative-deficit certificate exactly. -/
theorem delta_large (d : ℕ) (hd : 2≤d) {N E : ℝ} (hN : 0<N) :
    (((d-1:ℕ):ℝ)^2)^(d-1)*N = (delta d N E)^(d-1)*(d:ℝ)*N^E := by
  have hdp : (0:ℝ)<d := Nat.cast_pos.mpr (by omega)
  have hrp : (0:ℝ)<((d-1:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  have a : ((d:ℝ)^(-1/((d-1:ℕ):ℝ)))^(d-1)*(d:ℝ)=1 := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hdp.le]
    rw [show -1/((d-1:ℕ):ℝ)*((d-1:ℕ):ℝ) = (-1:ℝ) by
      exact div_mul_cancel₀ _ hrp.ne',Real.rpow_neg_one,inv_mul_cancel₀ hdp.ne']
  have b : (N^(-(E-1)/((d-1:ℕ):ℝ)))^(d-1)*N^E=N := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hN.le,← Real.rpow_add hN]
    rw [show -(E-1)/((d-1:ℕ):ℝ)*((d-1:ℕ):ℝ)+E=1 by
      rw [div_mul_cancel₀ _ hrp.ne']; ring,Real.rpow_one]
  symm
  calc
    _ = ((((d-1:ℕ):ℝ)^2)^(d-1)*
      (((d:ℝ)^(-1/((d-1:ℕ):ℝ)))^(d-1)*(d:ℝ)))*
      ((N^(-(E-1)/((d-1:ℕ):ℝ)))^(d-1)*N^E) := by
        unfold delta
        rw [mul_pow,mul_pow]
        ring
    _ = _ := by rw [a,b,mul_one]

/-- The explicit relative formula at d=2 is exactly 2P−N. -/
theorem delta_depth_two {N E : ℝ} (hN : 0<N) :
    (2:ℝ)*(1-delta 2 N E)*N^E = 2*N^E-N := by
  have h := delta_large 2 (by norm_num) (E:=E) hN
  norm_num at h
  linarith only [h]

end FourierEndpoint.FirstSkip

namespace FourierEndpoint.WireNetwork.Net

universe u v w
variable {K : Type*} {I : Type u} {O : Type v} {V : Type w} {d : ℕ}
    [Field K] [DecidableEq K] [Fintype I] [Fintype O] [DecidableEq V]
    (G : Net K I O V d) (U : Finset V)

/-- The complete first-missing bound at every depth d≥2. Its depth-two
branch is the existing exact direct-wire theorem. -/
theorem price_first_all (hd : 2≤d) (p : TensorPrice K ℝ d)
    (q : TensorPrice K ℝ (d-1))
    (interpolate : ∀ M : Matrix O I K, p.value M ^ d ≤ (M.rank : ℝ)*q.value M^(d-1)) :
    (d:ℝ)*p.value (G.transfer U) ≤ (G.wires U:ℝ) +
      (((d-1:ℕ):ℝ)^2) *
      ((Fintype.card O:ℝ)*(G.wires U:ℝ)^(d-2))^(1/((d-1:ℕ):ℝ)) := by
  by_cases h : 3≤d
  · exact G.price_first_complete U h p q interpolate
  have h2 : d=2 := by omega
  subst d
  rw [FourierEndpoint.FirstSkip.depth_two_error]
  exact price_two p G U q.unit (fun M => by simpa only [show 2-1=1 from rfl,pow_one] using interpolate M)

/-- The normalized relative-deficit corollary on the original network.
No local cut, price-volume or padding hypotheses are left over. -/
theorem price_first_complete_deficit (hd : 2≤d) (p : TensorPrice K ℝ d)
    (q : TensorPrice K ℝ (d-1))
    (interpolate : ∀ M : Matrix O I K, p.value M ^ d ≤ (M.rank : ℝ)*q.value M^(d-1))
    {δ : ℝ} (hδ : 0≤δ)
    (large : (((d-1:ℕ):ℝ)^2)^(d-1)*(Fintype.card O : ℝ) ≤
      δ^(d-1)*(d:ℝ)*p.value (G.transfer U)) :
    (d:ℝ)*(1-δ)*p.value (G.transfer U) ≤ (G.wires U:ℝ) :=
  FourierEndpoint.FirstSkip.relative_complete d hd (p.unit.pos _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) hδ (G.price_first_all U hd p q interpolate) large

end FourierEndpoint.WireNetwork.Net

#print axioms FourierEndpoint.FirstSkip.relative_complete
#print axioms FourierEndpoint.FirstSkip.depth_two_error
#print axioms FourierEndpoint.FirstSkip.delta_large
#print axioms FourierEndpoint.FirstSkip.delta_depth_two
#print axioms FourierEndpoint.WireNetwork.Net.price_first_all
#print axioms FourierEndpoint.WireNetwork.Net.price_first_complete_deficit
