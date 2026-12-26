import WirePacked

namespace FourierEndpoint.WireNetwork

theorem packed_ratio {d : ℕ} (hd : 2 ≤ d) {P S R C a : ℝ}
    (hP : 0 ≤ P) (hS : 0 ≤ S) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (estimate : (d:ℝ)*P ≤ S+C*(R*S^(d-2))^(1/((d-1:ℕ):ℝ)))
    (had : a ≤ d)
    (test : C^(d-1)*R*a^(d-2) ≤ ((d:ℝ)-a)^(d-1)*P) :
    a*P ≤ S := by
  by_contra! low
  have hterm : C*(R*S^(d-2))^(1/((d-1:ℕ):ℝ)) ≤ ((d:ℝ)-a)*P := by
    apply (pow_le_pow_iff_left₀ (by positivity) (mul_nonneg (sub_nonneg.mpr had) hP)
      (by omega : d-1≠0)).mp
    rw [mul_pow, FirstSkip.root_pow d hd (by positivity), mul_pow]
    calc
      _ ≤ C^(d-1)*(R*(a*P)^(d-2)) := by gcongr
      _ = C^(d-1)*R*a^(d-2)*P^(d-2) := by rw [mul_pow]; ring
      _ ≤ ((d:ℝ)-a)^(d-1)*P*P^(d-2) := mul_le_mul_of_nonneg_right test (by positivity)
      _ = _ := by rw [mul_assoc,← pow_succ', show d-2+1=d-1 by omega]
  linarith only [estimate,low,hterm]

theorem packed_relative {d : ℕ} (hd : 2 ≤ d) {P S R C δ : ℝ}
    (hP : 0 ≤ P) (hS : 0 ≤ S) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (estimate : (d:ℝ)*P ≤ S+C*(R*S^(d-2))^(1/((d-1:ℕ):ℝ)))
    (hδ : 0 ≤ δ) (large : C^(d-1)*R ≤ δ^(d-1)*(d:ℝ)*P) :
    (d:ℝ)*(1-δ)*P ≤ S := by
  rcases le_total 1 δ with h | h
  · exact (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sub_nonpos.mpr h)) hP).trans hS
  have hle : (d:ℝ)*(1-δ) ≤ d := mul_le_of_le_one_right (by positivity) (by linarith)
  apply packed_ratio hd hP hS hR hC estimate hle
  calc
    _ ≤ (δ^(d-1)*(d:ℝ)*P)*(d:ℝ)^(d-2) :=
      mul_le_mul large (pow_le_pow_left₀ (mul_nonneg (by positivity) (sub_nonneg.mpr h)) hle _)
        (pow_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr h)) _) (by positivity)
    _ = _ := by
      rw [show (d:ℝ)-d*(1-δ)=δ*d by ring, mul_pow, show d-1=d-2+1 by omega]
      ring

namespace Net

variable {K I O V : Type*} {d : ℕ} [Field K] [DecidableEq K]
  [Fintype I] [Fintype O] [DecidableEq V] (G : Net K I O V d)

theorem price_packed_all (hd : 2 ≤ d) (p : TensorPrice K ℝ d)
    (q : TensorPrice K ℝ (d-1)) (U : Finset V)
    (interpolate : ∀ M : Matrix O I K, p.value M ^ d ≤ (M.rank : ℝ) * q.value M ^ (d-1)) :
    (d : ℝ) * p.value (G.transfer U) ≤ (G.wires U : ℝ) + cutFactor d (d-1) *
        (((min (Fintype.card I) (Fintype.card O) : ℕ) : ℝ) * (G.wires U : ℝ)^(d-2)) ^
          (1 / ((d-1 : ℕ) : ℝ)) := by
  rcases eq_or_lt_of_le hd with e | h
  · subst d
    have h := G.price_two_min p U q.unit
      (fun M => by simpa only [show 2-1=1 from rfl,pow_one] using interpolate M)
    norm_num [cutFactor_two,cutFactor,cutTerm] at *
    exact h
  · exact G.price_packed h p q U interpolate

theorem price_packed_relative (hd : 2 ≤ d) (p : TensorPrice K ℝ d)
    (q : TensorPrice K ℝ (d-1)) (U : Finset V)
    (interpolate : ∀ M : Matrix O I K, p.value M ^ d ≤ (M.rank : ℝ) * q.value M ^ (d-1))
    {δ : ℝ} (hδ : 0 ≤ δ)
    (large : cutFactor d (d-1)^(d-1)*↑(min (Fintype.card I) (Fintype.card O)) ≤
      δ^(d-1)*(d:ℝ)*p.value (G.transfer U)) :
    (d:ℝ)*(1-δ)*p.value (G.transfer U) ≤ (G.wires U:ℝ) :=
  packed_relative hd (p.unit.pos _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (cutFactor_nonneg _ _) (G.price_packed_all hd p q U interpolate) hδ large

end Net

end FourierEndpoint.WireNetwork
