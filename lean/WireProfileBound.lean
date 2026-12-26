import WireCutProfile

open Finset

namespace FourierEndpoint.WireNetwork.Net

variable {K I O V : Type*} {d : ℕ} [Field K] [DecidableEq K]
  [Fintype I] [Fintype O] [Fintype V] [DecidableEq V] (G : Net K I O V d)

noncomputable def cutError (U : Finset V) (j : ℕ) : ℝ :=
  ((G.classRankCap U j : ℝ) * G.otherCuts U j) ^ (1 / ((d-1 : ℕ) : ℝ))

theorem cut_class (hd : 3 ≤ d) (p : TensorPrice K ℝ d)
    (q : TensorPrice K ℝ (d-1)) (U : Finset V)
    (interpolate : ∀ M : Matrix O I K, p.value M ^ d ≤ (M.rank : ℝ) * q.value M ^ (d-1))
    (j : ℕ) (hj : j ∈ range (d-1)) :
    (d : ℝ) * p.value ((G.trim j).transfer U - (G.trim (j+1)).transfer U) ≤
      (G.skips U j : ℝ) + ((d-1 : ℕ) : ℝ) * G.cutError U j := by
  obtain ⟨hr,hv⟩ := G.rank_and_volume hd U q j hj
  set B := (G.trim j).transfer U - (G.trim (j+1)).transfer U
  have hh := (interpolate B).trans (mul_le_mul (Nat.cast_le.mpr hr) hv
    (pow_nonneg (q.unit.pos B) _) (Nat.cast_nonneg _))
  rw [← prod_erase_mul _ _ hj, Nat.cast_mul] at hh
  unfold cutError
  apply FirstSkip.pay_class d (by omega) (p.unit.pos B) (Nat.cast_nonneg _) (by positivity)
  rw [FirstSkip.root_pow d (by omega) (by positivity)]
  refine hh.trans ?_
  rw [← mul_assoc, mul_comm _ (G.classCut U j j : ℝ)]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (G.classCut_le_skips U j hj)) (by positivity)

theorem price_cut_profile (hd : 3 ≤ d) (p : TensorPrice K ℝ d)
    (q : TensorPrice K ℝ (d-1)) (U : Finset V)
    (interpolate : ∀ M : Matrix O I K, p.value M ^ d ≤ (M.rank : ℝ) * q.value M ^ (d-1)) :
    (d : ℝ) * p.value (G.transfer U) ≤ (G.wires U : ℝ) +
      ((d-1 : ℕ) : ℝ) * ∑ j ∈ range (d-1), G.cutError U j := by
  have hsum := sum_le_sum (s := range (d-1)) (G.cut_class hd p q U interpolate)
  rw [sum_add_distrib, G.sum_skips (by omega) U, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  rw [G.transfer_split (by omega) U]
  refine (mul_le_mul_of_nonneg_left ((p.unit.add _ _).trans
    (add_le_add le_rfl (value_sum_le p _ _))) (Nat.cast_nonneg d)).trans ?_
  rw [mul_add]
  have hadj := G.adjacent.price_layered p G.isLayered_adjacent U
  linarith

theorem cutError_le (U : Finset V) (j : ℕ) (hj : j ∈ range (d-1)) :
    G.cutError U j ≤
      (((min (Fintype.card I) (Fintype.card O) : ℕ) : ℝ) * (G.wires U : ℝ)^(d-2)) ^
        (1 / ((d-1 : ℕ) : ℝ)) := by
  unfold cutError
  apply Real.rpow_le_rpow (by positivity) _ (by positivity)
  exact mul_le_mul (Nat.cast_le.mpr (G.classRankCap_le_endpoints U j))
    (by exact_mod_cast G.otherCuts_le U j hj) (by positivity) (by positivity)

omit [Fintype V] in
theorem price_first_min (hd : 3 ≤ d) (p : TensorPrice K ℝ d)
    (q : TensorPrice K ℝ (d-1)) (U : Finset V)
    (interpolate : ∀ M : Matrix O I K, p.value M ^ d ≤ (M.rank : ℝ) * q.value M ^ (d-1)) :
    (d : ℝ) * p.value (G.transfer U) ≤ (G.wires U : ℝ) +
      ((d-1 : ℕ) : ℝ)^2 *
        (((min (Fintype.card I) (Fintype.card O) : ℕ) : ℝ) * (G.wires U : ℝ)^(d-2)) ^
          (1 / ((d-1 : ℕ) : ℝ)) := by
  classical
  have h := (G.restrictActive U).price_cut_profile hd p q univ interpolate
  have hs := sum_le_sum (s := range (d-1)) ((G.restrictActive U).cutError_le univ)
  rw [sum_const, card_range, nsmul_eq_mul] at hs
  have h' := h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)))
  simpa only [restrictActive_transfer, restrictActive_wires, sq, mul_assoc] using h'

end FourierEndpoint.WireNetwork.Net
