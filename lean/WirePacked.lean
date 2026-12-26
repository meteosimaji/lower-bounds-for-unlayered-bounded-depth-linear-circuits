import WireSingleRelay
import WireCutSuffix
import WireFirstDeficit

open Finset

namespace FourierEndpoint.WireNetwork

noncomputable def cutTerm (d r : ℕ) : ℝ :=
  ((r : ℝ)^r / ((d-2 : ℕ) : ℝ)^(d-2)) ^ (1 / ((d-1 : ℕ) : ℝ))

noncomputable def cutFactor (d L : ℕ) : ℝ :=
  ((d-1 : ℕ) : ℝ) * ∑ r ∈ range L, cutTerm d r

theorem cutFactor_nonneg (d L : ℕ) : 0 ≤ cutFactor d L := by
  unfold cutFactor cutTerm
  exact mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => by positivity)

theorem cutFactor_le (d L : ℕ) (hL : L ≤ d-1) :
    cutFactor d L ≤ ((d-1 : ℕ) : ℝ) * L := by
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have e (r : ℕ) (hr : r ∈ range L) : cutTerm d r ≤ 1 := by
    have hrle : r ≤ d-2 := by have := mem_range.mp hr; omega
    unfold cutTerm
    apply Real.rpow_le_one (by positivity) _ (by positivity)
    by_cases hz : d-2 = 0
    · simp [hz,show r = 0 by omega]
    have hone : (1:ℝ) ≤ ((d-2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ d-2 by omega)
    apply div_le_one_of_le₀ _ (by positivity)
    exact (pow_le_pow_left₀ (Nat.cast_nonneg r) (Nat.cast_le.mpr hrle) r).trans
      (pow_le_pow_right₀ hone hrle)
  simpa using sum_le_sum e

theorem cutFactor_two : cutFactor 2 1 = 1 := by
  norm_num [cutFactor,cutTerm]

theorem cutFactor_four_relay : cutFactor 4 1 = 3 * ((1 : ℝ)/4)^(1/(3:ℝ)) := by
  norm_num [cutFactor,cutTerm]

private theorem suffix_sum (d a p : ℕ) :
    (∑ j ∈ Ico a p, cutTerm d (p-(j+1))) = ∑ r ∈ range (p-a), cutTerm d r := by
  apply sum_bij (fun j _ => p-(j+1))
  · intro j hj
    rw [mem_Ico] at hj
    rw [mem_range]
    omega
  · intro j hj k hk h
    rw [mem_Ico] at hj hk
    omega
  · intro r hr
    rw [mem_range] at hr
    exact ⟨p-(r+1),mem_Ico.mpr (by omega),by omega⟩
  · intros
    rfl

namespace Net

variable {K I O V : Type*} {d : ℕ} [Field K] [DecidableEq K]
  [Fintype I] [Fintype O] [Fintype V] [DecidableEq V] (G : Net K I O V d)

theorem cutError_suffix (U : Finset V) (j p : ℕ) (hj : j+1 < d)
    (hp : p = d-1 ∨ (p = d-2 ∧ G.BoundaryAdjacent)) (hjp : j < p) :
    G.cutError U j ≤ cutTerm d (p-(j+1)) *
      (((min (Fintype.card I) (Fintype.card O) : ℕ) : ℝ) * (G.wires U : ℝ)^(d-2)) ^
        (1 / ((d-1 : ℕ) : ℝ)) := by
  unfold cutError cutTerm
  rw [← Real.mul_rpow (by positivity) (by positivity)]
  apply Real.rpow_le_rpow (by positivity) _ (by positivity)
  apply (mul_le_mul (Nat.cast_le.mpr (G.classRankCap_le_endpoints U j))
    (G.otherCuts_suffix U j p hj hp hjp) (by positivity) (by positivity)).trans
  rw [div_pow]
  exact le_of_eq (by ring)

theorem cutError_zero (hd : 2 ≤ d) (U : Finset V) (j : ℕ) (hj : j ∈ range (d-1))
    (he : G.trim (j+1) = G.trim j) : G.cutError U j = 0 := by
  have e := G.classRankCap_le_skips U j hj
  simp only [skips,he,Nat.sub_self,Nat.le_zero] at e
  have pos : 0 < ((d-1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < d-1 by omega)
  rw [cutError,e,Nat.cast_zero,zero_mul,Real.zero_rpow (by positivity)]

theorem price_packed_interval (hd : 3 ≤ d) (p : TensorPrice K ℝ d)
    (q : TensorPrice K ℝ (d-1)) (U : Finset V)
    (interpolate : ∀ M : Matrix O I K, p.value M ^ d ≤ (M.rank : ℝ) * q.value M ^ (d-1))
    (a t : ℕ) (ht : t = d-1 ∨ (t = d-2 ∧ G.BoundaryAdjacent))
    (he : ∀ j ∈ range (d-1), j ∉ Ico a t → G.trim (j+1) = G.trim j) :
    (d : ℝ) * p.value (G.transfer U) ≤ (G.wires U : ℝ) + cutFactor d (t-a) *
        (((min (Fintype.card I) (Fintype.card O) : ℕ) : ℝ) * (G.wires U : ℝ)^(d-2)) ^
          (1 / ((d-1 : ℕ) : ℝ)) := by
  have sub : Ico a t ⊆ range (d-1) := by
    intro j hj
    rw [mem_Ico] at hj
    rw [mem_range]
    omega
  refine (G.price_cut_profile hd p q U interpolate).trans (add_le_add le_rfl ?_)
  rw [cutFactor, mul_assoc, ← suffix_sum d a t, Finset.sum_mul]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [← sum_subset sub (fun j hj h' => G.cutError_zero (by omega) U j hj (he j hj h'))]
  apply sum_le_sum
  intro j hj
  have := mem_range.mp (sub hj)
  exact G.cutError_suffix U j t (by omega) ht (mem_Ico.mp hj).2

omit [Fintype V] in
theorem price_packed (hd : 3 ≤ d) (p : TensorPrice K ℝ d)
    (q : TensorPrice K ℝ (d-1)) (U : Finset V)
    (interpolate : ∀ M : Matrix O I K, p.value M ^ d ≤ (M.rank : ℝ) * q.value M ^ (d-1)) :
    (d : ℝ) * p.value (G.transfer U) ≤ (G.wires U : ℝ) + cutFactor d (d-1) *
        (((min (Fintype.card I) (Fintype.card O) : ℕ) : ℝ) * (G.wires U : ℝ)^(d-2)) ^
          (1 / ((d-1 : ℕ) : ℝ)) := by
  classical
  have h := (G.restrictActive U).price_packed_interval hd p q univ interpolate 0 (d-1) (.inl rfl)
    (by intro j hj he; exact (he (mem_Ico.mpr ⟨Nat.zero_le _,mem_range.mp hj⟩)).elim)
  simpa only [restrictActive_transfer, restrictActive_wires,Nat.sub_zero] using h

omit [Fintype V] in
theorem price_packed_relay [DecidableEq I] [DecidableEq O] (hd : 3 ≤ d)
    (p : TensorPrice K ℝ d) (q : TensorPrice K ℝ (d-1)) (U : Finset V)
    (interpolate : ∀ M : Matrix O I K, p.value M ^ d ≤ (M.rank : ℝ) * q.value M ^ (d-1)) :
    (d : ℝ) * p.value (G.transfer U) ≤
      ((G.wires U + (Fintype.card I + Fintype.card O) : ℕ) : ℝ) +
      cutFactor d (d-3) *
        (((min (Fintype.card I) (Fintype.card O) : ℕ) : ℝ) *
          ((G.wires U + (Fintype.card I + Fintype.card O) : ℕ) : ℝ)^(d-2)) ^
            (1 / ((d-1 : ℕ) : ℝ)) := by
  classical
  let C := G.restrictActive U
  have hb := C.singleRelay_boundary hd
  have h := (C.singleRelay hd).price_packed_interval hd p q univ
    interpolate 1 (d-2) (.inr ⟨rfl,hb⟩) (by
      intro j hj he
      rw [mem_Ico] at he
      rw [mem_range] at hj
      rcases (show j = 0 ∨ j = d-2 by omega) with rfl|rfl
      · exact hb.trim_one
      · exact hb.trim_last hd)
  rw [C.singleRelay_full_transfer hd, C.singleRelay_full_wires hd, show d-2-1 = d-3 by omega] at h
  simpa only [C,restrictActive_transfer,restrictActive_wires] using h

end Net
end FourierEndpoint.WireNetwork
