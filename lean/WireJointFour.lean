import WireCutBudget

open Finset

namespace FourierEndpoint.WireNetwork

theorem amgm_four {x a b c e : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (he : 0 ≤ e) (h : x^4 ≤ a*b*c*e) :
    4*x ≤ a+b+c+e := by
  let f (i : ℕ) := if i = 0 then a else if i = 1 then b else if i = 2 then c else e
  have hf (i : ℕ) : 0 ≤ f i := by unfold f; split_ifs <;> assumption
  have hh := product_le_mean_pow f hf 4
  norm_num [prod_range_succ,sum_range_succ,f] at hh
  have := (pow_le_pow_iff_left₀ hx (by positivity : 0 ≤ (a+b+c+e)/4) (by decide : 4 ≠ 0)).mp
    (h.trans hh)
  linarith

theorem weighted_four {A B x b c y k R z θ : ℝ} (ht : 0 < θ) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hx : 0 ≤ x) (hu : 0 ≤ b) (hv : 0 ≤ c) (hy : 0 ≤ y) (hk : 0 ≤ k) (hr : 0 ≤ R)
    (hz : 0 ≤ z) (hl : z < 1)
    (hA : A^4 ≤ x*b*c*y) (hB : B^4 ≤ R*(x*k*y)) :
    4*z*(A+B) ≤ x+b+c+y+θ*k + z^4/(1-z^2)^2*(R/θ) := by
  have hp : 0 < 1-z^2 := by nlinarith
  have h₁ : 4*(z*A) ≤ z^2*x+b+c+z^2*y := by
    apply amgm_four (by positivity) (by positivity) hu hv (by positivity)
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left hA (pow_nonneg hz 4)).trans_eq (by ring)
  have h₂ : 4*(z*B) ≤ (1-z^2)*x+θ*k+(1-z^2)*y+z^4/(1-z^2)^2*(R/θ) := by
    apply amgm_four (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left hB (pow_nonneg hz 4)).trans_eq (by field_simp)
  linarith only [h₁,h₂]

namespace Net

variable {K I O V : Type*} [Field K] [DecidableEq K]
  [Fintype I] [Fintype O] [Fintype V] [DecidableEq V] (G : Net K I O V 4)

theorem boundary_to_layer (hb : G.BoundaryAdjacent) (i : ℕ) (hi : i = 0 ∨ i = 3) :
    G.cutCount univ i ≤ G.adjacent.layer univ i := by
  rw [← G.adjacent.layered_cut_eq_layer G.isLayered_adjacent i]
  apply card_le_card
  intro e he
  obtain ⟨hw,hs,ht⟩ := (mem_filter.mp he).2
  have hadj : G.padStart e.1 + 1 = G.padEnd e.2 := by
    rcases e with ⟨s|s,t|t⟩
    · exact (hb.source t s (by simpa [padWeight] using hw)).symm
    · simp [padWeight,hb.direct] at hw
    · have ps := G.forward.pos s
      have pt := G.below t
      simp only [padStart,padEnd] at hs ht
      omega
    · exact hb.sink t s (by simpa [padWeight] using hw)
  exact mem_filter.mpr ⟨mem_univ _,by rwa [G.adjacent_weight (by decide),ite_eq_left hadj],hs,ht⟩

theorem price_four_boundary_rate (hb : G.BoundaryAdjacent) (p : TensorPrice K ℝ 4)
    (q : TensorPrice K ℝ 3)
    (interp : ∀ M : Matrix O I K, p.value M ^ 4 ≤ (M.rank : ℝ) * q.value M ^ 3)
    {z θ : ℝ} (ht : 0 < θ) (hz : 0 ≤ z) (hl : z < 1) :
    4*z*p.value (G.transfer univ) ≤ (G.wires univ : ℝ) -
      (1-θ)*((G.wires univ:ℝ)-G.adjacent.wires univ) +
      z^4/(1-z^2)^2 * (↑(min (Fintype.card I) (Fintype.card O))/θ) := by
  let A := G.adjacent.transfer univ
  let B := (G.trim 1).transfer univ - (G.trim 2).transfer univ
  let L (i : ℕ) := (G.adjacent.layer univ i : ℝ)
  have ht1 : G.trim 1 = G := hb.trim_one.trans G.trim_zero
  have ht2 : G.trim 2 = G.adjacent := (hb.trim_last (by decide)).symm.trans (G.trim_top (by decide))
  have split : G.transfer univ = A+B := by
    dsimp [A,B]
    rw [ht1,ht2]
    abel
  have hv := G.adjacent.price_volume p G.isLayered_adjacent univ
  rw [volume,Nat.cast_prod] at hv
  norm_num [prod_range_succ] at hv
  have hB : p.value B ^ 4 ≤ (↑(min (Fintype.card I) (Fintype.card O)) : ℝ) *
      (L 0 * G.skips univ 1 * L 3) := by
    have hj : 1 ∈ range (4-1) := by decide
    obtain ⟨_, hq⟩ := G.rank_and_volume (by decide) univ q 1 hj
    norm_num [prod_range_succ] at hq
    refine (interp B).trans (mul_le_mul (Nat.cast_le.mpr
      (le_min B.rank_le_card_width B.rank_le_card_height)) (hq.trans ?_)
      (pow_nonneg (q.unit.pos _) _) (by positivity))
    have h₀ : (G.classCut univ 1 0 : ℝ) ≤ L 0 := Nat.cast_le.mpr
      ((G.classCut_le_original univ 1 0 (by decide)).trans (G.boundary_to_layer hb 0 (.inl rfl)))
    have h₁ : (G.classCut univ 1 1 : ℝ) ≤ G.skips univ 1 :=
      Nat.cast_le.mpr (G.classCut_le_skips univ 1 hj)
    have h₂ : (G.classCut univ 1 2 : ℝ) ≤ L 3 := Nat.cast_le.mpr
      ((G.classCut_le_original univ 1 2 (by decide)).trans (G.boundary_to_layer hb 3 (.inr rfl)))
    exact mul_le_mul (mul_le_mul h₀ h₁ (by positivity) (Nat.cast_nonneg _)) h₂
      (by positivity) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have bound := weighted_four ht (p.unit.pos A) (p.unit.pos B) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) hz hl hv hB
  have lay : L 0+L 1+L 2+L 3 ≤ (G.adjacent.wires univ:ℝ) := by
    have h : ∑ k ∈ range 4, G.adjacent.layer univ k ≤ G.adjacent.wires univ := by
      rw [G.adjacent.layers_sum]
      exact Nat.le_add_left _ _
    norm_num [sum_range_succ] at h
    unfold L
    exact_mod_cast h
  have skip : (G.skips univ 1 : ℝ) = G.wires univ - (G.adjacent.wires univ:ℝ) := by
    rw [skips,Nat.cast_sub (G.wires_trim_succ univ 1),ht1,ht2]
  rw [split]
  apply (mul_le_mul_of_nonneg_left (p.unit.add A B) (by positivity : 0 ≤ 4*z)).trans
  dsimp only [L] at bound lay
  rw [skip] at bound
  linarith only [bound,lay]

theorem price_four_boundary (hb : G.BoundaryAdjacent) (p : TensorPrice K ℝ 4)
    (q : TensorPrice K ℝ 3)
    (interp : ∀ M : Matrix O I K, p.value M ^ 4 ≤ (M.rank : ℝ) * q.value M ^ 3)
    {z : ℝ} (hz : 0 ≤ z) (hl : z < 1) :
    4*z*p.value (G.transfer univ) ≤ (G.wires univ : ℝ) +
      z^4/(1-z^2)^2 * ↑(min (Fintype.card I) (Fintype.card O)) := by
  simpa using G.price_four_boundary_rate hb p q interp zero_lt_one hz hl

omit [Fintype V] in
theorem price_four_joint [DecidableEq I] [DecidableEq O] (p : TensorPrice K ℝ 4)
    (q : TensorPrice K ℝ 3) (U : Finset V)
    (interp : ∀ M : Matrix O I K, p.value M ^ 4 ≤ (M.rank : ℝ) * q.value M ^ 3)
    {z : ℝ} (hz : 0 ≤ z) (hl : z < 1) :
    4*z*p.value (G.transfer U) ≤ (G.wires U : ℝ) +
      ((Fintype.card I:ℝ)+Fintype.card O) +
      z^4/(1-z^2)^2 * ↑(min (Fintype.card I) (Fintype.card O)) := by
  classical
  let C := G.restrictActive U
  have hb := C.singleRelay_boundary (by decide)
  have h := (C.singleRelay (by decide)).price_four_boundary hb p q interp hz hl
  rw [C.singleRelay_full_transfer (by decide), C.singleRelay_full_wires (by decide)] at h
  simp only [C,restrictActive_transfer,restrictActive_wires] at h
  norm_num at h ⊢
  exact h

end Net
end FourierEndpoint.WireNetwork
