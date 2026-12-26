import WireJointFour
import WireCut

open Finset

namespace FourierEndpoint.WireNetwork.Net

variable {K I O V : Type*} [Field K] [DecidableEq K]
  [Fintype I] [Fintype O] [Fintype V] [DecidableEq V] (G : Net K I O V 4)

theorem four_excess (hb : G.BoundaryAdjacent) :
    G.excess univ + G.adjacent.wires univ ≤ G.wires univ := by
  rw [excess, ← G.adjacent.labelCount_eq univ, ← G.labelCount_eq univ, card_filter,
    card_filter, ← sum_add_distrib]
  apply sum_le_sum
  intro e _
  rw [G.adjacent_weight (by decide)]
  by_cases h : G.padWeight univ e = 0
  · simp [h]
  have span : G.padEnd e.2 ≤ G.padStart e.1 + 2 := by
    rcases e with ⟨s|s,t|t⟩
    · have one := hb.source t s (by simpa [padWeight] using h)
      simp [padEnd,padStart,one]
    · simp [padWeight,hb.direct] at h
    · have l := G.forward.pos s
      have u := G.below t
      simp only [padEnd,padStart]
      omega
    · have two := hb.sink t s (by simpa [padWeight] using h)
      simp only [padEnd,padStart]
      omega
  by_cases h' : G.padStart e.1 + 1 = G.padEnd e.2
  · rw [ite_eq_left h']; simp [h,← h']
  · simp [h,h']
    omega

theorem price_four_blend_boundary (hb : G.BoundaryAdjacent) (p : TensorPrice K ℝ 4)
    (q : TensorPrice K ℝ 3)
    (interp : ∀ M : Matrix O I K, p.value M ^ 4 ≤ (M.rank : ℝ) * q.value M ^ 3)
    {z : ℝ} (hz : 0 ≤ z) (hl : z < 1) :
    (8*z+4)*p.value (G.transfer univ) ≤ 3*(G.wires univ:ℝ) +
      4*(z^4/(1-z^2)^2)*↑(min (Fintype.card I) (Fintype.card O)) := by
  classical
  have h := G.price_four_boundary_rate hb p q interp (by norm_num : (0:ℝ) < 1/2) hz hl
  have h₁ := G.price_excess (by decide) p univ
  norm_num at h₁
  have h₂ : (G.excess univ:ℝ) + G.adjacent.wires univ ≤ G.wires univ := by
    exact_mod_cast G.four_excess hb
  linarith only [h,h₁,h₂]

omit [Fintype V] in
theorem price_four_blend [DecidableEq I] [DecidableEq O] (p : TensorPrice K ℝ 4)
    (q : TensorPrice K ℝ 3) (U : Finset V)
    (interp : ∀ M : Matrix O I K, p.value M ^ 4 ≤ (M.rank : ℝ) * q.value M ^ 3)
    {z : ℝ} (hz : 0 ≤ z) (hl : z < 1) :
    (8*z+4)*p.value (G.transfer U) ≤ 3*((G.wires U : ℝ) +
      ((Fintype.card I:ℝ)+Fintype.card O)) +
      4*(z^4/(1-z^2)^2)*↑(min (Fintype.card I) (Fintype.card O)) := by
  classical
  let C := G.restrictActive U
  have hb := C.singleRelay_boundary (by decide)
  have h := (C.singleRelay (by decide)).price_four_blend_boundary hb p q interp hz hl
  rw [C.singleRelay_full_transfer (by decide), C.singleRelay_full_wires (by decide)] at h
  simp only [C,restrictActive_transfer,restrictActive_wires] at h
  norm_num at h ⊢
  exact h

end FourierEndpoint.WireNetwork.Net
