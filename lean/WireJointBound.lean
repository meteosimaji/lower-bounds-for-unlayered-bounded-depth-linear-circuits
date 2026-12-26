import WireJoint

open Finset

namespace FourierEndpoint.WireNetwork

noncomputable def rankCharge (d J : ℕ) (z : ℝ) : ℝ :=
  (J:ℝ) * ((J:ℝ)*((d-2:ℕ):ℝ)/(1-z^d))^(d-2)

namespace Net

variable {K I O V : Type*} {d : ℕ} [Field K] [DecidableEq K]
  [Fintype I] [Fintype O] [Fintype V] [DecidableEq V] (G : Net K I O V d)

theorem price_joint_class (hd : 3 ≤ d) (p : TensorPrice K ℝ d) (q : TensorPrice K ℝ (d-1))
    (interp : ∀ M : Matrix O I K, p.value M ^ d ≤ (M.rank : ℝ) * q.value M ^ (d-1))
    {t z : ℝ} (ht : 0 < t) (hz : 0 ≤ z)
    (l : ℕ) (hl : ∀ i ∈ range d, G.adjacent.layer univ i ≤ G.adjacent.layer univ l)
    (j : ℕ) (hj : j ∈ range (d-1)) :
    (d:ℝ)*(z*p.value ((G.trim j).transfer univ - (G.trim (j+1)).transfer univ)) ≤
      t*(((d-2 : ℕ) : ℝ)*((G.adjacent.layer univ l:ℝ) +
        ((G.wires univ:ℝ)-G.adjacent.wires univ))) +
      z^d*G.skips univ j + (t^(d-2))⁻¹*↑(min (Fintype.card I) (Fintype.card O)) := by
  set B := (G.trim j).transfer univ - (G.trim (j+1)).transfer univ
  have hq := (G.rank_and_volume hd univ q j hj).2
  have h := (interp B).trans (mul_le_mul (Nat.cast_le.mpr
    (le_min B.rank_le_card_width B.rank_le_card_height)) hq
    (pow_nonneg (q.unit.pos _) _) (by positivity))
  rw [← prod_erase_mul _ _ hj,Nat.cast_mul,Nat.cast_prod] at h
  have total : (∑ i ∈ (range (d-1)).erase j, (G.classCut univ j i : ℝ)) ≤
      ((d-2 : ℕ) : ℝ)*((G.adjacent.layer univ l:ℝ) +
        ((G.wires univ:ℝ)-G.adjacent.wires univ)) := by
    have step (i : ℕ) (hi : i ∈ (range (d-1)).erase j) :
        (G.classCut univ j i : ℝ) ≤ (G.adjacent.layer univ l:ℝ) +
          ((G.wires univ:ℝ)-G.adjacent.wires univ) := by
      have hj' := mem_range.mp hj
      have hi' := mem_range.mp (mem_erase.mp hi).2
      refine (Nat.cast_le.mpr (G.classCut_le_original univ j i (by omega))).trans
        ((G.cut_le_layer_add (by omega) _).trans (add_le_add ?_ le_rfl))
      exact Nat.cast_le.mpr (hl _ (mem_range.mpr (by split <;> omega)))
    have hs := sum_le_sum step
    rwa [sum_const,nsmul_eq_mul,card_erase_of_mem hj,card_range,show d-1-1=d-2 by omega] at hs
  have prod : z^d ≤ t^(d-2)*z^d*(t^(d-2))⁻¹ := by
    rw [mul_comm (t^_),mul_assoc,mul_inv_cancel₀ (by positivity),mul_one]
  refine (amgm_class hd hj (fun i => (G.classCut univ j i : ℝ)) (fun _ => Nat.cast_nonneg _)
    (p.unit.pos _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    ht.le (pow_nonneg hz _) (by positivity) hz prod h).trans ?_
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left total ht.le)
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (G.classCut_le_skips univ j hj))
      (pow_nonneg hz _))) le_rfl

theorem price_joint_on (hd : 3 ≤ d) (p : TensorPrice K ℝ d) (q : TensorPrice K ℝ (d-1))
    (interp : ∀ M : Matrix O I K, p.value M ^ d ≤ (M.rank : ℝ) * q.value M ^ (d-1))
    (J : Finset ℕ) (sub : J ⊆ range (d-1)) (hj : 0 < J.card)
    (he : ∀ j ∈ range (d-1), j ∉ J → G.trim (j+1) = G.trim j)
    {z : ℝ} (hz : 0 ≤ z) (hz' : z < 1) :
    (d:ℝ)*z*p.value (G.transfer univ) ≤
      (G.wires univ:ℝ) + rankCharge d J.card z*↑(min (Fintype.card I) (Fintype.card O)) := by
  let t : ℝ := (1-z^d)/(J.card*((d-2:ℕ):ℝ))
  have hp : 0 < 1-z^d := sub_pos.mpr (pow_lt_one₀ hz hz' (by omega))
  have hm : 0 < ((d-2:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  have ht : 0 < t := by unfold t; positivity
  have hcost : t * (J.card*((d-2:ℕ):ℝ)) = 1-z^d := div_mul_cancel₀ _ (by positivity)
  obtain ⟨l,hl,hmax⟩ := exists_max_image (range d) (G.adjacent.layer univ)
    (nonempty_range_iff.mpr (by omega))
  let B := fun i => (G.trim i).transfer univ - (G.trim (i+1)).transfer univ
  have h₁ : (∑ j ∈ J, B j) = ∑ j ∈ range (d-1), B j :=
    sum_subset sub fun j hj' hn => by simp only [B,he j hj' hn,sub_self]
  have h₂ : (∑ j ∈ J, (G.skips univ j:ℝ)) = (G.wires univ:ℝ) - G.adjacent.wires univ :=
    (sum_subset sub (f := fun j => (G.skips univ j:ℝ)) (fun j hj' hn => by
      simp [skips, he j hj' hn])).trans (G.sum_skips (by omega) univ)
  have hsum := sum_le_sum (s := J) (fun j hj' =>
    G.price_joint_class hd p q interp ht hz l hmax j (sub hj'))
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    ← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,h₂] at hsum
  have hv := G.adjacent.price_volume p G.isLayered_adjacent univ
  rw [volume,Nat.cast_prod] at hv
  have ha := pay_largest hl (fun i => (G.adjacent.layer univ i:ℝ)) (fun _ => Nat.cast_nonneg _)
    (p.unit.pos _) hz hv
  rw [← Nat.cast_sum, G.adjacent.layers_sum] at ha
  have hw : (G.adjacent.inside univ:ℝ) ≤ G.adjacent.wires univ :=
    Nat.cast_le.mpr (Nat.le_add_left _ _)
  have ch : rankCharge d J.card z = J.card*(t^(d-2))⁻¹ := by
    rw [rankCharge,← inv_pow]
    simp only [t,inv_div]
  rw [G.transfer_split (by omega) univ,← h₁,ch]
  refine (mul_le_mul_of_nonneg_left ((p.unit.add _ _).trans
    (add_le_add le_rfl (value_sum_le p _ _))) (by positivity : 0 ≤ (d:ℝ)*z)).trans ?_
  dsimp only [B]
  linear_combination ha + hw + hsum +
    ((G.adjacent.layer univ l:ℝ) + ((G.wires univ:ℝ)-G.adjacent.wires univ))*hcost

end Net
end FourierEndpoint.WireNetwork
