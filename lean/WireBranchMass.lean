import WireTagSupport

open Finset

namespace FourierEndpoint.WireNetwork

namespace Marked

variable {K I O : Type} {d : ℕ} [Field K] [DecidableEq K] [Fintype O] [Fintype I]

theorem mass_sources (s : Tag d) (f : O → K) :
    ∑ o, tagMass (MonoidAlgebra.single s (f o)) ≤ (nnz f : ℝ) * reciprocal s := by
  rw [nnz,nz,card_filter,Nat.cast_sum,sum_mul]
  apply sum_le_sum
  intro o _
  by_cases h : f o = 0
  · simp [h,mass_zero]
  simpa [h] using mass_single s (f o)

theorem sum_mass_coeff (M : Matrix O I (MonoidAlgebra K (Tag d))) :
    (∑ t : ↥(tags M), (entries (coeff M t.val) : ℝ) / ∏ h, (t.val h : ℝ)) =
      ∑ o, ∑ i, tagMass (M o i) := by
  rw [univ_eq_attach, sum_attach (tags M)
    (fun t => (entries (coeff M t) : ℝ) / ∏ h, (t h : ℝ))]
  have counts (f : I → K) : (nnz f : ℝ) = ∑ i, if f i ≠ 0 then (1:ℝ) else 0 := by
    rw [sum_boole]; rfl
  simp only [div_eq_mul_inv,entries,Nat.cast_sum,counts,sum_mul,
    coeff_apply]
  rw [sum_comm]
  apply sum_congr rfl
  intro o _
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  have eq : (tags M).filter (fun t => (M o i).coeff t ≠ 0) = (M o i).coeff.support := by
    ext t
    exact ⟨fun h => Finsupp.mem_support_iff.mpr (mem_filter.mp h).2,
      fun h => mem_filter.mpr ⟨support_subset_tags M o i h,Finsupp.mem_support_iff.mp h⟩⟩
  rw [tagMass,← eq,sum_filter]
  refine sum_congr rfl fun t _ => ?_
  change (if (M o i).coeff t ≠ 0 then (1 : ℝ) else 0) * reciprocal t =
    if (M o i).coeff t ≠ 0 then reciprocal t else 0
  split <;> simp

end Marked

namespace Net

open Marked

variable {K I O V : Type} {d : ℕ} [Field K] [DecidableEq K] [Fintype O]
    (G : Net K I O V d)

theorem backward_mass (U : Finset V) (v : V) :
    ∑ o, tagMass ((G.withTags U).backward.signal U v o) ≤ 1 := by
  induction hn : G.backward.level v using Nat.strong_induction_on generalizing v with
  | h n ih =>
    let s := G.outTag U v
    let A := (G.withTags U).backward
    have bound (w : V) (hw : w ∈ U) :
        ∑ o, tagMass (A.edge v w * A.signal U w o) ≤
          (if G.backward.edge v w ≠ 0 then (1:ℝ) else 0) * reciprocal s := by
      change ∑ o, tagMass (MonoidAlgebra.single s (G.backward.edge v w) * A.signal U w o) ≤ _
      by_cases e : G.backward.edge v w = 0
      · simp [e,mass_zero]
      rw [ite_eq_left e,one_mul]
      have prev := ih (G.backward.level w) (by rw [← hn]; exact G.backward.earlier v w e) w rfl
      calc
        _ ≤ ∑ o, reciprocal s * tagMass (A.signal U w o) := by
          exact sum_le_sum fun o _ => mass_shift (G.outTag_pos (G.edge_degree_pos hw e)) _ _
        _ ≤ reciprocal s := by
          rw [← mul_sum]
          exact mul_le_of_le_one_right (reciprocal_nonneg _) prev
    have le : ∑ o, tagMass (A.signal U v o) ≤
        ∑ o, (tagMass (A.external v o) + ∑ w ∈ U, tagMass (A.edge v w * A.signal U w o)) := by
      refine sum_le_sum fun o _ => ?_
      rw [Side.signal_eq]
      exact (mass_add _ _).trans (add_le_add le_rfl (mass_sum _ _))
    rw [sum_add_distrib, sum_comm (s:=univ) (t:=U)] at le
    refine le.trans ((add_le_add (mass_sources s (G.backward.external v))
      (sum_le_sum bound)).trans ?_)
    rw [← sum_mul,← add_mul]
    have eq : (∑ w ∈ U, if G.backward.edge v w ≠ 0 then (1:ℝ) else 0) =
        ((G.backward.parents U v).card : ℝ) := by rw [sum_boole]; rfl
    rw [eq,← Nat.cast_add]
    change (G.backward.degree U v : ℝ) * reciprocal (G.outTag U v) ≤ 1
    rw [reciprocal_outTag]
    by_cases h : (G.backward.degree U v : ℝ) = 0
    · simp [h]
    exact le_of_eq (mul_inv_cancel₀ h)

variable [Fintype I]

def sourceWires (U : Finset V) : ℕ :=
  G.bypass + ∑ v ∈ U, nnz (G.forward.external v)

def outWires (U : Finset V) (h : Fin (d-1)) : ℕ :=
  ∑ v ∈ U with G.tagIndex v = h, G.backward.degree U v

theorem wire_budget (U : Finset V) :
    G.sourceWires U + ∑ h, G.outWires U h = G.wires U := by
  have total : (∑ h, G.outWires U h) = ∑ v ∈ U, G.backward.degree U v := by
    unfold outWires
    simp_rw [sum_filter]
    rw [sum_comm]
    simp
  have edges : ∑ v ∈ U, (G.backward.parents U v).card =
      ∑ v ∈ U, (G.forward.parents U v).card := by
    unfold Side.parents
    simp_rw [card_filter]
    rw [sum_comm]
    rfl
  rw [total,sourceWires,wires,inside]
  simp only [Side.degree,sum_add_distrib,edges]
  ac_rfl

theorem transfer_mass (U : Finset V) :
    ∑ t : ↥(tags ((G.withTags U).transfer U)),
      (entries (coeff ((G.withTags U).transfer U) t.val) : ℝ) /
        (∏ h, (t.val h : ℝ)) ≤ G.sourceWires U := by
  let C := G.withTags U
  rw [sum_mass_coeff,sourceWires,Nat.cast_add]
  have direct : ∑ o, ∑ i, tagMass (C.direct o i) ≤ (G.bypass : ℝ) := by
    rw [bypass,Nat.cast_sum]
    refine sum_le_sum fun o _ => ?_
    have h := mass_sources (1:Tag d) (G.direct o)
    rw [show reciprocal (1:Tag d) = 1 by simp [reciprocal],mul_one] at h
    exact h
  let f (o : O) (i : I) (v : V) := tagMass (C.backward.signal U v o * C.forward.external v i)
  have step (o : O) (i : I) :
      tagMass (C.transfer U o i) ≤ tagMass (C.direct o i) + ∑ v ∈ U, f o i v := by
    rw [transfer_eq_backward]
    exact (mass_add _ _).trans (add_le_add le_rfl (mass_sum _ _))
  have bound (v : V) (i : I) : ∑ o, f o i v ≤
      if G.forward.external v i ≠ 0 then (1:ℝ) else 0 := by
    by_cases e : G.forward.external v i = 0
    · have z : C.forward.external v i = 0 := by simp [C,withTags,e]
      simp [f,z,mass_zero,e]
    rw [ite_eq_left e]
    refine le_trans ?_ (G.backward_mass U v)
    apply sum_le_sum
    intro o _
    rw [show f o i v = tagMass (MonoidAlgebra.single 1 (G.forward.external v i) *
      C.backward.signal U v o) by unfold f; rw [mul_comm]; rfl]
    have h := mass_shift (s:=(1:Tag d)) (fun _ => Nat.one_pos)
      (G.forward.external v i) (C.backward.signal U v o)
    rw [show reciprocal (1:Tag d) = 1 by simp [reciprocal],one_mul] at h
    exact h
  have le := sum_le_sum (s:=univ) fun o _ => sum_le_sum (s:=univ) fun i _ => step o i
  simp only [sum_add_distrib] at le
  refine le.trans (add_le_add direct ?_)
  simp_rw [sum_comm (s:=univ) (t:=U)]
  rw [Nat.cast_sum]
  refine sum_le_sum fun v _ => ?_
  rw [sum_comm]
  refine (sum_le_sum fun i _ => bound v i).trans ?_
  rw [sum_boole]
  exact le_rfl

end Net

end FourierEndpoint.WireNetwork
