import WireLayers
import Mathlib.Algebra.Order.Field.Basic

/-! Support growth with a different branching bound at every layer. -/
namespace FourierEndpoint.WireNetwork
open Finset

variable {K I O V R : Type*} {d : ℕ} [CommRing K] [DecidableEq K]
  [Fintype I] [Field R] [LinearOrder R] [IsStrictOrderedRing R]

theorem Side.nnz_growth (A : Side K I V) (H : A.Steps)
    {U W : Finset V} (sub : W ⊆ U) (rate : ℕ → R) (pos : ∀ i, 0 ≤ rate i)
    (high : ∀ v ∈ U, (A.degree U v : R) ≤ rate (A.level v - 1)) {v : V} (hv : v ∈ U) :
    (nnz (A.signal W v) : R) ≤ ∏ i ∈ range (A.level v), rate i := by
  induction hvn : A.level v using Nat.strong_induction_on generalizing v with
  | h n ih =>
    have nh : 0 < n := hvn ▸ A.pos v
    let P := ∏ i ∈ range (n-1), rate i
    have np : 0 ≤ P := prod_nonneg fun i _ => pos i
    have port : (A.degree W v : R) ≤ rate (n-1) := by
      rw [← hvn]
      exact (Nat.cast_le.mpr (A.degree_mono sub v)).trans (high v hv)
    have sources : (nnz (A.external v) : R) ≤ nnz (A.external v) * P := by
      by_cases yes : nnz (A.external v) = 0
      · simp [yes]
      obtain ⟨i,hi⟩ := card_pos.mp (Nat.pos_of_ne_zero yes)
      have one := H.source v i ((mem_nz ..).mp hi)
      have en : n = 1 := hvn.symm.trans one
      simp [P,en]
    have inner : ∑ u ∈ A.parents W v, (nnz (A.signal W u) : R) ≤
        ((A.parents W v).card : R) * P := by
      have point : ∀ u ∈ A.parents W v, (nnz (A.signal W u) : R) ≤ P := by
        intro u hu
        obtain ⟨inW,edge⟩ := mem_filter.mp hu
        have eq := H.step v u edge
        exact ih (n-1) (by omega) (sub inW) (by omega)
      simpa only [sum_const,nsmul_eq_mul] using sum_le_sum point
    refine (Nat.cast_le.mpr (A.nnz_step W v)).trans ?_
    rw [Nat.cast_add,Nat.cast_sum]
    calc
      _ ≤ (A.degree W v : R) * P := by
        rw [degree,Nat.cast_add,add_mul]
        exact add_le_add sources inner
      _ ≤ rate (n-1) * P := mul_le_mul_of_nonneg_right port np
      _ = _ := by
        rw [mul_comm]
        exact (prod_range_succ rate (n-1)).symm.trans (by rw [Nat.sub_add_cancel nh])

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem join_ranges (f : ℕ → R) (h d : ℕ) (hd : h ≤ d) :
    (∏ i ∈ range (d-h), f (d-1-i)) * (∏ i ∈ range h, f i) = ∏ i ∈ range d, f i := by
  have suffix : ∏ i ∈ range (d-h), f (d-1-i) = ∏ i ∈ range (d-h), f (h+i) := by
    rw [← prod_range_reflect (fun i => f (h+i)) (d-h)]
    apply prod_congr rfl
    intro i hi
    have := mem_range.mp hi
    congr 1
    omega
  rw [suffix,mul_comm,← prod_range_add,Nat.add_sub_of_le hd]

namespace Net

variable [Fintype O] [DecidableEq V] (G : Net K I O V d)

theorem weighted_area (H : G.Layered) {U : Finset V} {p : V} (hp : p ∈ U)
    (rate : ℕ → R) (pos : ∀ i, 0 ≤ rate i)
    (front : ∀ v ∈ U, (G.forward.degree U v : R) ≤ rate (G.forward.level v - 1))
    (back : ∀ v ∈ U, (G.backward.degree U v : R) ≤ rate (G.forward.level v)) :
    (nnz (G.backward.signal U p) : R) * nnz (G.forward.signal (U.erase p) p) ≤
      ∏ i ∈ range d, rate i := by
  let flip := fun i => rate (d-1-i)
  have rev : ∀ v ∈ U, (G.backward.degree U v : R) ≤ flip (G.backward.level v - 1) := by
    intro v hv
    have := G.below v
    change _ ≤ rate (d-1-(d-G.forward.level v-1))
    rw [show d-1-(d-G.forward.level v-1) = G.forward.level v by omega]
    exact back v hv
  have left := G.backward.nnz_growth H.last (Subset.refl U) flip (fun _ => pos _) rev hp
  have right := G.forward.nnz_growth H.first (erase_subset p U) rate pos front hp
  exact (mul_le_mul left right (Nat.cast_nonneg _)
    (prod_nonneg fun _ _ => pos _)).trans_eq (join_ranges rate _ d (G.below p).le)

end Net
end FourierEndpoint.WireNetwork
