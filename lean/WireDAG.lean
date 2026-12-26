import WireSupport

open Finset

namespace FourierEndpoint.WireNetwork

structure Unleveled (K I O V : Type*) where
  external : Matrix V I K
  edge : Matrix V V K
  sink : Matrix O V K
  direct : Matrix O I K

namespace Unleveled

variable {K I O V : Type*} {d : ℕ} [CommRing K] (G : Unleveled K I O V)

inductive Walk : V → ℕ → Prop
  | start (v : V) : Walk v 0
  | input (v : V) (i : I) : G.external v i ≠ 0 → Walk v 1
  | step {u v : V} {k : ℕ} : Walk u k → G.edge v u ≠ 0 → Walk v (k+1)

structure DepthAtMost (d : ℕ) : Prop where
  pos : 0 < d
  inner : ∀ v k, G.Walk v k → k ≤ d
  last : ∀ o v k, G.sink o v ≠ 0 → G.Walk v k → k < d

noncomputable section
open scoped Classical

private def lengths (d : ℕ) (v : V) := (range (d+1)).filter (G.Walk v)

private theorem lengths_nonempty (d : ℕ) (v : V) : (G.lengths d v).Nonempty :=
  ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),.start _⟩⟩

def height (d : ℕ) (v : V) := (G.lengths d v).max' (G.lengths_nonempty d v)

theorem walk_height (d : ℕ) (v : V) : G.Walk v (G.height d v) :=
  (mem_filter.mp (max'_mem _ (G.lengths_nonempty d v))).2

theorem le_height (h : G.DepthAtMost d) {v : V} {k : ℕ} (w : G.Walk v k) :
    k ≤ G.height d v :=
  le_max' _ _ (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (h.inner v k w)),w⟩)

theorem height_step (h : G.DepthAtMost d) {v u : V} (e : G.edge v u ≠ 0) :
    G.height d u < G.height d v :=
  G.le_height h (.step (G.walk_height d u) e)

abbrev Interior (d : ℕ) := {v : V // 0 < G.height d v ∧ G.height d v < d}

def normalize (h : G.DepthAtMost d) : Net K I O (G.Interior d) d where
  depth := h.pos
  forward := {
    level v := G.height d v.val
    pos v := v.property.1
    external v := G.external v.val
    edge v u := G.edge v.val u.val
    earlier _ _ := G.height_step h
  }
  below v := v.property.2
  sink o v := G.sink o v.val
  direct := G.direct

variable [Fintype V]

def Computes (M : Matrix O I K) : Prop :=
  ∃ f : V → I → K,
    (∀ v i, f v i = G.external v i + ∑ u, G.edge v u * f u i) ∧
    (∀ o i, M o i = G.direct o i + ∑ v, G.sink o v * f v i)

private theorem zero_height (h : G.DepthAtMost d) {f : V → I → K}
    (hf : ∀ v i, f v i = G.external v i + ∑ u, G.edge v u * f u i)
    {v : V} (hz : G.height d v = 0) (i : I) : f v i = 0 := by
  have he : G.external v i = 0 := by
    by_contra ne
    have := G.le_height h (.input v i ne)
    omega
  have ew (u : V) : G.edge v u = 0 := by
    by_contra ne
    have := G.height_step h ne
    omega
  simp only [hf v i,he,ew,zero_mul,sum_const_zero,add_zero]

private theorem sum_interior (d : ℕ) (g : V → K)
    (hg : ∀ v, g v ≠ 0 → 0 < G.height d v ∧ G.height d v < d) :
    (∑ v : G.Interior d, g v.val) = ∑ v, g v := by
  let p (v : V) := 0 < G.height d v ∧ G.height d v < d
  exact (sum_subtype (p:=p) (univ.filter p) (fun _ => by simp) g).symm.trans
    (sum_filter_of_ne fun v _ => hg v)

theorem normalize_transfer (h : G.DepthAtMost d) {M : Matrix O I K} (hm : G.Computes M) :
    (G.normalize h).transfer univ = M := by
  obtain ⟨f,hf,ho⟩ := hm
  have hs : (fun v : G.Interior d => f v.val) = (G.normalize h).forward.signal univ := by
    apply Side.signal_unique
    intro v i
    rw [hf]
    apply congrArg (_ + ·)
    symm
    apply G.sum_interior d (fun u => G.edge v.val u * f u i)
    intro u he
    constructor
    · by_contra! hz
      exact he (by rw [G.zero_height h hf (Nat.eq_zero_of_le_zero hz),mul_zero])
    · have ne : G.edge v.val u ≠ 0 := fun e => he (by rw [e,zero_mul])
      exact (G.height_step h ne).trans v.property.2
  ext o i
  rw [Net.transfer, Matrix.of_apply,← hs,ho]
  apply congrArg (_ + ·)
  apply G.sum_interior d (fun v => G.sink o v * f v i)
  intro v he
  constructor
  · by_contra! hz
    exact he (by rw [G.zero_height h hf (Nat.eq_zero_of_le_zero hz),mul_zero])
  · have ne : G.sink o v ≠ 0 := fun e => he (by rw [e,zero_mul])
    exact h.last o v _ ne (G.walk_height d v)

variable [Fintype I] [Fintype O] [DecidableEq K]

def wires : ℕ :=
  (∑ o, nnz (G.direct o)) +
    ∑ v, (nnz (G.external v) + nnz (G.edge v) + nnz (fun o => G.sink o v))

theorem normalize_wires (h : G.DepthAtMost d) :
    (G.normalize h).wires univ ≤ G.wires := by
  classical
  unfold Net.wires wires
  apply Nat.add_le_add_left
  unfold Net.inside
  apply sum_le_sum_of_injOn (fun v : G.Interior d => v.val) (Subtype.val_injective.injOn)
    (subset_univ _) _ (fun _ _ _ => Nat.zero_le _)
  intro v _
  apply Nat.add_le_add_right
  apply Nat.add_le_add_left
  unfold Side.parents nnz nz
  apply card_le_card_of_injOn (fun u : G.Interior d => u.val) _ Subtype.val_injective.injOn
  exact fun u hu => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hu).2⟩

end
end Unleveled
end FourierEndpoint.WireNetwork
