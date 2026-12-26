import WireExpansion
import WireDAG

open Finset

namespace FourierEndpoint.WireNetwork

variable {K I O V : Type} {d : ℕ} [Field K] [DecidableEq K] [Fintype I] [Fintype O]
    [Fintype V]

namespace Side

theorem rank_generators (A : Side K I V) (M : Matrix O I K) (L : ℕ) (hL : 2 ≤ L)
    (hr : ∀ o, L ≤ nnz (M o)) (rows : ∀ o, ∃ v, M o = A.signal univ v) :
    M.rank ≤ (A.generators L).card := by
  let f : ↥(A.generators L) → I → K := fun u => A.signal univ u.val
  have sub : Submodule.span K (Set.range M.row) ≤ Submodule.span K (Set.range f) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨o,rfl⟩
    obtain ⟨v,hv⟩ := rows o
    have hh := hr o
    rw [hv] at hh
    obtain ⟨u,hu,c,hc⟩ := A.is_multiple L hL v hh
    change M o ∈ _
    rw [hv,hc]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨u,hu⟩,rfl⟩)
  rw [Matrix.rank_eq_finrank_span_row]
  exact (Submodule.finrank_mono sub).trans
    ((finrank_range_le_card (R:=K) f).trans (Fintype.card_coe _).le)

theorem degree_count (A : Side K I V) :
    ∑ v, A.degree univ v =
      (univ.filter fun v => 0 < A.degree univ v).card + ∑ v, A.excess v := by
  rw [card_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  unfold excess
  split <;> omega

theorem signal_pos (A : Side K I V) (v : V) (h : 0 < nnz (A.signal univ v)) :
    0 < A.degree univ v := by
  have he := A.nnz_step univ v
  unfold degree
  by_contra! le
  rw [card_eq_zero.mp (show (A.parents univ v).card = 0 by omega),sum_empty] at he
  omega

end Side

namespace Net

variable (C : Net K I O V d)

def allGates : Side K I (O ⊕ V) where
  level := Sum.elim (fun _ => d) C.forward.level
  pos := Sum.rec (fun _ => C.depth) C.forward.pos
  external := Sum.elim (fun o i => C.direct o i) (fun v i => C.forward.external v i)
  edge w := Sum.elim (fun _ => 0) (Sum.elim (fun o v => C.sink o v) (fun u v => C.forward.edge u v) w)
  earlier w u h := by
    rcases u with o|v
    · exact False.elim (h rfl)
    rcases w with o|w
    · exact C.below v
    · exact C.forward.earlier w v h

omit [DecidableEq K] [Fintype I] in
theorem allGates_signal :
    C.allGates.signal univ = Sum.elim (fun o i => C.transfer univ o i) (C.forward.signal univ) := by
  symm
  apply Side.signal_unique
  rintro (o|v) i
  · simp [allGates,Fintype.sum_sum_type,transfer]
  · simp only [Sum.elim_inr]
    rw [C.forward.signal_eq]
    simp [allGates,Fintype.sum_sum_type]

theorem degree_inside (v : V) :
    C.allGates.degree univ (.inr v) = C.forward.degree univ v := by
  apply congrArg (_ + ·)
  unfold Side.parents
  rw [card_filter,Fintype.sum_sum_type]
  change (∑ _ : O, (if (0:K) ≠ 0 then 1 else 0 : ℕ)) +
    (∑ u, if C.forward.edge v u ≠ 0 then 1 else 0) = _
  rw [show (∑ _ : O, (if (0:K) ≠ 0 then 1 else 0 : ℕ)) = 0 by simp,zero_add]
  rw [card_filter]

theorem degree_output (o : O) :
    C.allGates.degree univ (.inl o) = nnz (C.direct o) + nnz (C.sink o) := by
  apply congrArg (_ + ·)
  unfold Side.parents
  rw [card_filter,Fintype.sum_sum_type]
  change (∑ _ : O, (if (0:K) ≠ 0 then 1 else 0 : ℕ)) +
    (∑ u, if C.sink o u ≠ 0 then 1 else 0) = _
  rw [show (∑ _ : O, (if (0:K) ≠ 0 then 1 else 0 : ℕ)) = 0 by simp,zero_add]
  unfold nnz nz
  rw [card_filter]

theorem degree_sum :
    (∑ y, C.allGates.degree univ y) = C.wires univ := by
  rw [Fintype.sum_sum_type]
  simp only [C.degree_output,C.degree_inside,sum_add_distrib,wires,bypass,inside]
  have he : ∑ o, nnz (C.sink o) = ∑ v, nnz (C.backward.external v) := by
    simp only [nnz,nz,card_filter]
    rw [sum_comm]
    rfl
  rw [he]
  omega

def activeCount : ℕ :=
  (univ.filter fun v => 0 < C.forward.degree univ v).card

theorem support_rank [Nonempty O] [DecidableEq V] (L : ℕ) (hL : 2 ≤ L)
    (hr : ∀ o, L ≤ nnz (C.transfer univ o)) :
    Fintype.card O + C.activeCount + L + (C.transfer univ).rank ≤ C.wires univ + 2 := by
  classical
  have out (o : O) : L ≤ nnz (C.allGates.signal univ (.inl o)) := by
    rw [C.allGates_signal]
    exact hr o
  have rows (o : O) : ∃ v, C.transfer univ o = C.allGates.signal univ v := by
    exact ⟨.inl o,by rw [C.allGates_signal]; rfl⟩
  have rank := C.allGates.rank_generators _ L hL hr rows
  have ne : (C.allGates.generators L).Nonempty := by
    obtain ⟨o⟩ := ‹Nonempty O›
    obtain ⟨u,hu,_⟩ := C.allGates.is_multiple L hL (.inl o) (out o)
    exact ⟨u,hu⟩
  have deg := C.allGates.first_generator ne
  have pos (o : O) : 0 < C.allGates.degree univ (.inl o) :=
    C.allGates.signal_pos _ ((by omega : 0 < L).trans_le (out o))
  have eq : (univ.filter fun v => 0 < C.allGates.degree univ v).card =
      Fintype.card O + C.activeCount := by
    rw [card_filter,Fintype.sum_sum_type,activeCount,card_filter]
    simp only [pos,ite_true,sum_const,card_univ,smul_eq_mul,mul_one,C.degree_inside]
  rw [← C.degree_sum,C.allGates.degree_count,eq]
  omega

omit [Fintype O] in
theorem no_active (h : C.activeCount = 0) : C.transfer univ = C.direct := by
  have hs (v : V) (i : I) : C.forward.signal univ v i = 0 := by
    by_contra hn
    have hp := C.forward.signal_pos v (card_pos.mpr ⟨i,(mem_nz ..).mpr hn⟩)
    have hv : 0 < C.activeCount :=
      card_pos.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,hp⟩⟩
    omega
  ext o i
  simp [transfer,hs]

theorem support_lower [Nonempty O] [DecidableEq V] (L : ℕ) (hL : 1 ≤ L)
    (hr : ∀ o, L ≤ nnz (C.transfer univ o)) :
    min (L * Fintype.card O) (L + Fintype.card O + (C.transfer univ).rank - 1) ≤
      C.wires univ := by
  classical
  by_cases hz : C.activeCount = 0
  · apply (min_le_left _ _).trans
    rw [C.no_active hz] at hr
    have h := sum_le_sum (s:=univ) (fun o _ => hr o)
    rw [sum_const,card_univ,smul_eq_mul,mul_comm] at h
    exact h.trans (Nat.le_add_right _ _)
  by_cases h2 : 2 ≤ L
  · have he := C.support_rank L h2 hr
    omega
  · have hL' : L = 1 := by omega
    have lower (o : O) : 1 ≤ C.allGates.degree univ (.inl o) := by
      apply C.allGates.signal_pos
      rw [C.allGates_signal]
      exact hL.trans (hr o)
    apply (min_le_left _ _).trans
    rw [hL',one_mul,← C.degree_sum,Fintype.sum_sum_type]
    have h := sum_le_sum (s:=univ) (fun o _ => lower o)
    simp only [sum_const,card_univ,smul_eq_mul,mul_one] at h
    exact h.trans (Nat.le_add_right _ _)

end Net

theorem Unleveled.dense_lower [Nonempty O] (G : Unleveled K I O V)
    (h : G.DepthAtMost d) {M : Matrix O I K} (hm : G.Computes M)
    (hi : 0 < Fintype.card I) (hf : ∀ o i, M o i ≠ 0) :
    min (Fintype.card I * Fintype.card O)
      (Fintype.card I + Fintype.card O + M.rank - 1) ≤ G.wires := by
  classical
  have hn (o : O) : Fintype.card I ≤ nnz (M o) := by simp [nnz,nz,hf]
  rw [← G.normalize_transfer h hm] at hn ⊢
  exact ((G.normalize h).support_lower _ hi hn).trans (G.normalize_wires h)

end FourierEndpoint.WireNetwork
