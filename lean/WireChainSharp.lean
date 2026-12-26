import WireChainRank
import WireMatching

open Finset

namespace FourierEndpoint.WireNetwork

open Spectral

namespace Chains

variable {r d : ℕ} {I O : Type} [Fintype I] [Fintype O] (ρ : Fin (d-1) → ℕ)
    (a : Fin r ↪ O) (K : Type) [Field K] [DecidableEq K] (b : Fin r ↪ I)

theorem realizes (hd : 2 ≤ d) (hr : ∀ h, ρ h ≤ r) :
    let C := circuit ρ a K b (by omega : 0 < d)
    (C.transfer univ).rank = r ∧ Phi K d (C.transfer univ) = r ∧
    C.wires univ + ∑ h, ρ h = d*r ∧
    (∀ h, (C.skipMatrix univ h).rank = ρ h) ∧
    (∀ h, C.skipCost univ h = ρ h) ∧ (∀ j, C.adjusted univ j = r) := by
  have hd' : 0 < d := by omega
  let C := circuit ρ a K b hd'
  have ht : C.transfer univ = matchingMatrix K a b := by
    unfold C
    rw [transfer]
    ext
    simp [matchingMatrix]
  have hp : Phi K d (C.transfer univ) = r := by
    rw [ht,Net.Phi_matching hd,Fintype.card_fin]
  have hw := wire_count ρ a K b hd' hr
  have lower := C.rank_error_lower hd univ
  rw [hp,← Nat.cast_mul,← Nat.cast_sum,← Nat.cast_add,Nat.cast_le] at lower
  have hs : ∑ h, ρ h ≤ ∑ h, C.skipCost univ h := by
    rw [← hw] at lower
    exact Nat.le_of_add_le_add_left lower
  have le (h) : C.skipCost univ h ≤ ρ h :=
    le_trans (min_le_right _ _) (rank_le ρ a K b hd' h)
  have he (h) : C.skipCost univ h = ρ h := by
    refine (le h).antisymm (le_of_not_gt ?_)
    intro hi
    exact hs.not_gt (sum_lt_sum (fun j _ => le j) ⟨h,mem_univ _,hi⟩)
  refine ⟨?_,hp,hw,?_,he,?_⟩
  · rw [ht,matching_rank,Fintype.card_fin]
  · intro h
    exact (rank_le ρ a K b hd' h).antisymm ((he h).ge.trans (min_le_right _ _))
  · rintro (_|h)
    · exact source ρ a K b hd'
    · change C.outWires univ h + C.skipCost univ h = r
      rw [he,out,Nat.sub_add_cancel (hr h)]

end Chains

namespace Net

variable {d : ℕ}

theorem prescribed_ranks (K I O : Type) [Field K] [DecidableEq K] [Fintype I] [Fintype O]
    (hd : 2 ≤ d) (r : ℕ) (hr : r ≤ min (Fintype.card I) (Fintype.card O))
    (ρ : Fin (d-1) → ℕ) (hρ : ∀ h, ρ h ≤ r) :
    ∃ C : Net K I O (Chains.Vertex r ρ) d,
      (C.transfer univ).rank = r ∧ Phi K d (C.transfer univ) = r ∧
      C.wires univ + ∑ h, ρ h = d*r ∧
      (∀ h, (C.skipMatrix univ h).rank = ρ h) ∧
      (∀ h, C.skipCost univ h = ρ h) ∧ (∀ j, C.adjusted univ j = r) := by
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin r) ≤ Fintype.card O by simpa using (le_min_iff.mp hr).2)
  obtain ⟨b⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin r) ≤ Fintype.card I by simpa using (le_min_iff.mp hr).1)
  exact ⟨_, Chains.realizes ρ a K b hd hρ⟩

theorem profile_error_iff (K I O : Type) [Field K] [DecidableEq K] [Fintype I] [Fintype O]
    (hd : 2 ≤ d) (ρ : Fin (d-1) → ℕ)
    (hρ : ∀ h, ρ h ≤ min (Fintype.card I) (Fintype.card O)) (e : ℝ) :
    (∀ (V : Type) [Fintype V] [DecidableEq V] (C : Net K I O V d),
      (∀ h, C.skipCost univ h = ρ h) →
      (d:ℝ) * Phi K d (C.transfer univ) ≤ (C.wires univ : ℝ) + e) ↔
      (∑ h, (ρ h : ℝ)) ≤ e := by
  constructor
  · intro bound
    obtain ⟨C,_,hp,hw,_,hs,_⟩ := prescribed_ranks K I O hd _ le_rfl ρ hρ
    have h := bound _ C hs
    rw [hp,← Nat.cast_mul,← hw,Nat.cast_add,Nat.cast_sum] at h
    exact le_of_add_le_add_left h
  · intro he V _ _ C hs
    have h := C.rank_error_lower hd univ
    simp only [hs] at h
    exact h.trans (add_le_add le_rfl he)

end Net

end FourierEndpoint.WireNetwork
