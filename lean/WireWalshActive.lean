import WireWalshFour
import WireDense
import WirePaths

open Finset

namespace FourierEndpoint.WireNetwork.RankOne

variable {I O V K : Type} [Field K] [DecidableEq K] [Fintype I] [Fintype V] {k d : ℕ}

def active (G : Net K I O V d) : Finset V :=
  univ.filter fun v => 0 < G.forward.degree univ v

theorem active_transfer (G : Net K I O V d) :
    G.transfer (active G) = G.transfer univ := by
  have hmul (v : V) (i : I) (a : K) (h : a * G.forward.signal univ v i ≠ 0) :
      0 < G.forward.degree univ v :=
    G.forward.signal_pos _ (card_pos.mpr ⟨i,(mem_nz ..).mpr (ne_zero_and_ne_zero_of_mul h).2⟩)
  have he : G.forward.signal univ = G.forward.signal (active G) := by
    apply Side.signal_unique
    intro v i
    rw [Side.signal_eq]
    exact congrArg (_ + ·) (sum_filter_of_ne fun u _ => hmul u i _).symm
  ext o i
  rw [Net.transfer,Net.transfer,Matrix.of_apply,Matrix.of_apply,← he]
  exact congrArg (_ + ·) (sum_filter_of_ne fun v _ => hmul v i _)

theorem active_wires [Fintype O] (G : Net K I O V d) :
    G.wires (active G) ≤ G.wires univ := by
  simp only [Net.wires,Net.inside]
  apply Nat.add_le_add_left
  refine (sum_le_sum (g := fun v => G.forward.degree univ v + nnz (G.backward.external v))
    fun v _ => Nat.add_le_add_right (G.forward.degree_mono (subset_univ _) v) _).trans ?_
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _

theorem active_lower (h2 : (2:K) ≠ 0) (hk : 1 ≤ k)
    (G : Net K (Cube (k+k)) (Cube (k+k)) V d)
    (hs : G.activeCount ≤ 1) (hM : G.transfer univ = had (k+k) K) :
    target k ≤ G.wires univ :=
  (single_lower h2 hk G (active G) hs ((active_transfer G).trans hM)).trans (active_wires G)

def limitedCosts {T : Type} [Fintype T] (M : Matrix T T K) (d : ℕ) : Set ℕ :=
  {s | ∃ (V : Type) (_ : Fintype V) (G : Unleveled K T T V),
    Fintype.card V ≤ 1 ∧ G.DepthAtMost d ∧ G.Computes M ∧ G.wires = s}

omit [DecidableEq K] in
theorem bentGate_depth (hd : 2 ≤ d) :
    (bentGate k K).forgetLevels.DepthAtMost d := by
  have h := (bentGate k K).forgetLevels_depth
  exact ⟨by omega, fun v i hi => (h.inner v i hi).trans hd,
    fun o v i hv hi => (h.last o v i hv hi).trans_le hd⟩

theorem minimum_limited (h2 : (2:K) ≠ 0) (hk : 1 ≤ k) (hd : 2 ≤ d) :
    IsLeast (limitedCosts (had (k+k) K) d) (target k) := by
  constructor
  · have h := (bentGate k K).forgetLevels_computes
    rw [bentGate_transfer] at h
    exact ⟨Unit,inferInstance,(bentGate k K).forgetLevels,
      by simp,bentGate_depth hd,h,(bentGate_wires h2 k)⟩
  rintro _ ⟨X,_,G,hX,h,hm,rfl⟩
  classical
  have hi : (univ : Finset (G.Interior d)).card ≤ 1 :=
    card_univ.trans_le ((Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans hX)
  exact (single_lower h2 hk (G.normalize h) _ hi
    (G.normalize_transfer h hm)).trans (G.normalize_wires h)

end FourierEndpoint.WireNetwork.RankOne
