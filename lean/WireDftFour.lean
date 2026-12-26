import WireFourCost
import WireFourierDistance
import WireWalshGate
import OAI.LinearAlgebra.FiniteFourier.Cyclic

open Finset

namespace FourierEndpoint.WireNetwork

open OAI.LinearAlgebra.FiniteFourier

variable {K : Type} [Field K] {z : K} {d : ℕ}

theorem root_eq_residue {n : ℕ} (hn : 0 < n) (h : IsPrimitiveRoot z n) (a b : ℕ) :
    z ^ a = z ^ b ↔ a % n = b % n := by
  have modpow (x : ℕ) : z^(x % n) = z^x := by
    simpa only [← h.eq_orderOf] using pow_mod_orderOf z x
  rw [← modpow a,← modpow b]
  exact ⟨h.pow_inj (Nat.mod_lt _ hn) (Nat.mod_lt _ hn),congrArg (z ^ ·)⟩

private theorem opposite :
    ∀ i j a b : Fin 4, i ≠ j → a ≠ b →
      (i.val * a.val + j.val * b.val) % 4 = (j.val * a.val + i.val * b.val) % 4 →
      j = i + 2 ∧ b = a + 2 := by decide

variable [DecidableEq K]

theorem four_pair (h : IsPrimitiveRoot z 4) {i j : Fin 4} (ne : i ≠ j) (c : K) :
    let r := nnz (fun a => dftMatrix 4 z i a - c * dftMatrix 4 z j a)
    2 ≤ r ∧ (r ≤ 2 → j = i + 2) := by
  let A := univ.filter fun a => dftMatrix 4 z i a = c * dftMatrix 4 z j a
  have pair {a b : Fin 4} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) :
      j = i + 2 ∧ b = a + 2 := by
    apply opposite i j a b ne hab
    rw [← root_eq_residue (by decide) h, pow_add,pow_add]
    change dftMatrix 4 z i a * dftMatrix 4 z j b =
      dftMatrix 4 z j a * dftMatrix 4 z i b
    rw [(mem_filter.mp ha).2,(mem_filter.mp hb).2]
    ring
  have le : A.card ≤ 2 := by
    by_cases ha : A.Nonempty
    · obtain ⟨a,ha⟩ := ha
      have sub : A ⊆ {a,a+2} := by
        intro b hb
        rw [mem_insert,mem_singleton]
        exact or_iff_not_imp_left.mpr fun hne => (pair ha hb (Ne.symm hne)).2
      exact (card_le_card sub).trans (card_le_two)
    simp [not_nonempty_iff_eq_empty.mp ha]
  have eq : A.card + nnz (fun a => dftMatrix 4 z i a - c * dftMatrix 4 z j a) = 4 := by
    simp only [A,nnz,nz,ne_eq,sub_eq_zero,card_filter_add_card_filter_not,card_univ,
      Fintype.card_fin]
  dsimp only
  refine ⟨by omega,fun hl => ?_⟩
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (show 1 < A.card by omega)
  exact (pair ha hb hab).1

theorem four_partner (h : IsPrimitiveRoot z 4) : UniquePartner (dftMatrix 4 z) := by
  refine ⟨fun _ _ ne c => (four_pair h ne c).1,?_⟩
  rintro i j k ⟨hne,c,hc⟩ ⟨hne',e,he⟩
  exact ((four_pair h hne c).2 hc).trans ((four_pair h hne' e).2 he).symm


def fourthPhase (i : Fin 4) : ℕ := if i = 0 then 3 else 1

private theorem phase_agreements :
    (∑ i : Fin 4, (univ.filter fun j : Fin 4 =>
      (i.val * j.val) % 4 = (fourthPhase i + fourthPhase j) % 4).card) = 10 := by decide

theorem dft_four_cost (h : IsPrimitiveRoot z 4) :
    (RankOne.gate (dftMatrix 4 z) (fun i => z ^ fourthPhase i)
      (fun j => z ^ fourthPhase j)).wires univ = 14 := by
  let u (i : Fin 4) := z ^ fourthPhase i
  have hu : nnz u = 4 := by simp [nnz,nz,u,pow_ne_zero _ (h.ne_zero (by decide))]
  have agree : RankOne.agreement (dftMatrix 4 z) u u = 10 := by
    simp only [RankOne.agreement,u,dftMatrix,Matrix.of_apply,←pow_add,
      root_eq_residue (by decide) h]
    exact phase_agreements
  have le := RankOne.corrections_count (dftMatrix 4 z) u u
  rw [agree,Fintype.card_fin] at le
  change (RankOne.gate (dftMatrix 4 z) u u).wires univ = 14
  rw [Net.wires,RankOne.gate_inside,hu]
  change (∑ i, nnz ((dftMatrix 4 z - Matrix.vecMulVec u u) i)) + _ = 14
  omega

omit [DecidableEq K] in
theorem Unleveled.DepthAtMost.mono {I O V : Type} {C : Unleveled K I O V} {e : ℕ}
    (h : C.DepthAtMost e) (he : e ≤ d) : C.DepthAtMost d :=
  ⟨h.pos.trans_le he, fun v i hi => (h.inner v i hi).trans he,
    fun o v i hv hi => (h.last o v i hv hi).trans_le he⟩

theorem dft_four_exact (h : IsPrimitiveRoot z 4) (hd : 2 ≤ d) :
    IsLeast (wireCosts (dftMatrix 4 z) d) 14 := by
  constructor
  · let u (i : Fin 4) := z ^ fourthPhase i
    let C := RankOne.gate (dftMatrix 4 z) u u
    refine ⟨Unit,inferInstance,C.forgetLevels,C.forgetLevels_depth.mono hd,?_,
      C.wires_eq_forgetLevels.symm.trans (dft_four_cost h)⟩
    have hm := C.forgetLevels_computes
    rwa [show C.transfer univ = dftMatrix 4 z from RankOne.gate_transfer ..] at hm
  rintro _ ⟨V,_,C,hC,hm,rfl⟩
  have hr : (dftMatrix 4 z).rank = 4 := by
    rw [← reindex_fourierMatrix_zmod h,Matrix.rank_reindex,character_rank (admissible_zmod h),
      ZMod.card]
  have ht : (dftMatrix 4 z).transpose = dftMatrix 4 z := by
    ext i j
    simp [dftMatrix,Nat.mul_comm]
  refine le_trans ((C.normalize hC).small_cost (by simp) (by simp) ?_ ?_ ?_ ?_)
    (C.normalize_wires hC)
  · rw [C.normalize_transfer hC hm]
    exact fun _ _ => pow_ne_zero _ (h.ne_zero (by decide))
  · rw [C.normalize_transfer hC hm]
    exact four_partner h
  · rw [C.normalize_transfer hC hm,ht]
    exact four_partner h
  rw [C.normalize_transfer hC hm,hr]

end FourierEndpoint.WireNetwork
