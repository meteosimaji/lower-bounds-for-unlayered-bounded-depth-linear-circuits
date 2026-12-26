import WireSharpMain

namespace FourierEndpoint.WireNetwork
noncomputable section

open OAI.LinearAlgebra.FiniteFourier OAI.LinearAlgebra.SpectralBooks
open OAI.LinearAlgebra.SpectralBooks.SiteTensor

variable {K O I R : Type} [Field K] [Fintype O] [Fintype I] [Fintype R] {d : ℕ}

namespace Spectral

private theorem restrict_coordinates {X Y : Raw.{0} (Fin 4) K}
    (e : ∀ j, X.Leg j → Y.Leg j)
    (he : ∀ x, X.coeff x = Y.coeff (fun j => e j (x j))) : X.Restricts Y := by
  classical
  refine ⟨fun j b a => if a = e j b then 1 else 0, fun x => ?_⟩
  rw [he x]
  simp [Fintype.prod_boole, ← funext_iff, mul_ite]

private def phaseMap {F : Fin 4 → Sort*} (a : F 0) (b : F 1) (c : F 2) (e : F 3) : ∀ i, F i :=
  Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases e (fun i => i.elim0))))

theorem price_submatrix_le {S T : Type} [Fintype S] [Fintype T]
    (P : SpectralPlacementPrices K Plane) (hP : FourierPlaneLaws P) {w : ℝ} (hw : 0 < w)
    (M : Matrix O I K) (a : S ↪ O) (b : T ↪ I) :
    price P w (M.submatrix a b) ≤ price P w M := by
  obtain ⟨χ, hχ⟩ := exists_point P hP hw
  rw [← hχ, ← hχ]
  have hr : (phaseRaw (M.submatrix a b)).Restricts (phaseRaw M) := by
    apply restrict_coordinates (phaseMap (F := fun i => phaseLeg S T i → phaseLeg O I i) a b a b)
    intro z
    have he (u v : S) (p q : T) :
        phaseEntry (M.submatrix a b) u p v q = phaseEntry M (a u) (b p) (a v) (b q) := by
      unfold phaseEntry
      split_ifs with h h' h''
      · rfl
      · exact False.elim (h' ⟨congrArg a h.1, congrArg b h.2⟩)
      · exact False.elim (h ⟨a.injective h''.1, b.injective h''.2⟩)
      · rfl
    exact he (z 2) (z 0) (z 3) (z 1)
  exact NNReal.coe_le_coe.mpr (χ.2.2.2.2.2 _ _ (ofRaw_le_iff.mpr hr))

theorem Phi_submatrix_le {S T : Type} [Fintype S] [Fintype T]
    (hd : 2 ≤ d) (M : Matrix O I K) (a : S ↪ O) (b : T ↪ I) :
    Phi K d (M.submatrix a b) ≤ Phi K d M := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  exact price_submatrix_le _ (canonicalPlane_laws K) (by linarith) M a b

end Spectral

open Spectral

section Construction

open scoped Classical

def matchingMatrix (K : Type) [Field K] (a : R ↪ O) (b : R ↪ I) : Matrix O I K :=
  Matrix.of fun o i => if ∃ r, a r = o ∧ b r = i then 1 else 0

omit [Fintype O] [Fintype I] in
theorem matching_submatrix [DecidableEq R] (a : R ↪ O) (b : R ↪ I) :
    (matchingMatrix K a b).submatrix a b = 1 := by
  ext r s
  simp [matchingMatrix, Matrix.one_apply, a.injective.eq_iff, b.injective.eq_iff]

omit [Fintype O] in
theorem matching_rank (a : R ↪ O) (b : R ↪ I) :
    (matchingMatrix K a b).rank = Fintype.card R := by
  refine le_antisymm ?_ ?_
  · let L : Matrix O R K := Matrix.of fun o r => if a r = o then 1 else 0
    let H : Matrix R I K := Matrix.of fun r i => if b r = i then 1 else 0
    have h : matchingMatrix K a b = L * H := by
      ext o i
      by_cases ho : ∃ r, a r = o
      · obtain ⟨r, rfl⟩ := ho
        rw [Matrix.mul_apply, Finset.sum_eq_single r]
        · simp [matchingMatrix, L, H]
        · intro s _ hs
          simp [L, hs]
        · simp
      · simp only [not_exists] at ho
        simp [matchingMatrix, L, Matrix.mul_apply, ho]
    rw [h]
    exact (Matrix.rank_mul_le_left L H).trans L.rank_le_card_width
  · have h := (matchingMatrix K a b).rank_submatrix_le a b
    rwa [matching_submatrix, Matrix.rank_one] at h

end Construction

namespace Net

def directMatching (K : Type) [Field K] (hd : 0 < d) (a : R ↪ O) (b : R ↪ I) :
    Net K I O Empty d where
  depth := hd
  forward := ⟨fun v => v.elim, fun v => v.elim, fun v => v.elim, fun v => v.elim, fun v => v.elim⟩
  below v := v.elim
  sink := 0
  direct := matchingMatrix K a b

omit [Fintype O] [Fintype I] in
theorem directMatching_transfer (hd : 0 < d) (a : R ↪ O) (b : R ↪ I) :
    (directMatching K hd a b).transfer ∅ = matchingMatrix K a b :=
  transfer_empty _

variable [DecidableEq K]

theorem directMatching_wires (hd : 0 < d) (a : R ↪ O) (b : R ↪ I) :
    (directMatching K hd a b).wires ∅ = Fintype.card R := by
  classical
  have h : ∑ _r : R, 1 = ∑ o, nnz (matchingMatrix K a b o) := by
    apply Fintype.sum_of_injective a a.injective
    · intro o ho
      have hz : nz (matchingMatrix K a b o) = ∅ := by
        ext i
        simp only [mem_nz, matchingMatrix, Matrix.of_apply, Finset.notMem_empty, iff_false, not_not]
        exact ite_eq_right fun ⟨r, hr, _⟩ => ho ⟨r, hr⟩
      rw [nnz, hz, Finset.card_empty]
    · intro r
      have hz : nz (matchingMatrix K a b (a r)) = {b r} := by
        ext i
        simp [mem_nz, matchingMatrix, a.injective.eq_iff, eq_comm]
      rw [nnz, hz, Finset.card_singleton]
  simpa [wires, inside, bypass, directMatching] using h.symm

omit [DecidableEq K] in
theorem Phi_matching (hd : 2 ≤ d) (a : R ↪ O) (b : R ↪ I) :
    Phi K d (matchingMatrix K a b) = Fintype.card R := by
  classical
  refine le_antisymm ?_ ?_
  · have h := (directMatching K (d := d) (by omega) a b).price_le ∅
      ((tensorPrice (canonicalPlane K) (canonicalPlane_laws K) d hd).unit.priced (by omega))
    rwa [directMatching_transfer, directMatching_wires] at h
  · have h := Phi_submatrix_le hd (matchingMatrix K a b) a b
    rwa [matching_submatrix, Phi_identity d hd] at h

theorem matching_sharp (K I O : Type) [Field K] [DecidableEq K] [Fintype I] [Fintype O]
    (hd : 2 ≤ d) (r : ℕ) (hr : r ≤ min (Fintype.card I) (Fintype.card O)) :
    ∃ C : Net K I O Empty d, (C.transfer ∅).rank = r ∧ C.wires ∅ = r ∧
      Phi K d (C.transfer ∅) = r := by
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin r) ≤ Fintype.card O by simpa using (le_min_iff.mp hr).2)
  obtain ⟨b⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin r) ≤ Fintype.card I by simpa using (le_min_iff.mp hr).1)
  refine ⟨directMatching K (d := d) (by omega) a b, ?_⟩
  simp only [directMatching_transfer, directMatching_wires, matching_rank, Phi_matching hd,
    Fintype.card_fin, and_self]

theorem rectangular_sharp (K I O : Type) [Field K] [DecidableEq K] [Fintype I] [Fintype O]
    (hd : 2 ≤ d) :
    ∃ C : Net K I O Empty d,
      (C.transfer ∅).rank = min (Fintype.card I) (Fintype.card O) ∧
      C.wires ∅ = min (Fintype.card I) (Fintype.card O) ∧
      Phi K d (C.transfer ∅) = ↑(min (Fintype.card I) (Fintype.card O)) :=
  matching_sharp K I O hd _ le_rfl

theorem rectangular_error_necessary (hd : 2 ≤ d) {e : ℝ}
    (bound : ∀ C : Net K I O Empty d, (d : ℝ) * Phi K d (C.transfer ∅) ≤ (C.wires ∅ : ℝ) + e) :
    ((d : ℝ) - 1) * ↑(min (Fintype.card I) (Fintype.card O)) ≤ e := by
  obtain ⟨C, _, hw, hp⟩ := rectangular_sharp K I O hd
  have h := bound C
  rw [hw, hp] at h
  linarith

omit [DecidableEq K] in
theorem skipCost_empty (C : Net K I O Empty d) (h : Fin (d-1)) :
    C.skipCost ∅ h = (C.transfer ∅).rank := by
  rw [skipCost, transfer_empty]
  have er : (C.skipMatrix ∅ h).rank = C.direct.rank := by
    let ro : O ⊕ ↥((∅ : Finset Empty).filter fun v => h < C.tagIndex v) → O :=
      Sum.elim id (fun v => v.val.elim)
    let ci : I ⊕ ↥((∅ : Finset Empty).filter fun v => C.tagIndex v < h) → I :=
      Sum.elim id (fun v => v.val.elim)
    have he : C.skipMatrix ∅ h = C.direct.submatrix ro ci := by
      ext o i
      rcases o with o | v
      · rcases i with i | v
        · rfl
        · exact v.val.elim
      · exact v.val.elim
    refine le_antisymm ?_ ((C.skipMatrix ∅ h).rank_submatrix_le Sum.inl Sum.inl)
    rw [he]
    exact C.direct.rank_submatrix_le ro ci
  rw [er, min_eq_right (le_min C.direct.rank_le_card_width C.direct.rank_le_card_height)]

theorem rank_error_sharp (K I O : Type) [Field K] [DecidableEq K] [Fintype I] [Fintype O]
    (hd : 2 ≤ d) (r : ℕ) (hr : r ≤ min (Fintype.card I) (Fintype.card O)) :
    ∃ C : Net K I O Empty d, C.wires ∅ = r ∧ (∀ h, C.skipCost ∅ h = r) ∧
      (d : ℝ) * Phi K d (C.transfer ∅) =
        (C.wires ∅ : ℝ) + ∑ h, (C.skipCost ∅ h : ℝ) ∧
      Phi K d (C.transfer ∅)^d = (C.sourceWires ∅ : ℝ) *
        ∏ h, ((C.outWires ∅ h : ℝ) + C.skipCost ∅ h) := by
  obtain ⟨C, hM, hw, hp⟩ := matching_sharp K I O hd r hr
  have hs (h : Fin (d-1)) : C.skipCost ∅ h = r := (C.skipCost_empty h).trans hM
  refine ⟨C, hw, hs, ?_, ?_⟩
  · simp only [hp, hw, hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    ring
  · have hs0 : C.sourceWires ∅ = r := by simpa [sourceWires, wires, inside] using hw
    simp [hp, hs0, hs, outWires]
    calc
      (r : ℝ)^d = (r : ℝ)^(d-1+1) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ d)]
      _ = _ := pow_succ' _ _

end Net

theorem Unleveled.rectangular_error_iff (K I O : Type) [Field K] [DecidableEq K]
    [Fintype I] [Fintype O] (hd : 2 ≤ d) (e : ℝ) :
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : Unleveled K I O V),
      G.DepthAtMost d → ∀ M, G.Computes M → (d : ℝ) * Phi K d M ≤ (G.wires : ℝ) + e) ↔
      ((d : ℝ) - 1) * ↑(min (Fintype.card I) (Fintype.card O)) ≤ e := by
  constructor
  · intro bound
    apply Net.rectangular_error_necessary (K := K) hd
    intro C
    have h := bound Empty C.forgetLevels C.forgetLevels_depth _ C.forgetLevels_computes
    rw [← C.wires_eq_forgetLevels] at h
    simpa only [Finset.univ_eq_empty] using h
  · intro he V _ _ G h M hm
    exact (G.endpoint_lower hd h hm).trans (add_le_add le_rfl he)

end
end FourierEndpoint.WireNetwork
