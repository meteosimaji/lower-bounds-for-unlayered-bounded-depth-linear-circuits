import OAI.LinearAlgebra.FiniteFourier.PhaseCommonLabels
import OAI.LinearAlgebra.SpectralBooks.BasisSumClass

open Finset OAI.LinearAlgebra.FiniteFourier OAI.LinearAlgebra.SpectralBooks
open OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical

namespace FourierEndpoint.WireNetwork.WeightedGraph

noncomputable section

variable {K X Z C : Type} [Field K]

def Induced (M : Matrix X Z K) (color : X → Z → C) : Prop :=
  ∀ ⦃x x' z z'⦄, M x z ≠ 0 → M x' z' ≠ 0 → color x z = color x' z' →
    M x z' ≠ 0 → x = x' ∧ z = z'

abbrev Neighbors (M : Matrix X Z K) (z : Z) := {x // M x z ≠ 0}

abbrev Edge (M : Matrix X Z K) := Σ z, Neighbors M z

def four {F : Fin 4 → Sort*} (a : F 0) (b : F 1) (c : F 2) (d : F 3) : ∀ i, F i :=
  Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases d (fun i => i.elim0))))

theorem sample (A B : Raw.{0} (Fin 4) K)
    (read : ∀ i, B.Leg i → A.Leg i) (scale : ∀ i, B.Leg i → K)
    (h : ∀ v, B.coeff v = A.coeff (fun i => read i (v i)) * ∏ i, scale i (v i)) :
    B.Restricts A := by
  refine ⟨fun i b a => if a = read i b then scale i b else 0, fun v => ?_⟩
  simp_rw [Fintype.prod_ite_zero]
  simp [← funext_iff, mul_ite, h]

variable [Fintype X] [Fintype Z] [Fintype C] (M : Matrix X Z K)

def leg : Fin 4 → Type := ![X, Z, Edge M, Edge M]

instance legFintype (i : Fin 4) : Fintype (leg M i) :=
  four (F := fun j => Fintype (leg M j))
    (inferInstance : Fintype X) (inferInstance : Fintype Z)
    (inferInstance : Fintype (Edge M)) (inferInstance : Fintype (Edge M)) i

def colored : Raw (Fin 4) K where
  Leg := leg M
  finiteLeg := legFintype M
  coeff q :=
    let x : X := q 0
    let z : Z := q 1
    let e : Edge M := q 2
    let f : Edge M := q 3
    if x = e.2.val ∧ z = e.1 ∧ e = f then 1 else 0

def channel (F A : Type) [Field F] [Fintype A] : Raw (Fin 4) F :=
  Raw.maskDiagonal F {2, 3} A

theorem channel_value (v : ∀ i, MaskLeg ({2, 3} : Finset (Fin 4)) C i) :
    (channel K C).coeff v = if v 2 (by decide) = v 3 (by decide) then 1 else 0 := by
  simp only [channel, Raw.maskDiagonal, Crossing.basisTensor]
  let a : C := v 2 (by decide)
  rw [sum_eq_single_of_mem a (mem_univ _)]
  · have equiv : v = (fun _ _ => a) ↔ v 2 (by decide) = v 3 (by decide) := by
      constructor
      · intro h
        exact (congrFun (congrFun h 3) (by decide)).symm
      intro h
      funext i hi
      rcases (show i = 2 ∨ i = 3 by simpa using hi) with rfl | rfl
      · rfl
      · exact h.symm
    simp only [equiv]
  intro c _ hc
  exact ite_eq_right fun e => hc (congrFun (congrFun e 2) (by decide)).symm

omit [Fintype X] [Fintype Z] [Fintype C] in
theorem coefficients (color : X → Z → C) (hc : Induced M color)
    (x : X) (z : Z) (e f : Edge M) :
    (if x = e.2.val ∧ z = e.1 ∧ e = f then (1 : K) else 0) =
    phaseEntry M x z e.2.val f.1 *
      (if color e.2.val e.1 = color f.2.val f.1 then 1 else 0) * (M e.2.val e.1)⁻¹ := by
  by_cases he : x = e.2.val
  swap
  · simp [phaseEntry, he]
  subst x
  by_cases hf : z = f.1
  swap
  · have hn : ¬(z = e.1 ∧ e = f) := fun ⟨h, e'⟩ => hf (h.trans (congrArg Sigma.fst e'))
    simp [phaseEntry, hf, hn]
  subst z
  by_cases eq : e = f
  · subst f
    simp [phaseEntry, e.2.property]
  by_cases col : color e.2.val e.1 = color f.2.val f.1
  · have hz : M e.2.val f.1 = 0 := by
      by_contra edge
      obtain ⟨ex, ez⟩ := hc e.2.property f.2.property col edge
      apply eq
      obtain ⟨z, x⟩ := e
      obtain ⟨w, y⟩ := f
      change z = w at ez
      subst w
      exact congrArg (Sigma.mk z) (Subtype.ext ex)
    simp [phaseEntry, hz, eq]
  simp [col, eq]

theorem colored_restricts (color : X → Z → C) (hc : Induced M color) :
    (colored M).Restricts ((phaseRaw M).mul (channel K C)) := by
  let A := (phaseRaw M).mul (channel K C)
  let read : ∀ i, (colored M).Leg i → A.Leg i :=
    four (F := fun i => (colored M).Leg i → A.Leg i)
      (fun x => (x, fun h => False.elim ((by decide : (0 : Fin 4) ∉ ({2, 3} : Finset _)) h)))
      (fun z => (z, fun h => False.elim ((by decide : (1 : Fin 4) ∉ ({2, 3} : Finset _)) h)))
      (fun (e : Edge M) => (e.2.val, fun _ => color e.2.val e.1))
      (fun (f : Edge M) => (f.1, fun _ => color f.2.val f.1))
  let scale : ∀ i, (colored M).Leg i → K :=
    four (F := fun i => (colored M).Leg i → K)
      (fun _ => 1) (fun _ => 1) (fun (e : Edge M) => (M e.2.val e.1)⁻¹) (fun _ => 1)
  apply sample A _ read scale
  intro q
  change _ = ((phaseRaw M).coeff (fun i => (read i (q i)).1) *
    (channel K C).coeff (fun i => (read i (q i)).2)) * _
  erw [phaseRaw_coeff M (fun i => (read i (q i)).1),
    channel_value (K := K) (C := C) (fun i => (read i (q i)).2)]
  have prod : (∏ i, scale i (q i)) =
      (M (show Edge M from q 2).2.val (show Edge M from q 2).1)⁻¹ := by
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
    change (1 : K) * (1 * (_ * 1)) = _
    rw [mul_one, one_mul, one_mul]
    rfl
  erw [prod]
  exact coefficients M color hc (q 0) (q 1) (q 2) (q 3)

end

end FourierEndpoint.WireNetwork.WeightedGraph
