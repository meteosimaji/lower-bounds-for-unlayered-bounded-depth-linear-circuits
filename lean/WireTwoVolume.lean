import WireThreeVolume

open Finset

namespace FourierEndpoint.WireNetwork

open Marked Spectral

variable {K X Y J : Type} [Field K] [DecidableEq K] [Fintype X] [Fintype Y] [Fintype J]

theorem Spectral.two_volume (Q : Matrix X J K) (A : Matrix J Y K) :
    Phi K 2 (Q * A)^2 ≤ (entries Q : ℝ) * entries A := by
  classical
  let C : Net K Y X J 2 :=
    { depth := by decide
      forward := { level := fun _ => 1
                   pos := fun _ => by decide
                   external := A
                   edge := 0
                   earlier := fun _ _ h => False.elim (h rfl) }
      below := fun _ => (by decide : 1 < 2)
      direct := 0
      sink := Q }
  have hs (j : J) (y : Y) : C.forward.signal univ j y = A j y := by
    rw [Side.signal_eq]
    simp [C]
  have ht : C.transfer univ = Q * A := by
    ext x y
    simp [Net.transfer, Matrix.mul_apply, hs, show C.direct = 0 from rfl,
      show C.sink = Q from rfl]
  have hi (j : J) : C.tagIndex j = 0 := by apply Fin.ext; omega
  have hz : C.skipMatrix univ 0 = 0 := by
    ext (x | ⟨a,ha⟩) (y | ⟨b,hb⟩)
    · rfl
    · simpa [hi] using (mem_filter.mp hb).2
    · simpa [hi] using (mem_filter.mp ha).2
    · simpa [hi] using (mem_filter.mp ha).2
  have h0 : C.skipCost univ 0 = 0 := by
    rw [Net.skipCost, hz, Matrix.rank_zero, Nat.min_zero]
  have ha : C.sourceWires univ = entries A := by
    simp [Net.sourceWires, Net.bypass, C, nnz, nz, entries]
  have hq : C.outWires univ 0 = entries Q := by
    rw [← entries_transpose Q, Net.outWires]
    simp only [hi, filter_true]
    simp [C, Side.degree, Side.parents, Net.backward, entries, nnz, nz]
    rfl
  have h := C.sharp_volume (by decide) univ
  rw [ht,ha] at h
  change Phi K 2 (Q * A)^2 ≤ (entries A : ℝ) *
    ∏ j : Fin 1, ((C.outWires univ j : ℝ) + C.skipCost univ j) at h
  rwa [Fin.prod_univ_one,h0,hq,Nat.cast_zero,add_zero,mul_comm] at h

end FourierEndpoint.WireNetwork
