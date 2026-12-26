import WireOrbitTensor

open Finset

namespace FourierEndpoint.WireNetwork.SupportLift

open PartialMatch LocalBlock OrbitCover

variable {m n a i : ℕ} {K J : Type} [Field K] [Fintype J]

def maskCopies (e : Fin m × Fin n ≃ Fin a) (i : ℕ) :
    Slice a i ↪ (Fin m → Bits n) where
  toFun x q t := if e (q,t) ∈ x.val then 1 else 0
  inj' := by
    intro x y h
    apply Subtype.ext
    ext j
    obtain ⟨⟨q,t⟩,rfl⟩ := e.surjective j
    have he := congrFun (congrFun h q) t
    change (if e (q,t) ∈ x.val then (1:ZMod 2) else 0) =
      (if e (q,t) ∈ y.val then 1 else 0) at he
    by_cases hx : e (q,t) ∈ x.val <;> by_cases hy : e (q,t) ∈ y.val <;> simp_all

theorem masks_avoid (e : Fin m × Fin n ≃ Fin a) (x y : Slice a i) :
    allPairs Orthogonal m (maskCopies e i x) (maskCopies e i y) ↔ Avoids x y := by
  rw [Avoids,disjoint_left]
  constructor
  · intro h j hx hy
    obtain ⟨⟨q,t⟩,rfl⟩ := e.surjective j
    have he := h q t
    change (if e (q,t) ∈ y.val then (1:ZMod 2) else 0) = 0 ∨
      (if e (q,t) ∈ x.val then (1:ZMod 2) else 0) = 0 at he
    simp [hx,hy] at he
  · intro h q t
    by_cases hx : e (q,t) ∈ x.val
    · exact Or.inl (ite_eq_right (h hx))
    exact Or.inr (ite_eq_right hx)

theorem sum_masked {X Y : Type} [Fintype X] [Fintype Y] (f : X ↪ Y) (w : Y → ℕ) :
    ∑ x, w (f x) ≤ ∑ y, w y := by
  rw [← sum_map univ f w]
  exact sum_le_sum_of_subset (subset_univ _)

theorem masks_pair (e : Fin m × Fin n ≃ Fin a)
    {Q : Matrix (Bits n) J K} {A : Matrix J (Bits n) K}
    (h : ∀ x y, (Q*A) x y ≠ 0 ↔ ∀ t, y t = 0 ∨ x t = 0)
    (x y : Slice a i) :
    ((matrixPower m Q).submatrix (maskCopies e i) id *
      (matrixPower m A).submatrix id (maskCopies e i)) x y ≠ 0 ↔ Avoids x y :=
  (power_pair (P := Orthogonal) h m (maskCopies e i x) (maskCopies e i y)).trans
    (masks_avoid e x y)

variable [DecidableEq K]

theorem sum_masks_power (e : Fin m × Fin n ≃ Fin a) (i : ℕ) (Q : Matrix (Bits n) J K) :
    (∑ x, nnz (((matrixPower m Q).submatrix (maskCopies e i) id) x)) ≤
      (∑ x, nnz (Q x))^m := by
  rw [← sum_power]
  exact sum_masked (maskCopies e i) (fun y => nnz (matrixPower m Q y))

end FourierEndpoint.WireNetwork.SupportLift
