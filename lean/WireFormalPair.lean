import WireFormalBlock
import WireMarkedTensor

open Finset

namespace FourierEndpoint.WireNetwork.Marked

universe u

variable {K I O : Type} [Field K] {d : ℕ} {A : Type u} [Fintype A]

variable {I' O' : Type} {B : Type*} [Fintype B]

private theorem group_products {L : Type} [Field L] (w : A → Tag d) (v : B → Tag d)
    (h : Fin (d-1)) (g : ℕ) (x : A → L) (y : B → L) :
    (∑ p : A × B, if w p.1 h * v p.2 h = g then x p.1 * y p.2 else 0) =
      ∑ q ∈ degrees w h ×ˢ degrees v h,
        if q.1 * q.2 = g then
          (∑ a, if w a h = q.1 then x a else 0) * (∑ b, if v b h = q.2 then y b else 0)
        else 0 := by
  let f (p : A × B) := (w p.1 h,v p.2 h)
  have sub (p : A × B) (_ : p ∈ univ) : f p ∈ degrees w h ×ˢ degrees v h :=
    mem_product.mpr ⟨mem_image_of_mem _ (mem_univ p.1),mem_image_of_mem _ (mem_univ p.2)⟩
  rw [← sum_fiberwise_of_maps_to sub]
  apply sum_congr rfl
  rintro ⟨j,k⟩ _
  rw [sum_filter,Fintype.sum_prod_type]
  by_cases he : j*k = g
  · rw [ite_eq_left he,sum_mul_sum]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    by_cases e : w a h = j <;> by_cases z : v b h = k <;> simp [f,e,z,he]
  rw [ite_eq_right he]
  apply sum_eq_zero
  intro a _
  apply sum_eq_zero
  intro b _
  split
  · next ha =>
      have eq : w a h = j ∧ v b h = k := Prod.mk.inj ha
      rw [eq.1,eq.2,ite_eq_right he]
  rfl

theorem formalBlock_pair {w : A → Tag d} {v : B → Tag d}
    (F : A → Matrix O I K) (G : B → Matrix O' I' K)
    (hw : ∀ a h, 0 < w a h) (hv : ∀ b h, 0 < v b h) (h : Fin (d-1)) (g : ℕ) :
    formalBlock (pairTag w v) (pairMatrix F G) h g =
      ∑ q ∈ degrees w h ×ˢ degrees v h,
        if q.1 * q.2 = g then
          Matrix.kronecker (formalBlock w F h q.1) (formalBlock v G h q.2)
        else 0 := by
  ext ⟨o,p⟩ ⟨i,j⟩
  rw [Matrix.sum_apply]
  refine Eq.trans ?_ ((group_products w v h g (fun a => F a o i • tagChar K (w a))
    (fun b => G b p j • tagChar K (v b))).trans ?_)
  · simp only [formalBlock,Matrix.of_apply,pairTag,Pi.mul_apply]
    apply sum_congr rfl
    rintro ⟨a,b⟩ _
    change (if w a h * v b h = g then (F a o i * G b p j) • tagChar K (w a * v b) else 0) = _
    rw [tagChar_mul K (hw a) (hv b), mul_smul, mul_smul_comm, smul_mul_assoc,
      smul_comm (F a o i)]
  apply sum_congr rfl
  intro q _
  split <;> rfl

theorem formalCost_pair [Fintype I] [Fintype I'] {w : A → Tag d} {v : B → Tag d}
    (F : A → Matrix O I K) (G : B → Matrix O' I' K)
    (hw : ∀ a h, 0 < w a h) (hv : ∀ b h, 0 < v b h) (h : Fin (d-1)) :
    formalCost (pairTag w v) (pairMatrix F G) h ≤ formalCost w F h * formalCost v G h := by
  let C := fun j => formalBlock w F h j
  let D := fun k => formalBlock v G h k
  let U := degrees w h ×ˢ degrees v h
  let V := degrees (pairTag w v) h
  let f (q : ℕ × ℕ) := (C q.1).rank * q.1 * ((D q.2).rank * q.2)
  calc
    _ ≤ ∑ g ∈ V, ∑ q ∈ U, if q.1*q.2 = g then f q else 0 := by
      apply sum_le_sum
      intro g _
      rw [formalBlock_pair F G hw hv]
      refine (Nat.mul_le_mul_right _ (rank_sum _ _)).trans ?_
      rw [sum_mul]
      apply sum_le_sum
      intro q _
      split
      · next he =>
          rw [← he]
          exact (Nat.mul_le_mul_right _ (rank_kronecker_le (C q.1) (D q.2))).trans_eq
            (by unfold f; ring)
      simp
    _ ≤ ∑ q ∈ U, f q := by
      rw [sum_comm]
      apply sum_le_sum
      intro q _
      rw [sum_ite_eq]
      split <;> omega
    _ = _ := by
      simp only [U,Finset.sum_product,formalCost,sum_mul_sum,f,C,D]

end FourierEndpoint.WireNetwork.Marked
