import WireCoefficients
import WireTagMass

open Finset

namespace FourierEndpoint.WireNetwork.Marked

variable {K I O A B : Type} [Field K] {d : ℕ}

theorem rank_vectors [Fintype B] (W : Matrix A B K) :
    ∃ x : Fin W.rank → A → K, ∃ y : Fin W.rank → B → K,
      ∀ a b, W a b = ∑ l, x l a * y l b := by
  classical
  let U := LinearMap.range W.mulVecLin
  let basis := Module.finBasis K U
  let col (b : B) : U := ⟨W.col b,Pi.single b 1,W.mulVec_single_one b⟩
  refine ⟨fun l => (basis l).val,fun l b => (basis.repr (col b)) l,?_⟩
  intro a b
  have eq := congrArg (fun v : U => v.val a) (basis.sum_repr (col b))
  change (↑(∑ l, (basis.repr (col b)) l • basis l) : A → K) a = W a b at eq
  rw [Submodule.coe_sum,Finset.sum_apply] at eq
  simpa only [Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,mul_comm] using! eq.symm

private theorem neutral_scale_sum [Fintype A] (h : Fin (d-1))
    (x : A → MonoidAlgebra K (Tag d)) (u : A → K)
    (hx : ∀ a t, (x a).coeff t ≠ 0 → t h = 1)
    (t : Tag d) (ht : (∑ a, MonoidAlgebra.single 1 (u a) * x a).coeff t ≠ 0) :
    t h = 1 := by
  obtain ⟨a,_,ha⟩ := tag_sum (Finsupp.mem_support_iff.mpr ht)
  obtain ⟨_,s,hs,rfl⟩ := tag_shift ha
  rw [one_mul]
  exact hx a _ (Finsupp.mem_support_iff.mp hs)

theorem rank_through [Fintype A] [Fintype B] (h : Fin (d-1))
    (M : Matrix O I (MonoidAlgebra K (Tag d))) (W : Matrix A B K)
    (X : A → O → MonoidAlgebra K (Tag d)) (Y : B → I → MonoidAlgebra K (Tag d))
    (hx : ∀ a o t, (X a o).coeff t ≠ 0 → t h = 1)
    (hy : ∀ b i t, (Y b i).coeff t ≠ 0 → t h = 1)
    (hm : ∀ o i, M o i = ∑ a, X a o * ∑ b, MonoidAlgebra.single 1 (W a b) * Y b i) :
    ∃ x : Fin W.rank → O → MonoidAlgebra K (Tag d),
    ∃ y : Fin W.rank → I → MonoidAlgebra K (Tag d),
      M = ∑ l, Matrix.vecMulVec (x l) (y l) ∧
      (∀ l o t, (x l o).coeff t ≠ 0 → t h = 1) ∧
      (∀ l i t, (y l i).coeff t ≠ 0 → t h = 1) := by
  obtain ⟨p,q,hpq⟩ := rank_vectors W
  let e : K →+* MonoidAlgebra K (Tag d) := MonoidAlgebra.singleOneRingHom
  refine ⟨fun l o => ∑ a, e (p l a) * X a o, fun l i => ∑ b, e (q l b) * Y b i,?_,?_,?_⟩
  · apply Matrix.ext
    intro o i
    rw [hm,Matrix.sum_apply]
    change (∑ a, X a o * ∑ b, e (W a b) * Y b i) = _
    simp only [hpq,map_sum,map_mul,Matrix.vecMulVec_apply,Finset.mul_sum,Finset.sum_mul]
    rw [sum_comm, sum_comm (γ:=Fin W.rank) (α:=B)]
    apply sum_congr rfl
    intro b _
    rw [sum_comm]
    apply sum_congr rfl
    intro l _
    apply sum_congr rfl
    intro b _
    ring
  · intro l o
    exact neutral_scale_sum h (fun a => X a o) (p l) (fun a => hx a o)
  · intro l i
    exact neutral_scale_sum h (fun b => Y b i) (q l) (fun b => hy b i)

end FourierEndpoint.WireNetwork.Marked
