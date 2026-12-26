import WireQueryOrbit
import WireGraphRectangle

open Finset

namespace FourierEndpoint.WireNetwork.PartialMatch

open WeightedGraph

variable {n k : ℕ} {K : Type} [Field K]

def maskColor (x : Bits n) (q : Query n k) : Bits n :=
  fun i => x i + if i ∈ q.1.val then 1 else 0

theorem mask_colors (n : ℕ) : Fintype.card (Bits n) = 2^n := by simp [Bits]

theorem mask_matching {x y : Bits n} {q r : Query n k}
    (hx : aligns x q) (hy : aligns y r) (hc : maskColor x q = maskColor y r)
    (cross : aligns x r) : x = y ∧ q = r := by
  have incl : r.1.val ⊆ q.1.val := by
    intro i hi
    have same : x i = y i := (cross ⟨i,hi⟩).trans (hy ⟨i,hi⟩).symm
    have he := congrFun hc i
    by_contra hm
    simp [maskColor,hi,hm,same] at he
  have se : r.1 = q.1 := Subtype.ext
    (eq_of_subset_of_card_le incl (le_of_eq (q.1.property.trans r.1.property.symm)))
  have eq : x = y := by
    funext i
    have he := congrFun hc i
    simp only [maskColor,se,add_left_inj] at he
    exact he
  subst y
  refine ⟨rfl,?_⟩
  rcases q with ⟨S,a⟩
  rcases r with ⟨T,b⟩
  change T = S at se
  subst T
  exact congrArg (fun f => (⟨S,f⟩ : Query n k)) (funext fun i => (hx i).symm.trans (cross i))

variable {M : Matrix (Bits n) (Query n k) K}

theorem match_induced (h : ∀ x q, M x q ≠ 0 ↔ aligns x q) : Induced M maskColor := by
  intro x y q r hx hy hc cross
  exact mask_matching ((h _ _).mp hx) ((h _ _).mp hy) hc ((h _ _).mp cross)

private def fillMask (q : Query n k) (v : ↥(q.1.valᶜ) → ZMod 2) : Bits n :=
  fun i => if hi : i ∈ q.1.val then q.2 ⟨i,hi⟩ else v ⟨i,mem_compl.mpr hi⟩

private def matchFiber (h : ∀ x q, M x q ≠ 0 ↔ aligns x q) (q : Query n k) :
    Neighbors M q ≃ (↥(q.1.valᶜ) → ZMod 2) where
  toFun x i := x.val i.val
  invFun v := ⟨fillMask q v,(h _ _).mpr (fun i => by simp [fillMask,i.property])⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    change fillMask q (fun j => x.val j.val) i = x.val i
    by_cases hi : i ∈ q.1.val
    · simp only [fillMask,dite_eq_left hi]
      exact ((h _ _).mp x.property ⟨i,hi⟩).symm
    simp [fillMask,hi]
  right_inv v := by
    funext i
    change fillMask q v i.val = v i
    simp [fillMask,mem_compl.mp i.property]

theorem match_degree (h : ∀ x q, M x q ≠ 0 ↔ aligns x q) (q : Query n k) :
    degree M q = 2^(n-k) := by
  classical
  rw [degree,Fintype.card_congr (matchFiber h q)]
  simp [q.1.property]

theorem match_edges [DecidableEq K] (hk : k ≤ n) (h : ∀ x q, M x q ≠ 0 ↔ aligns x q) :
    Marked.entries M = n.choose k * 2^n := by
  rw [← sum_degree]
  simp only [match_degree h,sum_const,card_univ,query_count,smul_eq_mul,mul_assoc,
    ← pow_add,Nat.add_sub_of_le hk]

end FourierEndpoint.WireNetwork.PartialMatch
