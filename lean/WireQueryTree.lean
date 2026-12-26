import WireQueryPack

open Finset

namespace FourierEndpoint.WireNetwork.PartialMatch

open Spectral Marked

variable {K J : Type} [Field K] [DecidableEq K] [Fintype J]
    {a n k u : ℕ} {Q : Matrix (Bits n) J K} {A : Matrix J (Query n k) K}

theorem prefix_cover (hm : Q * A = table n k K) (hu : ∀ q, nnz (A.transpose q) ≤ u)
    (e : Fin a ↪ Fin n) (hk : k ≤ n)
    (F P : Finset (Fin a)) (dis : Disjoint P F)
    (m : ℕ) (size : m+k+a=n+P.card+F.card) :
    ∃ E, Covers k e Q P F E ∧
      3^m * E.card ≤ (3^m*2^F.card+4^F.card)*u^2 := by
  classical
  induction F using Finset.induction_on generalizing P m with
  | empty =>
    obtain ⟨E,h,hc⟩ := single_cover hm hu e P (by simp at size; omega) hk
    refine ⟨E,h,(Nat.mul_le_mul_left _ hc).trans ?_⟩
    rw [card_empty,pow_zero,mul_one]
    exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  | @insert i F hi ih =>
    rcases m with _|m
    · obtain ⟨E,h,hc⟩ := group_cover hm hu e P (insert i F) dis (by omega)
      refine ⟨E,h,?_⟩
      rw [pow_zero,one_mul]
      exact hc.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
    have hin := (disjoint_insert_right.mp dis).1
    have hd := (disjoint_insert_right.mp dis).2
    have hdi : Disjoint (insert i P) F := disjoint_insert_left.mpr ⟨hi,hd⟩
    rw [card_insert_of_notMem hi] at size
    obtain ⟨E,hE,ec⟩ := ih P hd m (by omega)
    obtain ⟨D,hD,dc⟩ := ih (insert i P) hdi (m+1) (by rw [card_insert_of_notMem hin]; omega)
    refine ⟨E ∪ D,?_,?_⟩
    · intro b hw lo top
      by_cases hb : i ∈ ones b
      · obtain ⟨f,hf,hg⟩ := hD b hw (insert_subset hb lo) (by simpa [union_insert] using top)
        exact ⟨f,hf.trans subset_union_right,hg⟩
      have sub : ones b ⊆ P ∪ F := by
        intro j hj
        rcases mem_union.mp (top hj) with h|h
        · exact mem_union_left _ h
        obtain rfl|h := mem_insert.mp h
        · exact (hb hj).elim
        exact mem_union_right _ h
      obtain ⟨f,hf,hg⟩ := hE b hw lo sub
      exact ⟨f,hf.trans subset_union_left,hg⟩
    rw [card_insert_of_notMem hi]
    refine (Nat.mul_le_mul_left _ (card_union_le E D)).trans ?_
    calc
      _ = 3 * (3^m * E.card) + 3^(m+1) * D.card := by ring
      _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_left 3 ec) dc
      _ = _ := by ring

theorem tree_middle (hm : Q * A = table n k K) (hu : ∀ q, nnz (A.transpose q) ≤ u)
    (e : Fin a ↪ Fin n) (hk : k ≤ n) :
    ∃ R : Matrix J (Bits a) K,
      (∀ x b, (∑ j, Q (embed e x) j * R j b) =
        if wt b ≤ k then subsetMatrix a K x b else 0) ∧
      ∀ z : Bits a → K, 3^(n-k) * entries (R * Matrix.diagonal z * R.transpose) ≤
        (3^(n-k)*2^a + 4^a)*u^2 := by
  classical
  obtain ⟨E,he,hc⟩ := prefix_cover hm hu e hk univ ∅ (by simp) (n-k)
    (by simp [Nat.sub_add_cancel hk])
  have data (b : Bits a) : ∃ f : J → K, nz f ×ˢ nz f ⊆ E ∧
      ∀ x, (∑ j, Q (embed e x) j * f j) =
        if wt b ≤ k then subsetMatrix a K x b else 0 := by
    by_cases h : wt b ≤ k
    · simp only [ite_eq_left h]
      exact he b h (empty_subset _) (by simp)
    · exact ⟨0,by simp [nz],by simp [h]⟩
  choose f hf hg using data
  let R := Matrix.of fun i b => f b i
  refine ⟨R,fun x b => hg b x,fun z => ?_⟩
  have bound : entries (R * Matrix.diagonal z * R.transpose) ≤ E.card := by
    let B := R * Matrix.diagonal z * R.transpose
    have eq : entries B = (univ.filter (fun p : J × J => B p.1 p.2 ≠ 0)).card := by
      simp only [entries,nnz,nz,card_filter,Fintype.sum_prod_type]
    rw [eq]
    apply card_le_card
    rintro ⟨i,j⟩ hij
    have ne : B i j ≠ 0 := (mem_filter.mp hij).2
    unfold B at ne
    rw [Matrix.mul_apply] at ne
    simp only [R, Matrix.mul_diagonal, Matrix.transpose_apply,Matrix.of_apply] at ne
    obtain ⟨b,_,hb⟩ := exists_ne_zero_of_sum_ne_zero ne
    exact hf b (mem_product.mpr
      ⟨(mem_nz ..).mpr (left_ne_zero_of_mul (left_ne_zero_of_mul hb)),
       (mem_nz ..).mpr (right_ne_zero_of_mul hb)⟩)
  simp only [card_univ,Fintype.card_fin] at hc
  exact (Nat.mul_le_mul_left _ bound).trans hc

end FourierEndpoint.WireNetwork.PartialMatch
