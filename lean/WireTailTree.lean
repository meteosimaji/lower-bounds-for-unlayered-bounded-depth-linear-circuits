import WireTailLeaf

open Finset

namespace FourierEndpoint.WireNetwork.PartialMatch

open Spectral Marked

variable {K : Type} [Field K] [DecidableEq K] {a n k h : ℕ}

theorem tail_cover (K : Type) [Field K] [DecidableEq K] (e : Fin a ↪ Fin n) (hk : k ≤ n)
    (F P : Finset (Fin a)) (dis : Disjoint P F)
    (m h : ℕ) (size : m+k+a=n+P.card+F.card) {z : ℝ} (hz : 1 ≤ z) :
    ∃ E, TailCover K k h e P F E ∧
      3^m*z^h*(E.card:ℝ) ≤ 3^m*z^h*2^F.card + z^P.card*(3+z)^F.card := by
  classical
  have pos : 0 ≤ z := zero_le_one.trans hz
  induction F using Finset.induction_on generalizing P m with
  | empty =>
    have tiny (i : Query n k) : nnz ((1 : Matrix (Query n k) (Query n k) K).transpose i) ≤ 1 := by
      rw [Matrix.transpose_one]
      have sub : nz ((1 : Matrix (Query n k) (Query n k) K) i) ⊆ {i} := by
        intro j hj
        simp [Matrix.one_apply,mem_nz] at hj
        exact mem_singleton.mpr hj.symm
      exact (card_le_card sub).trans (card_singleton _).le
    obtain ⟨E,cover,hc⟩ := single_cover (Matrix.mul_one (table n k K)) tiny e P
      (by simp at size; omega) hk
    refine ⟨E,fun b _ => cover b,?_⟩
    have one : (E.card:ℝ) ≤ 1 := by exact_mod_cast (by simpa using hc : E.card ≤ 1)
    rw [card_empty,pow_zero,mul_one,pow_zero,mul_one]
    exact (mul_le_of_le_one_right (by positivity) one).trans (le_add_of_nonneg_right (by positivity))
  | @insert i F hi ih =>
    rcases m with _|m
    · obtain ⟨E,cover,hc⟩ := tail_leaf (k := k) K e P (insert i F) dis (by omega) h hz
      refine ⟨E,cover,?_⟩
      rw [pow_zero,one_mul]
      exact hc.trans (le_add_of_nonneg_left (by positivity))
    have hin := (disjoint_insert_right.mp dis).1
    have hd := (disjoint_insert_right.mp dis).2
    have hdi : Disjoint (insert i P) F := disjoint_insert_left.mpr ⟨hi,hd⟩
    rw [card_insert_of_notMem hi] at size
    obtain ⟨E,hE,ec⟩ := ih P hd m (by omega)
    obtain ⟨D,hD,dc⟩ := ih (insert i P) hdi (m+1) (by rw [card_insert_of_notMem hin]; omega)
    refine ⟨E ∪ D,?_,?_⟩
    · intro b high hw lo top
      by_cases hb : i ∈ ones b
      · obtain ⟨f,hf,hg⟩ := hD b high hw (insert_subset hb lo) (by simpa [union_insert] using top)
        exact ⟨f,hf.trans subset_union_right,hg⟩
      have sub : ones b ⊆ P ∪ F := by
        intro j hj
        rcases mem_union.mp (top hj) with h|h
        · exact mem_union_left _ h
        obtain rfl|h := mem_insert.mp h
        · exact (hb hj).elim
        exact mem_union_right _ h
      obtain ⟨f,hf,hg⟩ := hE b high hw lo sub
      exact ⟨f,hf.trans subset_union_left,hg⟩
    rw [card_insert_of_notMem hi]
    rw [card_insert_of_notMem hin] at dc
    have union : ((E ∪ D).card:ℝ) ≤ (E.card:ℝ)+D.card := by exact_mod_cast card_union_le E D
    refine (mul_le_mul_of_nonneg_left union (by positivity : 0 ≤ (3:ℝ)^(m+1)*z^h)).trans ?_
    calc
      _ = 3*(3^m*z^h*(E.card:ℝ)) + 3^(m+1)*z^h*(D.card:ℝ) := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left ec (by norm_num : (0:ℝ) ≤ 3)) dc
      _ = _ := by ring

theorem tail_middle (K : Type) [Field K] [DecidableEq K] (e : Fin a ↪ Fin n)
    (hk : k ≤ n) (h : ℕ) {z : ℝ} (hz : 1 ≤ z) :
    ∃ T : Matrix (Query n k) (Bits a) K,
      (∀ x b, (∑ j, table n k K (embed e x) j * T j b) =
        if h ≤ wt b ∧ wt b ≤ k then subsetMatrix a K x b else 0) ∧
      ∀ v : Bits a → K, 3^(n-k)*z^h*(entries (T * Matrix.diagonal v * T.transpose):ℝ) ≤
        3^(n-k)*z^h*2^a + (3+z)^a := by
  classical
  obtain ⟨E,he,hc⟩ := tail_cover K e hk univ ∅ (by simp) (n-k) h
    (by simp [Nat.sub_add_cancel hk]) hz
  have data (b : Bits a) : ∃ f : Query n k → K, nz f ×ˢ nz f ⊆ E ∧
      ∀ x, (∑ j, table n k K (embed e x) j * f j) =
        if h ≤ wt b ∧ wt b ≤ k then subsetMatrix a K x b else 0 := by
    by_cases ok : h ≤ wt b ∧ wt b ≤ k
    · simp only [ite_eq_left ok]
      exact he b ok.1 ok.2 (empty_subset _) (by simp)
    exact ⟨0,by simp [nz],by simp [ok]⟩
  choose f hf hg using data
  let T := Matrix.of fun i b => f b i
  refine ⟨T,fun x b => hg b x,fun v => ?_⟩
  have bound : entries (T * Matrix.diagonal v * T.transpose) ≤ E.card := by
    let B := T * Matrix.diagonal v * T.transpose
    have eq : entries B = (univ.filter (fun p : Query n k × Query n k => B p.1 p.2 ≠ 0)).card := by
      simp only [entries,nnz,nz,card_filter,Fintype.sum_prod_type]
    rw [eq]
    apply card_le_card
    rintro ⟨i,j⟩ hij
    have ne : B i j ≠ 0 := (mem_filter.mp hij).2
    unfold B at ne
    rw [Matrix.mul_apply] at ne
    simp only [T, Matrix.mul_diagonal, Matrix.transpose_apply,Matrix.of_apply] at ne
    obtain ⟨b,_,hb⟩ := exists_ne_zero_of_sum_ne_zero ne
    exact hf b (mem_product.mpr
      ⟨(mem_nz ..).mpr (left_ne_zero_of_mul (left_ne_zero_of_mul hb)),
       (mem_nz ..).mpr (right_ne_zero_of_mul hb)⟩)
  simp only [card_univ,Fintype.card_fin,card_empty,pow_zero,one_mul] at hc
  have pos : 0 ≤ z := zero_le_one.trans hz
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr bound)
    (by positivity : 0 ≤ (3:ℝ)^(n-k)*z^h)).trans hc

end FourierEndpoint.WireNetwork.PartialMatch
