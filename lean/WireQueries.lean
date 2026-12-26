import WireDegreeGram

open Finset

namespace FourierEndpoint.WireNetwork.PartialMatch

abbrev Bits (n : ℕ) := Fin n → ZMod 2

abbrev Query (n k : ℕ) :=
  Σ S : {s : Finset (Fin n) // s.card = k}, ↥S.val → ZMod 2

def table (n k : ℕ) (K : Type) [Field K] : Matrix (Bits n) (Query n k) K :=
  Matrix.of fun x q => if ∀ i : ↥q.1.val, x i.val = q.2 i then 1 else 0

variable {a n k : ℕ}

def ones (x : Bits a) : Finset (Fin a) := univ.filter fun i => x i ≠ 0

def wt (x : Bits a) : ℕ := (ones x).card

noncomputable def embed (e : Fin a ↪ Fin n) (x : Bits a) : Bits n :=
  Function.extend e x (fun _ => 0)

theorem embed_on (e : Fin a ↪ Fin n) (x : Bits a) (i : Fin a) :
    embed e x (e i) = x i :=
  e.injective.extend_apply _ _ i

theorem embed_off (e : Fin a ↪ Fin n) (x : Bits a) (i : Fin n) (hi : i ∉ univ.map e) :
    embed e x i = 0 := by
  have he : ¬ ∃ j, e j = i := by simpa [mem_map] using hi
  simp [embed,Function.extend,he]

def allowance (n k : ℕ) (b : Bits a) : ℕ :=
  k - (n-a) - wt b

theorem query_masks (e : Fin a ↪ Fin n) (hk : k ≤ n) (b : Bits a) (hb : wt b ≤ k) :
    ∃ P S : Finset (Fin n), (ones b).map e ⊆ P ∧ P ⊆ (ones b).map e ∪ (univ.map e)ᶜ ∧
      P ⊆ S ∧ S.card = k ∧ (S \ P).card = allowance n k b := by
  let A := (ones b).map e
  let D := (univ.map e)ᶜ
  have cs : A.card = wt b := card_map _
  have ds : D.card = n-a := by simp [D,card_compl]
  have dj : Disjoint A D := by
    apply disjoint_left.mpr
    intro i hi di
    obtain ⟨j,_,rfl⟩ := mem_map.mp hi
    exact (mem_compl.mp di) (mem_map.mpr ⟨j,mem_univ _,rfl⟩)
  have c : (A ∪ D).card = wt b + (n-a) := by rw [card_union_of_disjoint dj,cs,ds]
  obtain ⟨P,hA,hD,hP⟩ := exists_subsuperset_card_eq (subset_union_left (s₁:=A) (s₂:=D))
    (show A.card ≤ min k (A ∪ D).card by omega) (min_le_right _ _)
  obtain ⟨S,hS,_,hs⟩ := exists_subsuperset_card_eq (subset_univ P)
    (show P.card ≤ k by omega) (by simpa using hk)
  refine ⟨P,S,hA,hD,hS,hs,?_⟩
  rw [card_sdiff_of_subset hS,allowance]
  omega

noncomputable def fill (e : Fin a ↪ Fin n) (b : Bits a) (P S : Finset (Fin n))
    (hs : S.card = k) (v : ↥(S \ P) → ZMod 2) : Query n k :=
  ⟨⟨S,hs⟩,fun i => if h : i.val ∈ P then embed e b i.val
    else v ⟨i.val,mem_sdiff.mpr ⟨i.property,h⟩⟩⟩

theorem fill_spec (e : Fin a ↪ Fin n) (b x : Bits a) (P S : Finset (Fin n))
    (hb : (ones b).map e ⊆ P) (hp : P ⊆ (ones b).map e ∪ (univ.map e)ᶜ)
    (hps : P ⊆ S) (hs : S.card = k) (v : ↥(S \ P) → ZMod 2) :
    (∀ i : ↥S, embed e x i.val = (fill e b P S hs v).2 i) ↔
      (∀ i, b i = 0 ∨ x i ≠ 0) ∧ v = fun i => embed e x i.val := by
  constructor
  · intro h
    constructor
    · intro i
      by_cases hi : b i = 0
      · exact .inl hi
      have he := hb (mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩)
      have hx := h ⟨e i,hps he⟩
      simp only [fill,dite_eq_left he,embed_on] at hx
      exact .inr (hx ▸ hi)
    · funext i
      have he := mem_sdiff.mp i.property
      have hx := h ⟨i.val,he.1⟩
      simpa only [fill,dite_eq_right he.2] using hx.symm
  · rintro ⟨h,rfl⟩ i
    simp only [fill]
    split
    · rename_i hi
      rcases mem_union.mp (hp hi) with he|he
      · obtain ⟨j,hj,hj'⟩ := mem_map.mp he
        rw [← hj',embed_on,embed_on]
        have nb : b j ≠ 0 := (mem_filter.mp hj).2
        have nx := (h j).resolve_left nb
        have one : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
        exact (one _ nx).trans (one _ nb).symm
      · rw [embed_off e x _ (mem_compl.mp he),embed_off e b _ (mem_compl.mp he)]
    · rfl

variable {K J : Type} [Field K] [Fintype J]

theorem fill_sum (e : Fin a ↪ Fin n) (b x : Bits a) (P S : Finset (Fin n))
    (hb : (ones b).map e ⊆ P) (hp : P ⊆ (ones b).map e ∪ (univ.map e)ᶜ)
    (hps : P ⊆ S) (hs : S.card = k) :
    (∑ v, table n k K (embed e x) (fill e b P S hs v)) =
      if ∀ i, b i = 0 ∨ x i ≠ 0 then 1 else 0 := by
  have he (v : ↥(S \ P) → ZMod 2) :
      table n k K (embed e x) (fill e b P S hs v) =
        if (∀ i, b i = 0 ∨ x i ≠ 0) ∧ v = fun i => embed e x i.val then 1 else 0 := by
    simp only [table, Matrix.of_apply]
    exact if_congr (fill_spec e b x P S hb hp hps hs v) rfl rfl
  simp_rw [he]
  by_cases h : ∀ i, b i = 0 ∨ x i ≠ 0 <;> simp [h]

theorem support_sum [DecidableEq K] {V : Type} [Fintype V] (f : V → J → K) {u : ℕ}
    (h : ∀ v, nnz (f v) ≤ u) :
    nnz (fun j => ∑ v, f v j) ≤ Fintype.card V * u := by
  classical
  have sub : nz (fun j => ∑ v, f v j) ⊆ univ.biUnion fun v => nz (f v) := by
    intro j hj
    obtain ⟨v,hv,ne⟩ := exists_ne_zero_of_sum_ne_zero ((mem_nz (fun j => ∑ v, f v j) j).mp hj)
    exact mem_biUnion.mpr ⟨v,hv,(mem_nz ..).mpr ne⟩
  exact (card_le_card sub).trans (card_biUnion_le.trans
    (by simpa only [nnz,sum_const,card_univ,smul_eq_mul] using
      sum_le_sum (s:=univ) (fun v _ => h v)))

theorem simulate [DecidableEq K] {u : ℕ} {Q : Matrix (Bits n) J K}
    {A : Matrix J (Query n k) K} (hm : Q * A = table n k K)
    (hu : ∀ y, nnz (A.transpose y) ≤ u)
    (e : Fin a ↪ Fin n) (hk : k ≤ n) (b : Bits a) :
    ∃ g : J → K, nnz g ≤ 2 ^ allowance n k b * u ∧
      ∀ x, wt x ≤ k → (∑ j, Q (embed e x) j * g j) =
        if ∀ i, b i = 0 ∨ x i ≠ 0 then 1 else 0 := by
  by_cases h : wt b ≤ k
  · obtain ⟨P,S,hb,hp,hps,hs,hc⟩ := query_masks e hk b h
    let f (v : ↥(S \ P) → ZMod 2) := A.transpose (fill e b P S hs v)
    refine ⟨fun j => ∑ v, f v j,?_,?_⟩
    · have he := support_sum f (fun v => hu _)
      simpa only [Fintype.card_fun,ZMod.card,Fintype.card_coe,hc] using he
    · intro x _
      simp only [mul_sum]
      rw [sum_comm,← fill_sum e b x P S hb hp hps hs]
      apply sum_congr rfl
      intro v _
      rw [← hm,Matrix.mul_apply]
      rfl
  · refine ⟨0,by simp [nnz,nz],?_⟩
    intro x hx
    have hn : ¬ ∀ i, b i = 0 ∨ x i ≠ 0 := by
      intro he
      refine h ((card_le_card (show ones b ⊆ ones x from ?_)).trans hx)
      exact fun i hi => mem_filter.mpr ⟨mem_univ _,(he i).resolve_left (mem_filter.mp hi).2⟩
    simp [hn]

end FourierEndpoint.WireNetwork.PartialMatch
