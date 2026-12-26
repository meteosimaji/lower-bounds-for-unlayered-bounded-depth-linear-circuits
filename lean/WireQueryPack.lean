import WireQueryWeights
import WireSubset

open Finset

namespace FourierEndpoint.WireNetwork.PartialMatch

open Spectral

variable {K J : Type} [Field K] [DecidableEq K] [Fintype J]
    {a n k u : ℕ} {Q : Matrix (Bits n) J K} {A : Matrix J (Query n k) K}

def Covers (k : ℕ) (e : Fin a ↪ Fin n) (Q : Matrix (Bits n) J K)
    (P F : Finset (Fin a)) (E : Finset (J × J)) : Prop :=
  ∀ b : Bits a, wt b ≤ k → P ⊆ ones b → ones b ⊆ P ∪ F →
    ∃ f : J → K, nz f ×ˢ nz f ⊆ E ∧
      ∀ x, (∑ j, Q (embed e x) j * f j) = subsetMatrix a K x b

theorem fill_representatives (e : Fin a ↪ Fin n) (b : Bits a) (P F : Finset (Fin a))
    (lo : P ⊆ ones b)
    (hS : (((P ∪ F).map e) ∪ (univ.map e)ᶜ).card = k)
    (v : ↥((((P ∪ F).map e) ∪ (univ.map e)ᶜ) \
      ((ones b).map e ∪ (univ.map e)ᶜ)) → ZMod 2) :
    let S := ((P ∪ F).map e) ∪ (univ.map e)ᶜ
    let L := P.map e ∪ (univ.map e)ᶜ
    let bits : Bits a := fun i => if i ∈ P then 1 else 0
    ∃ w : ↥(S \ L) → ZMod 2,
      fill e b ((ones b).map e ∪ (univ.map e)ᶜ) S hS v = fill e bits L S hS w := by
  intro S L bits
  let q := fill e b ((ones b).map e ∪ (univ.map e)ᶜ) S hS v
  refine ⟨fun i => q.2 ⟨i.val,(mem_sdiff.mp i.property).1⟩,?_⟩
  have eq : (fun i : ↥S => q.2 i) =
      (fill e bits L S hS (fun i => q.2 ⟨i.val,(mem_sdiff.mp i.property).1⟩)).2 := by
    funext i
    by_cases h : i.val ∈ L
    · have h' : i.val ∈ (ones b).map e ∪ (univ.map e)ᶜ :=
        union_subset_union (map_subset_map.mpr lo) Subset.rfl h
      simp only [q,fill,dite_eq_left h,dite_eq_left h']
      rcases mem_union.mp h with he|he
      · obtain ⟨j,hj,ee⟩ := mem_map.mp he
        have hb : b j ≠ 0 := (mem_filter.mp (lo hj)).2
        rw [← ee,embed_on,embed_on]
        exact (show ∀ x : ZMod 2, x ≠ 0 → x = 1 by decide) _ hb |>.trans (ite_eq_left hj).symm
      · rw [embed_off e b _ (mem_compl.mp he),embed_off e bits _ (mem_compl.mp he)]
    · exact (dite_eq_right_iff.mpr fun h' => (h h').elim).symm
  exact congrArg (Sigma.mk (⟨S,hS⟩ : {s : Finset (Fin n) // s.card = k})) eq

theorem group_cover (hm : Q * A = table n k K) (hu : ∀ q, nnz (A.transpose q) ≤ u)
    (e : Fin a ↪ Fin n) (P F : Finset (Fin a)) (dis : Disjoint P F)
    (size : k+a = n+P.card+F.card) :
    ∃ E, Covers k e Q P F E ∧ E.card ≤ 4^F.card * u^2 := by
  classical
  let D := (univ.map e)ᶜ
  let S := (P ∪ F).map e ∪ D
  let L := P.map e ∪ D
  have card (B : Finset (Fin a)) : (B.map e ∪ D).card = B.card + (n-a) := by
    have hd : Disjoint (B.map e) D :=
      disjoint_left.mpr fun _ hi hj => mem_compl.mp hj
        ((map_subset_map.mpr (subset_univ B)) hi)
    rw [card_union_of_disjoint hd,card_map]
    simp [D,card_compl]
  have hs : S.card = k := by
    dsimp [S]
    rw [card,card_union_of_disjoint dis]
    have h : a ≤ n := by simpa using Fintype.card_le_of_embedding e
    omega
  have sub : L ⊆ S := union_subset_union (map_subset_map.mpr subset_union_left) Subset.rfl
  have hF : (S \ L).card = F.card := by
    have hl : L.card = P.card + (n-a) := card P
    have h : a ≤ n := by simpa using Fintype.card_le_of_embedding e
    rw [card_sdiff_of_subset sub]
    omega
  let bits : Bits a := fun i => if i ∈ P then 1 else 0
  let B := univ.biUnion fun w : ↥(S \ L) → ZMod 2 => nz (A.transpose (fill e bits L S hs w))
  have hb : B.card ≤ 2^F.card * u := by
    refine card_biUnion_le.trans ?_
    have s := sum_le_sum (s:=univ) (fun w _ => hu (fill e bits L S hs w))
    simpa only [nnz,sum_const,card_univ,smul_eq_mul,Fintype.card_fun,Fintype.card_coe,ZMod.card,hF] using s
  refine ⟨B ×ˢ B,?_,?_⟩
  · intro b _ hlo hhi
    let P' := (ones b).map e ∪ D
    have hps : P' ⊆ S := union_subset_union (map_subset_map.mpr hhi) Subset.rfl
    let f := fun j => ∑ v, A j (fill e b P' S hs v)
    have hsub : nz f ⊆ B := by
      intro j hj
      obtain ⟨v,_,hv⟩ := exists_ne_zero_of_sum_ne_zero ((mem_nz f j).mp hj)
      obtain ⟨w,hw⟩ := fill_representatives e b P F hlo hs v
      rw [hw] at hv
      exact mem_biUnion.mpr ⟨w,mem_univ _,(mem_nz (A.transpose (fill e bits L S hs w)) j).mpr hv⟩
    refine ⟨f,product_subset_product hsub hsub,?_⟩
    intro x
    have he := fill_sum (K:=K) e b x P' S subset_union_left Subset.rfl hps hs
    rw [← hm] at he
    simp only [f,mul_sum]
    rw [sum_comm]
    simpa only [Matrix.mul_apply,subsetMatrix,Matrix.of_apply] using he
  rw [card_product,← sq]
  refine (Nat.pow_le_pow_left hb 2).trans_eq ?_
  rw [mul_pow,← pow_mul,mul_comm F.card,pow_mul]
  rfl

theorem single_cover (hm : Q * A = table n k K) (hu : ∀ q, nnz (A.transpose q) ≤ u)
    (e : Fin a ↪ Fin n) (P : Finset (Fin a))
    (size : k+a ≤ n+P.card) (hk : k ≤ n) :
    ∃ E, Covers k e Q P ∅ E ∧ E.card ≤ u^2 := by
  classical
  by_cases hp : P.card ≤ k
  · let b : Bits a := fun i => if i ∈ P then 1 else 0
    have hb : ones b = P := by ext i; simp [ones,b]
    have hw : wt b ≤ k := by rwa [wt,hb]
    obtain ⟨L,S,hb',hl,hls,hs,hc⟩ := query_masks e hk b hw
    rw [allowance,wt,hb,show k-(n-a)-P.card=0 by omega] at hc
    let f := fun j => ∑ v, A j (fill e b L S hs v)
    have hf : nnz f ≤ u := by
      have h := support_sum (fun v => A.transpose (fill e b L S hs v)) (fun v => hu _)
      simpa only [f, Fintype.card_fun,Fintype.card_coe,ZMod.card,hc,pow_zero,one_mul,
        Matrix.transpose_apply] using h
    refine ⟨nz f ×ˢ nz f,?_,by rw [card_product,← sq]; exact Nat.pow_le_pow_left hf 2⟩
    intro c _ hlc hhc
    have eq : c = b := by
      have ce := Subset.antisymm (by simpa using hhc : ones c ⊆ P) hlc
      funext i
      have hi : c i ≠ 0 ↔ b i ≠ 0 := by
        simpa [ones] using (show i ∈ ones c ↔ i ∈ ones b by rw [ce,hb])
      exact (show ∀ x y : ZMod 2, (x ≠ 0 ↔ y ≠ 0) → x=y by decide) _ _ hi
    subst c
    refine ⟨f,Subset.rfl,?_⟩
    intro x
    have he := fill_sum (K:=K) e b x L S hb' hl hls hs
    rw [← hm] at he
    simp only [f,mul_sum]
    rw [sum_comm]
    simpa only [Matrix.mul_apply,subsetMatrix,Matrix.of_apply] using he
  refine ⟨∅,?_,by simp⟩
  intro b hb lo _
  exact (hp ((card_le_card lo).trans hb)).elim

end FourierEndpoint.WireNetwork.PartialMatch
