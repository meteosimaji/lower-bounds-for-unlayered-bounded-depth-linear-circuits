import WireQueryTree

open Finset

namespace FourierEndpoint.WireNetwork.PartialMatch

open Spectral Marked

variable {K : Type} [Field K] [DecidableEq K] {a n k h : ℕ}

def commonBits {I : Type} [Fintype I] (w : I → ZMod 2 × ZMod 2) : Finset I :=
  univ.filter fun i => w i = (1,1)

theorem common_weight {I : Type} [Fintype I] [DecidableEq I] (z : ℝ) :
    ∑ w : I → ZMod 2 × ZMod 2, z^(commonBits w).card = (3+z)^Fintype.card I := by
  classical
  let weight (p : ZMod 2 × ZMod 2) := if p = (1,1) then z else (1:ℝ)
  have each (w : I → ZMod 2 × ZMod 2) : z^(commonBits w).card = ∏ i, weight (w i) := by
    rw [commonBits,← prod_const]
    exact prod_filter _ _
  have count : ∑ p, weight p = 3+z := by
    rw [Fintype.sum_prod_type,show (univ : Finset (ZMod 2)) = {0,1} by decide]
    simp [weight]
    ring
  simp_rw [each]
  rw [← Fintype.prod_sum (κ := fun _ : I => ZMod 2 × ZMod 2) (fun _ p => weight p)]
  simp only [count,prod_const,card_univ]

theorem common_tail {I : Type} [Fintype I] [DecidableEq I] (d h : ℕ) {z : ℝ} (hz : 1 ≤ z) :
    z^h * ((univ.filter fun w : I → ZMod 2 × ZMod 2 => h ≤ d+(commonBits w).card).card : ℝ)
      ≤ z^d * (3+z)^Fintype.card I := by
  classical
  rw [← common_weight (I := I),mul_sum,card_filter,Nat.cast_sum,mul_sum]
  have pos : 0 ≤ z := zero_le_one.trans hz
  apply sum_le_sum
  intro w _
  split
  · rename_i he
    rw [Nat.cast_one,mul_one,← pow_add]
    exact pow_le_pow_right₀ hz he
  rw [Nat.cast_zero,mul_zero]
  positivity

def TailCover (K : Type) [Field K] [DecidableEq K] (k h : ℕ) (e : Fin a ↪ Fin n)
    (P F : Finset (Fin a)) (E : Finset (Query n k × Query n k)) : Prop :=
  ∀ b : Bits a, h ≤ wt b → wt b ≤ k → P ⊆ ones b → ones b ⊆ P ∪ F →
    ∃ f : Query n k → K, nz f ×ˢ nz f ⊆ E ∧
      ∀ x, (∑ j, table n k K (embed e x) j * f j) = subsetMatrix a K x b

theorem fill_one (e : Fin a ↪ Fin n) (b bits : Bits a) (P S L : Finset (Fin n))
    (hs : S.card = k) (hb : (ones b).map e ⊆ P) (v : ↥(S \ P) → ZMod 2)
    (w : ↥(S \ L) → ZMod 2) (eq : fill e b P S hs v = fill e bits L S hs w)
    (i : Fin a) (hi : i ∈ ones b) (mem : e i ∈ S \ L) :
    w ⟨e i,mem⟩ = 1 := by
  have same : (fill e b P S hs v).2 = (fill e bits L S hs w).2 :=
    eq_of_heq (Sigma.mk.inj eq).2
  have out := mem_sdiff.mp mem
  have at_i := congrFun same ⟨e i,out.1⟩
  have inside := hb (mem_map.mpr ⟨i,hi,rfl⟩)
  simp only [fill,dite_eq_left inside,dite_eq_right out.2,embed_on] at at_i
  exact at_i.symm.trans ((show ∀ x : ZMod 2, x ≠ 0 → x = 1 by decide) _ (mem_filter.mp hi).2)

theorem fill_common (e : Fin a ↪ Fin n) (b bits : Bits a) (P : Finset (Fin a))
    (S : Finset (Fin n)) (hs : S.card = k)
    (lo : P ⊆ ones b) (sub : (ones b).map e ⊆ S)
    (w : ↥(S \ (P.map e ∪ (univ.map e)ᶜ)) → ZMod 2 × ZMod 2)
    (v u : ↥(S \ ((ones b).map e ∪ (univ.map e)ᶜ)) → ZMod 2)
    (left : fill e b ((ones b).map e ∪ (univ.map e)ᶜ) S hs v =
      fill e bits (P.map e ∪ (univ.map e)ᶜ) S hs (fun i => (w i).1))
    (right : fill e b ((ones b).map e ∪ (univ.map e)ᶜ) S hs u =
      fill e bits (P.map e ∪ (univ.map e)ᶜ) S hs (fun i => (w i).2)) :
    wt b ≤ P.card+(commonBits w).card := by
  let I := S \ (P.map e ∪ (univ.map e)ᶜ)
  have mem (i : ↥(ones b \ P)) : e i.val ∈ I := by
    obtain ⟨one,out⟩ := mem_sdiff.mp i.property
    refine mem_sdiff.mpr ⟨sub (mem_map.mpr ⟨_,one,rfl⟩),fun h => ?_⟩
    rcases mem_union.mp h with bad | bad
    · exact out ((mem_map' _).mp bad)
    exact (mem_compl.mp bad) (mem_map.mpr ⟨_,mem_univ _,rfl⟩)
  let f (i : ↥(ones b \ P)) : ↥(commonBits w) :=
    ⟨⟨e i.val,mem i⟩,mem_filter.mpr ⟨mem_univ _,Prod.ext
      (fill_one e b bits _ _ _ hs subset_union_left v _ left i.val
        (mem_sdiff.mp i.property).1 (mem i))
      (fill_one e b bits _ _ _ hs subset_union_left u _ right i.val
        (mem_sdiff.mp i.property).1 (mem i))⟩⟩
  have inj : Function.Injective f := fun _ _ h => Subtype.ext (e.injective
    (congrArg (fun j : ↥(commonBits w) => j.val.val) h))
  have size := Fintype.card_le_of_injective f inj
  rw [Fintype.card_coe,Fintype.card_coe,card_sdiff_of_subset lo] at size
  unfold wt
  omega

theorem tail_leaf (K : Type) [Field K] [DecidableEq K]
    (e : Fin a ↪ Fin n) (P F : Finset (Fin a)) (dis : Disjoint P F)
    (size : k+a=n+P.card+F.card) (h : ℕ) {z : ℝ} (hz : 1 ≤ z) :
    ∃ E, TailCover K k h e P F E ∧ z^h*(E.card:ℝ) ≤ z^P.card*(3+z)^F.card := by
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
  let T := univ.filter fun w : ↥(S \ L) → ZMod 2 × ZMod 2 => h ≤ P.card + (commonBits w).card
  let pair (w : ↥(S \ L) → ZMod 2 × ZMod 2) :=
    (fill e bits L S hs (fun i => (w i).1),fill e bits L S hs (fun i => (w i).2))
  refine ⟨T.image pair,?_,?_⟩
  · intro b high _ hlo hhi
    let P' := (ones b).map e ∪ D
    have hps : P' ⊆ S := union_subset_union (map_subset_map.mpr hhi) Subset.rfl
    let f := fun j => ∑ v, (1 : Matrix (Query n k) (Query n k) K) j (fill e b P' S hs v)
    refine ⟨f,?_,?_⟩
    · have get {j} (hj : j ∈ nz f) : ∃ v, j = fill e b P' S hs v := by
        obtain ⟨v,_,hv⟩ := exists_ne_zero_of_sum_ne_zero ((mem_nz f j).mp hj)
        refine ⟨v,?_⟩
        by_contra bad
        simp only [Matrix.one_apply,ite_eq_right bad,ne_eq,not_true_eq_false] at hv
      rintro ⟨i,j⟩ mem
      obtain ⟨v,rfl⟩ := get (mem_product.mp mem).1
      obtain ⟨u,rfl⟩ := get (mem_product.mp mem).2
      obtain ⟨l,hl⟩ := fill_representatives e b P F hlo hs v
      obtain ⟨r,hr⟩ := fill_representatives e b P F hlo hs u
      let w : ↥(S \ L) → ZMod 2 × ZMod 2 := fun j => (l j,r j)
      have many := high.trans (fill_common e b bits P S hs hlo ((subset_union_left).trans hps)
        w v u hl hr)
      exact mem_image.mpr ⟨w,mem_filter.mpr ⟨mem_univ _,many⟩,Prod.ext hl.symm hr.symm⟩
    intro x
    simp only [f,mul_sum]
    rw [sum_comm]
    have he := fill_sum (K:=K) e b x P' S subset_union_left Subset.rfl hps hs
    simpa only [Matrix.one_apply,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true,
      subsetMatrix,Matrix.of_apply] using he
  have bound := common_tail (I := ↥(S \ L)) P.card h hz
  rw [Fintype.card_coe,hF] at bound
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr card_image_le)
    (pow_nonneg (zero_le_one.trans hz) h)).trans bound

end FourierEndpoint.WireNetwork.PartialMatch
