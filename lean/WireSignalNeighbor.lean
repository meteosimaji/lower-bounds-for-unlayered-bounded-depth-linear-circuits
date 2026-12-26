import WireDoubleCharge

open Finset

namespace FourierEndpoint.WireNetwork

variable {I O V K : Type} [Field K] [DecidableEq K] [Fintype I] [Fintype V]
    {d L : ℕ}

namespace Side

variable (A : Side K I V)

theorem cheap_parent (hL : 2 ≤ L) {u : V} (hu : L+1 ≤ nnz (A.signal univ u))
    (hf : 2 ≤ A.degree univ u) (hp : A.overhead u < 2) :
    ∃ v ∈ A.generators L, v ≠ u ∧ ∃ c : K, c ≠ 0 ∧
      nnz (A.external u) = 1 ∧
      ∀ i, A.external u i = 0 → A.signal univ u i = c * A.signal univ v i := by
  classical
  have h := A.nnz_step univ u
  unfold overhead degree at hp
  unfold degree at hf
  have hn : 0 < nnz (A.external u) := by
    by_contra! he
    rw [ite_eq_left (by omega)] at hp
    omega
  have hs : (A.parents univ u).card = 1 := by
    by_contra ne
    rw [card_eq_zero.mp (show (A.parents univ u).card = 0 by split at hp <;> omega),
      sum_empty] at h
    split at hp <;> omega
  have ha : nnz (A.external u) = 1 := by split at hp <;> omega
  obtain ⟨w,hw⟩ := card_eq_one.mp hs
  rw [hw,sum_singleton,ha] at h
  obtain ⟨v,hv,b,hb⟩ := A.is_multiple L hL w (by omega)
  let c := A.edge u w * b
  have step (i : I) : A.signal univ u i = A.external u i + c * A.signal univ v i := by
    rw [A.signal_eq,sum_eq_single w]
    · rw [hb,Pi.smul_apply,smul_eq_mul,← mul_assoc]
    · intro z hz hne
      have h0 : A.edge u z = 0 := by
        by_contra he
        have hz' : z ∈ A.parents univ u := mem_filter.mpr ⟨hz,he⟩
        rwa [hw,mem_singleton,iff_false_intro hne] at hz'
      rw [h0,zero_mul]
    · simp
  have key (g : ∀ i, A.external u i = 0 → A.signal univ u i = 0) : False := by
    have hsub : nz (A.signal univ u) ⊆ nz (A.external u) := by
      intro i hi
      exact (mem_nz ..).mpr (mt (g i) ((mem_nz ..).mp hi))
    have hk : nnz (A.signal univ u) ≤ nnz (A.external u) := card_le_card hsub
    omega
  have hc : c ≠ 0 := fun h => key fun i hi => by rw [step i,hi,h,zero_mul,zero_add]
  refine ⟨v,hv,?_,c,hc,ha,fun i hi => by rw [step i,hi,zero_add]⟩
  intro he
  subst v
  by_cases h1 : c = 1
  · have hz (i : I) : A.external u i = 0 := by
      have h := step i
      rw [h1,one_mul] at h
      exact (add_left_inj (A.signal univ u i)).mp (by rw [zero_add,← h])
    simp [nnz,nz,hz] at ha
  refine key (fun i hi => ?_)
  have h := step i
  rw [hi,zero_add] at h
  exact (mul_eq_zero.mp (show (c-1)*A.signal univ u i = 0 by
    rw [sub_mul,one_mul,← h,sub_self])).resolve_left (sub_ne_zero.mpr h1)

end Side

def Approximates (x y : I → K) (r : ℕ) : Prop :=
  ∃ c : K, c ≠ 0 ∧ ∃ S : Finset I, S.card ≤ r ∧ ∀ i ∉ S, x i = c * y i

omit [DecidableEq K] [Fintype I] in
theorem Approximates.mono {x y : I → K} {a b : ℕ}
    (ha : Approximates x y a) (h : a ≤ b) : Approximates x y b := by
  obtain ⟨c,hc,S,hS,g⟩ := ha
  exact ⟨c,hc,S,hS.trans h,g⟩

theorem Approximates.unique {M : Matrix O I K} {a b r : ℕ} (hr : a+b < r)
    (hs : RowDistance M r) {x y : O} {z : I → K}
    (hx : Approximates (M x) z a) (hy : Approximates (M y) z b) : x = y := by
  classical
  obtain ⟨c,hc,S,hS,g⟩ := hx
  obtain ⟨e,he,T,hT,f⟩ := hy
  by_contra h
  have hd := hs x y h (c/e)
  have sub : nz (fun i => M x i - c/e * M y i) ⊆ S ∪ T := by
    intro i hi
    by_contra h
    rw [mem_union,not_or] at h
    apply (mem_nz ..).mp hi
    rw [g i h.1,f i h.2,← mul_assoc,div_mul_cancel₀ _ he,sub_self]
  have hb := hd.trans ((card_le_card sub).trans (card_union_le _ _))
  omega

end FourierEndpoint.WireNetwork
