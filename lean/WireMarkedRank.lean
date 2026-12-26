import WireMarked

open Finset

namespace FourierEndpoint.WireNetwork.Marked

universe u v w z

variable {K I O : Type} [Field K] [DecidableEq K] [Fintype I] [Fintype O]
    {d : ℕ} {A : Type u} [Fintype A]


def Cut (T : Finset (Tag d)) (w : A → Tag d) (F : A → Matrix O I K)
    (h : Fin (d-1)) (c : ℕ) : Prop :=
  ∃ (J : Type v) (L : Type w) (R : Type z) (_ : Fintype J) (_ : Fintype L) (_ : Fintype R)
    (g : J → ℕ) (u : J → L → Tag d) (v : J → R → Tag d)
    (x : J → L → O → K) (y : J → R → I → K),
    (∑ j, g j) ≤ c ∧
    (∀ j l, u j l ∈ T) ∧
    (∀ j l r, (u j l * v j r) h = g j) ∧
    ∀ t, piece w F t = ∑ j, ∑ l, ∑ r, if u j l * v j r = t then
      Matrix.vecMulVec (x j l) (y j r) else 0

omit [Fintype I] [Fintype O] [DecidableEq K] in
theorem alphabet {w : A → Tag d} {F : A → Matrix O I K}
    {c : Fin (d-1) → ℕ} (cuts : ∀ h, Resolves.{u,v,w,z} w F h (c h)) :
    ∃ T : Finset (Tag d), (∀ a, w a ∈ T) ∧ ∀ h, Cut.{u,v,w,z} T w F h (c h) := by
  classical
  choose J L R hJ hL hR g x y X Y hg using cuts
  let T := fun h => (univ : Finset (J h × L h)).image fun p => x h p.1 p.2
  refine ⟨(univ.image w) ∪ univ.biUnion T, fun a => mem_union.mpr (.inl (mem_image_of_mem _ (mem_univ a))), ?_⟩
  intro h
  refine ⟨J h,L h,R h,hJ h,hL h,hR h,g h,x h,y h,X h,Y h,(hg h).1,?_,(hg h).2⟩
  intro j l
  exact mem_union.mpr (.inr (mem_biUnion.mpr
    ⟨h,mem_univ _,mem_image.mpr ⟨(j,l),mem_univ _,rfl⟩⟩))

omit [DecidableEq K] [Fintype O] in
theorem rank_sum {B : Type*} (T : Finset B) (M : B → Matrix O I K) :
    (∑ t ∈ T, M t).rank ≤ ∑ t ∈ T, (M t).rank := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert b S hb ih =>
    rw [sum_insert hb,sum_insert hb]
    refine le_trans ?_ (Nat.add_le_add_left ih (M b).rank)
    rw [Matrix.rank,Matrix.mulVecLin_add]
    exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
      (Submodule.finrank_add_le_finrank_add_finrank _ _)

omit [DecidableEq K] [Fintype O] in
private theorem rank_split {L R : Type*} [Fintype L] [Fintype R]
    (T : Finset (Tag d)) (a : L → Tag d) (b : R → Tag d)
    (x : L → O → K) (y : R → I → K) (sub : ∀ l, a l ∈ T) (t : Tag d) :
    (∑ l, ∑ r, if a l * b r = t then Matrix.vecMulVec (x l) (y r) else 0).rank ≤ T.card := by
  let U (s : Tag d) := ∑ l, if a l = s then x l else 0
  let V (s : Tag d) := ∑ r, if s * b r = t then y r else 0
  have eq : (∑ l, ∑ r, if a l * b r = t then Matrix.vecMulVec (x l) (y r) else 0) =
      ∑ s ∈ T, Matrix.vecMulVec (U s) (V s) := by
    ext o i
    simp only [Matrix.sum_apply,Matrix.vecMulVec_apply,U,V,Finset.sum_apply,sum_mul,ite_apply,
      Pi.zero_apply,ite_mul,zero_mul]
    rw [sum_comm (s:=T)]
    refine sum_congr rfl fun l _ => ?_
    rw [sum_ite_eq,ite_eq_left (sub l),mul_sum]
    refine sum_congr rfl fun r _ => ?_
    by_cases h : a l * b r = t <;> simp [h, Matrix.vecMulVec_apply]
  rw [eq]
  refine (rank_sum _ _).trans ?_
  simpa using sum_le_sum (s:=T) (fun s _ => Matrix.rank_vecMulVec_le (U s) (V s))

omit [DecidableEq K] [Fintype O] in
theorem Cut.bound {T : Finset (Tag d)} {w : A → Tag d} {F : A → Matrix O I K}
    {h : Fin (d-1)} {c : ℕ} (hc : Cut T w F h c) (t : Tag d) :
    (piece w F t).rank * t h ≤ T.card * c := by
  obtain ⟨J,L,R,_,_,_,g,u,v,x,y,hg,hu,hm,eq⟩ := hc
  rw [eq]
  refine (Nat.mul_le_mul_right _ (rank_sum _ _)).trans
    (le_trans ?_ (Nat.mul_le_mul_left T.card hg))
  rw [sum_mul,mul_sum]
  apply sum_le_sum
  intro j _
  by_cases he : g j = t h
  · rw [he]
    exact Nat.mul_le_mul_right _ (rank_split T (u j) (v j) (x j) (y j) (hu j) t)
  have hne (l : L) (r : R) : u j l * v j r ≠ t :=
    fun e => he ((hm j l r).symm.trans (congrFun e h))
  simp [hne]

end FourierEndpoint.WireNetwork.Marked
