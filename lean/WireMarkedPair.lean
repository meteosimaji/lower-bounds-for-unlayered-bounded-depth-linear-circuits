import WireMarkedTensor

open Finset

namespace FourierEndpoint.WireNetwork.Marked

universe u v w z

variable {K I O : Type} [Field K] [DecidableEq K] [Fintype I] [Fintype O]
    {d : ℕ} {A : Type u} [Fintype A]


variable {I' O' : Type} [Fintype I'] [Fintype O'] {B : Type u} [Fintype B]
    {J J' : Type v} {L L' : Type w} {R R' : Type z}
    [Fintype J] [Fintype L] [Fintype R] [Fintype J'] [Fintype L'] [Fintype R']

private def atomTag (u : J → L → Tag d) (v : J → R → Tag d)
    (a : J × L × R) : Tag d :=
  u a.1 a.2.1 * v a.1 a.2.2

private def atomMatrix (x : J → L → O → K) (y : J → R → I → K)
    (a : J × L × R) : Matrix O I K :=
  Matrix.vecMulVec (x a.1 a.2.1) (y a.1 a.2.2)

omit [DecidableEq K] [Fintype I] [Fintype O] in
private theorem atom_expansion (u : J → L → Tag d) (v : J → R → Tag d)
    (x : J → L → O → K) (y : J → R → I → K) (t : Tag d) :
    piece (atomTag u v) (atomMatrix x y) t =
      ∑ j, ∑ l, ∑ r, if u j l * v j r = t then
        Matrix.vecMulVec (x j l) (y j r) else 0 := by
  simp only [piece,Fintype.sum_prod_type,atomTag,atomMatrix]
  rfl

private def pairVec (x : J → L → O → K) (x' : J' → L' → O' → K)
    (j : J × J') (l : L × L') (o : O × O') : K :=
  x j.1 l.1 o.1 * x' j.2 l.2 o.2

private def pairMarks (u : J → L → Tag d) (u' : J' → L' → Tag d)
    (j : J × J') (l : L × L') : Tag d :=
  u j.1 l.1 * u' j.2 l.2

private def join :
    ((J × L × R) × (J' × L' × R')) ≃ ((J × J') × (L × L') × (R × R')) where
  toFun a := ((a.1.1,a.2.1),(a.1.2.1,a.2.2.1),(a.1.2.2,a.2.2.2))
  invFun a := ((a.1.1,a.2.1.1,a.2.2.1),(a.1.2,a.2.1.2,a.2.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

omit [DecidableEq K] [Fintype I] [Fintype O] [Fintype I'] [Fintype O'] in
private theorem pair_expansion (u : J → L → Tag d) (v : J → R → Tag d)
    (u' : J' → L' → Tag d) (v' : J' → R' → Tag d)
    (x : J → L → O → K) (y : J → R → I → K)
    (x' : J' → L' → O' → K) (y' : J' → R' → I' → K) (t : Tag d) :
    piece (pairTag (atomTag u v) (atomTag u' v'))
      (pairMatrix (atomMatrix x y) (atomMatrix x' y')) t =
    piece (atomTag (pairMarks u u') (pairMarks v v'))
      (atomMatrix (pairVec x x') (pairVec y y')) t := by
  unfold piece
  apply Fintype.sum_equiv join
  rintro ⟨⟨j,l,r⟩,⟨j',l',r'⟩⟩
  have eq : pairTag (atomTag u v) (atomTag u' v') ((j,l,r),(j',l',r')) =
      atomTag (pairMarks u u') (pairMarks v v') (join ((j,l,r),(j',l',r'))) :=
    mul_mul_mul_comm (u j l) (v j r) (u' j' l') (v' j' r')
  rw [eq]
  congr 1
  ext ⟨a,b⟩ ⟨c,e⟩
  exact mul_mul_mul_comm (x j l a) (y j r c) (x' j' l' b) (y' j' r' e)

omit [DecidableEq K] [Fintype I] [Fintype O] [Fintype I'] [Fintype O'] in
theorem Cut.pair {w : A → Tag d} {v : B → Tag d}
    {F : A → Matrix O I K} {G : B → Matrix O' I' K}
    {S T U : Finset (Tag d)} {h : Fin (d-1)} {b c : ℕ}
    (hs : Cut.{u,v,w,z} S w F h b) (ht : Cut.{u,v,w,z} T v G h c)
    (extend : ∀ s ∈ S, ∀ t ∈ T, s*t ∈ U) :
    Cut.{u,v,w,z} U (pairTag w v) (pairMatrix F G) h (b*c) := by
  obtain ⟨J,L,R,_,_,_,g,a,r,x,y,hg,ha,hr,eq⟩ := hs
  obtain ⟨J',L',R',_,_,_,g',a',r',x',y',hg',ha',hr',eq'⟩ := ht
  refine ⟨J × J',L × L',R × R',inferInstance,inferInstance,inferInstance,
    (fun j => g j.1 * g' j.2),pairMarks a a',pairMarks r r',pairVec x x',pairVec y y',?_,?_,?_,?_⟩
  · rw [Fintype.sum_prod_type,← sum_mul_sum]
    exact Nat.mul_le_mul hg hg'
  · rintro ⟨j,j'⟩ ⟨l,l'⟩
    exact extend _ (ha j l) _ (ha' j' l')
  · rintro ⟨j,j'⟩ ⟨l,l'⟩ ⟨s,s'⟩
    simp only [pairMarks,mul_mul_mul_comm (a j l) (a' j' l') (r j s) (r' j' s')]
    exact congrArg₂ (· * ·) (hr j l s) (hr' j' l' s')
  intro t
  rw [← atom_expansion,← pair_expansion]
  apply piece_pair_congr
  · intro k
    rw [eq,atom_expansion]
  intro k
  rw [eq',atom_expansion]

end FourierEndpoint.WireNetwork.Marked
