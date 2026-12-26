import WireOrbitCover

open Finset

namespace FourierEndpoint.WireNetwork.OrbitCover

open PartialMatch LocalBlock

variable {G X Y J K : Type} [Group G] [Fintype G] [Fintype X] [Fintype Y]
    [Fintype J] [Field K] [DecidableEq K] {a : ℕ}

def action (U : Orbit G X) (m : ℕ) : Orbit (Fin m → G) (Fin m → X) where
  perm p := Equiv.piCongrRight (fun i => U.perm (p i))
  comp p q x := by
    funext i
    exact U.comp (p i) (q i) (x i)
  moves x y := by
    choose g hg using fun i => U.moves (x i) (y i)
    exact ⟨g,funext hg⟩

def allPairs (P : X → Y → Prop) (m : ℕ) (x : Fin m → X) (y : Fin m → Y) : Prop :=
  ∀ i, P (x i) (y i)

omit [Fintype X] [Fintype Y] in
theorem copies_cube {P : X → Y → Prop} (ha : ContainsCube a P) (m : ℕ) :
    ContainsCube (a*m) (allPairs P m) := by
  obtain ⟨f,g,h⟩ := ha
  let e := finProdFinEquiv (m:=a) (n:=m)
  let b (x : Bits (a*m)) (i : Fin m) : Bits a := fun j => x (e (j,i))
  apply contains_of_maps _ (fun x i => f (b x i)) (fun y i => g (b y i))
  intro x y
  constructor
  · intro hp t
    obtain ⟨⟨j,i⟩,rfl⟩ := e.surjective t
    exact (h _ _).mp (hp i) j
  · intro he i
    exact (h _ _).mpr (fun j => he _)

def matrixPower (m : ℕ) (Q : Matrix X J K) : Matrix (Fin m → X) (Fin m → J) K :=
  Matrix.of fun x j => ∏ i, Q (x i) (j i)

omit [Fintype X] [Fintype Y] [DecidableEq K] in
theorem matrixPower_mul (m : ℕ) (Q : Matrix X J K) (A : Matrix J Y K) :
    matrixPower m Q * matrixPower m A = matrixPower m (Q*A) := by
  ext x y
  simp only [Matrix.mul_apply,matrixPower,Matrix.of_apply]
  rw [Fintype.prod_sum (κ:=fun _ : Fin m => J)]
  simp only [prod_mul_distrib]

omit [Fintype X] [Fintype Y] [DecidableEq K] in
theorem power_image {P : Matrix X Y K} {filt : K →* K} {Q : Matrix X J K} {A : Matrix J Y K}
    (h : ∀ x y, filt ((Q*A) x y) = P x y) (m : ℕ) (x : Fin m → X) (y : Fin m → Y) :
    filt ((matrixPower m Q * matrixPower m A) x y) = matrixPower m P x y := by
  rw [matrixPower_mul]
  simp only [matrixPower,Matrix.of_apply,map_prod,h]

def supportHom (K : Type) [Field K] [DecidableEq K] : K →* K where
  toFun x := if x = 0 then 0 else 1
  map_one' := by simp
  map_mul' x y := by
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy]
    simp [hx,hy]

omit [Fintype X] [Fintype Y] [DecidableEq K] in
theorem power_pair {P : X → Y → Prop} {Q : Matrix X J K} {A : Matrix J Y K}
    (h : ∀ x y, (Q*A) x y ≠ 0 ↔ P x y) (m : ℕ) (x : Fin m → X) (y : Fin m → Y) :
    (matrixPower m Q * matrixPower m A) x y ≠ 0 ↔ allPairs P m x y := by
  rw [matrixPower_mul,matrixPower,Matrix.of_apply,prod_ne_zero_iff]
  simp only [mem_univ,forall_const,h,allPairs]

theorem sum_power (Q : Matrix X J K) (m : ℕ) :
    ∑ x, nnz (matrixPower m Q x) = (∑ x, nnz (Q x))^m := by
  have e (x : Fin m → X) : nnz (matrixPower m Q x) = ∏ i, nnz (Q (x i)) := by
    simp only [nnz,nz,card_filter]
    rw [Fintype.prod_sum (κ:=fun _ : Fin m => J)]
    apply sum_congr rfl
    intro f _
    rw [matrixPower,Matrix.of_apply]
    by_cases h : ∀ i, Q (x i) (f i) ≠ 0
    · simp [prod_ne_zero_iff,h]
    · push Not at h
      obtain ⟨i,hi⟩ := h
      rw [prod_eq_zero (mem_univ i) hi,prod_eq_zero (mem_univ i) (by simp [hi])]
      simp
  simp_rw [e]
  rw [← Fintype.prod_sum (κ:=fun _ : Fin m => X) (fun _ x => nnz (Q x)),
    prod_const,card_univ,Fintype.card_fin]

end FourierEndpoint.WireNetwork.OrbitCover
