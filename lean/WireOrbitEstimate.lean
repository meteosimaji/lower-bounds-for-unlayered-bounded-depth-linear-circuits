import WireOrbitTensor
import WireMarkedMain

open Finset

namespace FourierEndpoint.WireNetwork.OrbitCover

open PartialMatch LocalBlock

variable {G X Y J K : Type} [Group G] [Fintype G] [Fintype X] [Fintype Y]
    [Fintype J] [Field K] [DecidableEq K] {a b m s : ℕ}

theorem power_slots (X : Type) [Fintype X] (ha : Fintype.card X ≤ a) (hm : 0 < m) :
    Fintype.card (Fin m → X) < 2^(a*m+1) := by
  rw [Fintype.card_fun,Fintype.card_fin,pow_succ,pow_mul]
  exact (Nat.pow_lt_pow_left (lt_of_le_of_lt ha Nat.lt_two_pow_self) hm.ne').trans_le
    (Nat.le_mul_of_pos_right _ (by decide))

theorem overhead (a : ℕ) (hm : 0 < m) :
    (2:ℝ) * ↑(a*m+1) ≤ ((m:ℝ)+1)^(a+1) := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h := one_add_mul_le_pow (by linarith : (-2:ℝ) ≤ m) a
  push_cast
  rw [pow_succ,add_comm (m:ℝ)]
  have h' := mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)
  nlinarith [show 0 ≤ (1 + (m:ℝ))^a by positivity]

theorem scaled {P : Matrix X Y K} (filt : K →* K) (U : Orbit G X) (V : Orbit G Y)
    (act : ∀ g x y, P (U.perm g x) (V.perm g y) = P x y)
    (Q : Matrix X J K) (A : Matrix J Y K) (h : ∀ x y, filt ((Q*A) x y) = P x y)
    (hs : Fintype.card X < 2^s) (ht : Fintype.card Y < 2^s) (z : ℝ)
    (bound : ∀ (I : Type) [Fintype I] (L : Matrix X I K) (R : Matrix I Y K) (l u : ℕ),
      (∀ x y, filt ((L*R) x y) = P x y) → (∀ x, nnz (L x) ≤ l) →
      (∀ y, nnz (R.transpose y) ≤ u) → z ≤ ((u:ℝ)*l)^b) :
    z * ((Fintype.card X:ℝ)*Fintype.card Y)^b ≤
      (2*(s:ℝ))^(2*b) *
        ((↑(∑ x, nnz (Q x)):ℝ) * ↑(∑ y, nnz (A.transpose y)))^b := by
  obtain ⟨L,R,eq,hl,hr⟩ := repair_both U V filt P act Q A h hs ht
  let l := (2*s * ∑ x, nnz (Q x)) / Fintype.card X
  let u := (2*s * ∑ y, nnz (A.transpose y)) / Fintype.card Y
  have lx (x : X) : nnz (L x) ≤ l := by
    have : Nonempty X := ⟨x⟩
    exact (Nat.le_div_iff_mul_le Fintype.card_pos).mpr ((Nat.mul_comm ..).le.trans (hl x))
  have uy (y : Y) : nnz (R.transpose y) ≤ u := by
    have : Nonempty Y := ⟨y⟩
    exact (Nat.le_div_iff_mul_le Fintype.card_pos).mpr ((Nat.mul_comm ..).le.trans (hr y))
  have c := bound _ L R l u eq lx uy
  have bl : (Fintype.card X:ℝ)*l ≤ 2*s*↑(∑ x, nnz (Q x)) := by
    exact_mod_cast Nat.mul_div_le (2*s * ∑ x, nnz (Q x)) (Fintype.card X)
  have br : (Fintype.card Y:ℝ)*u ≤ 2*s*↑(∑ y, nnz (A.transpose y)) := by
    exact_mod_cast Nat.mul_div_le (2*s * ∑ y, nnz (A.transpose y)) (Fintype.card Y)
  refine (mul_le_mul_of_nonneg_right c (by positivity)).trans ?_
  rw [pow_mul,← mul_pow,← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  convert mul_le_mul bl br (by positivity) (by positivity) using 1 <;> ring

theorem image_mean {P : Matrix X Y K} (filt : K →* K) (U : Orbit G X) (V : Orbit G Y)
    (act : ∀ g x y, P (U.perm g x) (V.perm g y) = P x y)
    (Q : Matrix X J K) (A : Matrix J Y K) (h : ∀ x y, filt ((Q*A) x y) = P x y)
    (z : ℝ) (bound : ∀ m : ℕ, 0 < m → ∀ (I : Type) [Fintype I]
      (L : Matrix (Fin m → X) I K) (R : Matrix I (Fin m → Y) K) (l u : ℕ),
      (∀ x y, filt ((L*R) x y) = matrixPower m P x y) → (∀ x, nnz (L x) ≤ l) →
      (∀ y, nnz (R.transpose y) ≤ u) → z^m ≤ ((u:ℝ)*l)^b) :
    z * ((Fintype.card X:ℝ)*Fintype.card Y)^b ≤
      ((↑(∑ x, nnz (Q x)):ℝ) * ↑(∑ y, nnz (A.transpose y)))^b := by
  let D := Fintype.card X + Fintype.card Y
  apply Marked.remove_polynomial (by positivity) ((D+1)*(2*b))
  intro m hm
  have hact (g : Fin m → G) (x : Fin m → X) (y : Fin m → Y) :
      matrixPower m P ((action U m).perm g x) ((action V m).perm g y) = matrixPower m P x y := by
    simp only [matrixPower, Matrix.of_apply]
    exact prod_congr rfl fun i _ => act (g i) (x i) (y i)
  have hx := power_slots X (show Fintype.card X ≤ D from Nat.le_add_right ..) hm
  have hy := power_slots Y (show Fintype.card Y ≤ D from Nat.le_add_left ..) hm
  have hs := scaled filt (action U m) (action V m) hact (matrixPower m Q) (matrixPower m A)
    (power_image h m) hx hy _ (bound m hm)
  rw [show (matrixPower m A).transpose = matrixPower m A.transpose by rfl,
    sum_power,sum_power,Fintype.card_fun,Fintype.card_fun,Fintype.card_fin] at hs
  simp only [Nat.cast_pow,← mul_pow] at hs
  rw [mul_pow z,← pow_mul,mul_comm b m,pow_mul]
  refine hs.trans ?_
  rw [pow_mul ((m:ℝ)+1),← pow_mul _ b m,mul_comm b m,pow_mul _ m b]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (overhead D hm) _) ?_
  positivity

theorem mean {P : X → Y → Prop} (U : Orbit G X) (V : Orbit G Y)
    (act : ∀ g x y, P (U.perm g x) (V.perm g y) ↔ P x y)
    (Q : Matrix X J K) (A : Matrix J Y K) (h : ∀ x y, (Q*A) x y ≠ 0 ↔ P x y)
    (z : ℝ) (bound : ∀ m : ℕ, 0 < m → ∀ (I : Type) [Fintype I]
      (L : Matrix (Fin m → X) I K) (R : Matrix I (Fin m → Y) K) (l u : ℕ),
      (∀ x y, (L*R) x y ≠ 0 ↔ allPairs P m x y) → (∀ x, nnz (L x) ≤ l) →
      (∀ y, nnz (R.transpose y) ≤ u) → z^m ≤ ((u:ℝ)*l)^b) :
    z * ((Fintype.card X:ℝ)*Fintype.card Y)^b ≤
      ((↑(∑ x, nnz (Q x)):ℝ) * ↑(∑ y, nnz (A.transpose y)))^b := by
  classical
  let T : Matrix X Y K := Matrix.of fun x y => if P x y then 1 else 0
  have ha (g x y) : T (U.perm g x) (V.perm g y) = T x y := by
    simp only [T,Matrix.of_apply,act]
  have he (x y) : supportHom K ((Q*A) x y) = T x y := by
    change (if (Q*A) x y = 0 then 0 else 1) = _
    simp only [T,Matrix.of_apply,← h x y, Ne,ite_not]
  refine image_mean (supportHom K) U V ha Q A he z ?_
  intro m hm I _ L R l u hr
  refine bound m hm I L R l u ?_
  intro x y
  have eq := hr x y
  have hn : supportHom K ((L*R) x y) ≠ 0 ↔ allPairs P m x y := by
    rw [eq,matrixPower,Matrix.of_apply,prod_ne_zero_iff]
    simp [T, allPairs]
  change (if (L*R) x y = 0 then (0:K) else 1) ≠ 0 ↔ _ at hn
  simpa using hn

end FourierEndpoint.WireNetwork.OrbitCover
