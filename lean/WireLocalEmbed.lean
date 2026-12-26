import WireLocalBlock

open Finset

namespace FourierEndpoint.WireNetwork.LocalBlock

open PartialMatch

variable {n i j r s a : ℕ} {X Y : Type}

def Orthogonal (x y : Bits a) : Prop := ∀ t, y t = 0 ∨ x t = 0

def ContainsCube (a : ℕ) (P : X → Y → Prop) : Prop :=
  ∃ (f : Bits a ↪ X) (g : Bits a ↪ Y), ∀ x y, P (f x) (g y) ↔ Orthogonal x y

private theorem bits_ext {x y : Bits a} (h : ∀ i, x i = 0 ↔ y i = 0) : x = y := by
  funext i
  exact (show ∀ u v : ZMod 2, (u = 0 ↔ v = 0) → u = v by decide) _ _ (h i)

theorem contains_of_maps (P : X → Y → Prop) (f : Bits a → X) (g : Bits a → Y)
    (hc : ∀ x y, P (f x) (g y) ↔ Orthogonal x y) : ContainsCube a P := by
  let test (t : Fin a) : Bits a := fun j => if j = t then 1 else 0
  have hl (x : Bits a) (t : Fin a) : Orthogonal x (test t) ↔ x t = 0 := by
    constructor
    · exact fun h => (h t).resolve_left (by simp [test])
    · intro h j
      by_cases eq : j = t
      · exact Or.inr (eq.symm ▸ h)
      exact Or.inl (ite_eq_right eq)
  have hr (x : Bits a) (t : Fin a) : Orthogonal (test t) x ↔ x t = 0 := by
    simpa only [Orthogonal,or_comm] using hl x t
  refine ⟨⟨f,?_⟩,⟨g,?_⟩,hc⟩
  · intro x y h
    apply bits_ext
    intro t
    rw [← hl _ t, ← hl y t, ← hc, ← hc, h]
  · intro x y h
    apply bits_ext
    intro t
    rw [← hr _ t, ← hr y t, ← hc, ← hc, h]

theorem match_cube (hs : a + s ≤ i) (hr : a + r + i ≤ n) (hk : a ≤ r+s) :
    ContainsCube a (Agrees (n:=n) (i:=i) (r:=r) (s:=s)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin a) ≤ Fintype.card (Anchors r s) by simpa [Anchors] using hk)
  let u := i-s-a
  let v := n-i-r-a
  have hcard : Fintype.card (Slots a r s u v) = Fintype.card (Fin n) := by
    simp only [Slots,Anchors,Fintype.card_sum,Fintype.card_fin]
    unfold u v
    omega
  let f := Fintype.equivOfCardEq hcard
  have hi : s+a+u = i := by unfold u; omega
  exact contains_of_maps Agrees (point f hi) (query e f) (agrees_point e f hi)

def Avoids (x : Slice n i) (y : Slice n j) : Prop := Disjoint x.val y.val

theorem disjoint_cube (hi : a ≤ i) (hj : a ≤ j) (hs : a + i + j ≤ n) :
    ContainsCube a (Avoids (n:=n) (i:=i) (j:=j)) := by
  obtain ⟨f,g,h⟩ := match_cube (i:=i) (s:=0) (r:=j) (n:=n) (a:=a)
    (by omega) (by omega) (by omega)
  apply contains_of_maps Avoids f (fun y => (g y).val.1)
  intro x y
  have he : (g y).val.2.val = ∅ := card_eq_zero.mp (g y).val.2.property
  rw [← h,Agrees,he]
  simp [Avoids]

def matchSize (n i r s : ℕ) : ℕ := min (min (i-s) (n-i-r)) (r+s)

def disjointSize (n i j : ℕ) : ℕ := min (min i j) (n-i-j)

theorem match_local (hs : s ≤ i) (hr : r+i ≤ n) :
    ContainsCube (matchSize n i r s) (Agrees (n:=n) (i:=i) (r:=r) (s:=s)) := by
  unfold matchSize
  apply match_cube <;> omega

theorem disjoint_local (hs : i+j ≤ n) :
    ContainsCube (disjointSize n i j) (Avoids (n:=n) (i:=i) (j:=j)) := by
  unfold disjointSize
  apply disjoint_cube <;> omega

end FourierEndpoint.WireNetwork.LocalBlock
