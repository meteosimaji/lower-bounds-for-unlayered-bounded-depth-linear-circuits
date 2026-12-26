import WireMarkedPair

open Finset

namespace FourierEndpoint.WireNetwork.Marked

universe u v w z

variable {K I O : Type} [Field K] [DecidableEq K] [Fintype I] [Fintype O]
    {d : ℕ} {A : Type u} [Fintype A]


def pool (T : Finset (Tag d)) (n : ℕ) : Finset (Tag d) :=
  univ.image (fun f : T → Fin (n+1) => ∏ t : T, t.val ^ (f t).val)

theorem pool_nonempty (T : Finset (Tag d)) (n : ℕ) :
    (pool T n).Nonempty := by
  refine ⟨_,mem_image.mpr ⟨fun _ => 0,mem_univ _,rfl⟩⟩

theorem pool_card (T : Finset (Tag d)) (n : ℕ) :
    (pool T n).card ≤ (n+1)^T.card := by
  refine card_image_le.trans ?_
  rw [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]

theorem pool_step {T : Finset (Tag d)} {n : ℕ} {a b : Tag d}
    (ha : a ∈ T) (hb : b ∈ pool T n) : a*b ∈ pool T (n+1) := by
  obtain ⟨f,_,rfl⟩ := mem_image.mp hb
  let t₀ : T := ⟨a,ha⟩
  let g (t : T) : Fin (n+1+1) :=
    ⟨(if t = t₀ then 1 else 0) + (f t).val, by have := (f t).isLt; split <;> omega⟩
  refine mem_image.mpr ⟨g,mem_univ _,?_⟩
  have eq (t : T) : t.val ^ (g t).val =
      (if t = t₀ then t.val else 1) * t.val ^ (f t).val := by
    unfold g
    rw [pow_add]
    split <;> simp
  simp_rw [eq]
  rw [prod_mul_distrib,prod_ite_eq',ite_eq_left (mem_univ _)]

theorem pool_one {T : Finset (Tag d)} {a : Tag d} (ha : a ∈ T) : a ∈ pool T 1 := by
  have h : (1 : Tag d) ∈ pool T 0 := by
    refine mem_image.mpr ⟨fun _ => 0,mem_univ _,?_⟩
    simp
  simpa using pool_step ha h

omit [DecidableEq K] [Fintype I] [Fintype O] in
theorem Cut.pool_one {T : Finset (Tag d)} {w : A → Tag d}
    {F : A → Matrix O I K} {h : Fin (d-1)} {c : ℕ} (hc : Cut.{u,v,w,z} T w F h c) :
    Cut.{u,v,w,z} (pool T 1) w F h c := by
  obtain ⟨J,L,R,_,_,_,g,x,y,X,Y,hg,hx,rest⟩ := hc
  exact ⟨J,L,R,inferInstance,inferInstance,inferInstance,g,x,y,X,Y,hg,
    fun j l => Marked.pool_one (hx j l),rest⟩

theorem power_data (p : TensorPrice.{0,0} K ℝ d) {T : Finset (Tag d)}
    {w : A → Tag d} {F : A → Matrix O I K} {b : ℕ} {c : Fin (d-1) → ℕ}
    (hw : ∀ a, w a ∈ T) (pos : ∀ a h, 0 < w a h) (hm : mass w F ≤ b)
    (hc : ∀ h, Cut.{u,v,w,z} T w F h (c h)) (n : ℕ) :
    ∃ (B : Type u) (I' O' : Type) (_ : Fintype B) (_ : Fintype I') (_ : Fintype O')
      (v : B → Tag d) (G : B → Matrix O' I' K),
      p.value (∑ a, F a) ^ (n+1) ≤ p.value (∑ a, G a) ∧
      (∀ a, v a ∈ pool T (n+1)) ∧ (∀ a h, 0 < v a h) ∧
      mass v G ≤ ((b^(n+1) : ℕ) : ℝ) ∧
      ∀ h, Cut.{u,v,w,z} (pool T (n+1)) v G h (c h ^ (n+1)) := by
  induction n with
  | zero =>
    simp only [zero_add,pow_one]
    exact ⟨A,I,O,inferInstance,inferInstance,inferInstance,w,F,le_rfl,
      fun a => pool_one (hw a),pos,hm,fun h => (hc h).pool_one⟩
  | succ n ih =>
    obtain ⟨B,I',O',_,_,_,v,G,hp,hv,hpos,hb,hh⟩ := ih
    refine ⟨A × B,I × I',O × O',inferInstance,inferInstance,inferInstance,
      pairTag w v,pairMatrix F G,?_,?_,?_,?_,?_⟩
    · rw [pow_succ',pair_sum]
      exact (mul_le_mul_of_nonneg_left hp (p.unit.pos _)).trans (p.lower _ _)
    · intro a
      exact pool_step (hw a.1) (hv a.2)
    · intro a h
      exact Nat.mul_pos (pos a.1 h) (hpos a.2 h)
    · rw [pow_succ',Nat.cast_mul]
      exact (mass_pair _ _ _ _).trans (mul_le_mul hm hb (mass_nonneg _ _) (Nat.cast_nonneg _))
    intro h
    rw [pow_succ']
    exact (hc h).pair (hh h) (fun _ ha _ hb => pool_step ha hb)

end FourierEndpoint.WireNetwork.Marked
