import WireDenseModel

open Finset

namespace FourierEndpoint.WireNetwork.Dense

open scoped Classical

variable {K I O : Type} {r d : ℕ} [Field K]

noncomputable def starNet (hd : 2 ≤ d) (z : K)
    (a : Option (Fin r) ↪ O) (b : Option (Fin r) ↪ I) : Net K I O Unit d where
  depth := by omega
  forward := {
    level _ := 1
    pos _ := by omega
    external _ _ := 1
    edge _ _ := 0
    earlier _ _ h := False.elim (h rfl)
  }
  below _ := hd
  direct o i := spike z (label a o) (label b i)
  sink _ _ := 1

def completeNet (hd : 0 < d) (M : Matrix O I K) : Net K I O Empty d where
  depth := hd
  forward := ⟨fun v => v.elim, fun v => v.elim, fun v => v.elim,
    fun v => v.elim, fun v => v.elim⟩
  below v := v.elim
  direct := M
  sink := 0

theorem star_transfer (hd : 2 ≤ d) (z : K)
    (a : Option (Fin r) ↪ O) (b : Option (Fin r) ↪ I) :
    (starNet hd z a b).transfer univ = model z a b := by
  ext o i
  have eq : (starNet hd z a b).forward.signal univ () i = 1 := by
    rw [Side.signal_eq]
    simp [starNet]
  rw [Net.transfer,Matrix.of_apply,Fintype.sum_unique]
  change spike z (label a o) (label b i) + 1 * (starNet hd z a b).forward.signal univ () i = _
  rw [eq,one_mul]
  rfl

theorem complete_transfer (hd : 0 < d) (M : Matrix O I K) :
    (completeNet hd M).transfer univ = M := by
  rw [univ_eq_empty,Net.transfer_empty]
  rfl

variable [Fintype I] [Fintype O] [DecidableEq K]

theorem complete_wires (hd : 0 < d) {M : Matrix O I K} (hf : ∀ o i, M o i ≠ 0) :
    (completeNet hd M).wires univ = Fintype.card I * Fintype.card O := by
  simp [Net.wires,Net.bypass,Net.inside,completeNet,nnz,nz,hf,mul_comm]

theorem star_bypass (hd : 2 ≤ d) (z : K) (hz : z ≠ 0)
    (a : Option (Fin r) ↪ O) (b : Option (Fin r) ↪ I) :
    (starNet hd z a b).bypass = r := by
  let f : Fin r → O := fun j => a (some j)
  have hf : Function.Injective f := a.injective.comp (Option.some_injective _)
  have he : (∑ _ : Fin r, 1) = ∑ o, nnz ((starNet hd z a b).direct o) := by
    apply Fintype.sum_of_injective f hf
    · intro o ho
      have hn (j : Fin r) : a (some j) ≠ o := fun h => ho ⟨j,h⟩
      simp [starNet,nnz,nz,spike,label_some,hn]
    · intro j
      have hs : nz ((starNet hd z a b).direct (f j)) = {b (some j)} := by
        ext i
        simp [mem_nz,starNet,spike,f,label_some,hz,eq_comm]
      rw [nnz,hs,card_singleton]
  simpa [Net.bypass] using he.symm

theorem star_wires (hd : 2 ≤ d) (z : K) (hz : z ≠ 0)
    (a : Option (Fin r) ↪ O) (b : Option (Fin r) ↪ I) :
    (starNet hd z a b).wires univ = Fintype.card I + Fintype.card O + r := by
  rw [Net.wires,star_bypass hd z hz]
  simp [Net.inside,Side.degree,Side.parents,nnz,nz,Net.backward,starNet,add_comm]

def costs (K I O : Type) [Field K] [DecidableEq K] [Fintype I] [Fintype O]
    (d r : ℕ) : Set ℕ :=
  {s | ∃ (V : Type) (_ : Fintype V) (G : Unleveled K I O V) (M : Matrix O I K),
    G.DepthAtMost d ∧ G.Computes M ∧ (∀ o i, M o i ≠ 0) ∧ M.rank = r ∧ G.wires = s}

theorem mem_costs {V : Type} [Fintype V] (C : Net K I O V d)
    {M : Matrix O I K} (ht : C.transfer univ = M)
    (hf : ∀ o i, M o i ≠ 0) (hm : M.rank = r) :
    C.wires univ ∈ costs K I O d r := by
  subst M
  exact ⟨V,inferInstance,C.forgetLevels,_,C.forgetLevels_depth,C.forgetLevels_computes,
    hf,hm,C.wires_eq_forgetLevels.symm⟩

theorem attains (K I O : Type) [Field K] [DecidableEq K] [Fintype I] [Fintype O]
    (hd : 2 ≤ d) (hr : r+1 ≤ min (Fintype.card I) (Fintype.card O))
    (hK : r = 0 ∨ ∃ z : K, z ≠ 0 ∧ z + 1 ≠ 0) :
    min (Fintype.card I * Fintype.card O) (Fintype.card I + Fintype.card O + r)
      ∈ costs K I O d (r+1) := by
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Option (Fin r)) ≤ Fintype.card O by simpa using (le_min_iff.mp hr).2)
  obtain ⟨b⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Option (Fin r)) ≤ Fintype.card I by simpa using (le_min_iff.mp hr).1)
  obtain ⟨z,hz,hf⟩ : ∃ z : K, z ≠ 0 ∧ ∀ o i, model z a b o i ≠ 0 := by
    rcases hK with he | ⟨z,hz,hp⟩
    · subst r
      exact ⟨1,one_ne_zero,by simp [model,core,spike]⟩
    · exact ⟨z,hz,model_dense z a b hp⟩
  have hm := model_rank z a b hz
  have p := mem_costs (completeNet (by omega : 0 < d) _) (complete_transfer _ _) hf hm
  have q := mem_costs (starNet hd z a b) (star_transfer hd z a b) hf hm
  rw [complete_wires _ hf] at p
  rw [star_wires hd z hz] at q
  rcases le_total (Fintype.card I * Fintype.card O)
      (Fintype.card I + Fintype.card O + r) with h|h
  · rwa [min_eq_left h]
  · rwa [min_eq_right h]

theorem minimum (K I O : Type) [Field K] [DecidableEq K] [Fintype I] [Fintype O]
    (hd : 2 ≤ d) (hr : 1 ≤ r) (hb : r ≤ min (Fintype.card I) (Fintype.card O))
    (hK : r = 1 ∨ ∃ z : K, z ≠ 0 ∧ z + 1 ≠ 0) :
    IsLeast (costs K I O d r)
      (min (Fintype.card I * Fintype.card O) (Fintype.card I + Fintype.card O + r - 1)) := by
  constructor
  · obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
    rw [Nat.succ_eq_add_one,← Nat.add_assoc,Nat.add_sub_cancel]
    apply attains K I O hd hb
    simpa using hK
  · rintro _ ⟨V,_,G,M,h,hm,hf,rfl,rfl⟩
    have : Nonempty O := Fintype.card_pos_iff.mp (by omega)
    exact G.dense_lower h hm (by omega) hf

end FourierEndpoint.WireNetwork.Dense
