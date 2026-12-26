import WireDense
import OAI.LinearAlgebra.FiniteFourier.CircuitComposition

open Finset OAI.LinearAlgebra.FiniteFourier

namespace FourierEndpoint.WireNetwork

variable {I O V K J : Type} {r : ℕ}

theorem combine_readouts [Semiring K] (p : Program K I r) (s : Finset J)
    (f : J → (I → K) → K) (hf : ∀ j ∈ s, Available p (f j)) :
    ∃ n ≤ r + (s.card - 1), ∃ q : Program K I n,
      (∀ u, Available p u → Available q u) ∧
      Available q (fun x => ∑ j ∈ s, f j x) := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨r, by simp, p, fun _ h => h, .zero, by simp [Readout.eval]⟩
  | @insert j s hj ih =>
    have ha := hf j (mem_insert_self _ _)
    rcases s.eq_empty_or_nonempty with h|h
    · subst s
      exact ⟨r, by simp, p, fun _ h => h, by simpa using ha⟩
    obtain ⟨m,hm,q,keep,hq⟩ := ih (fun i hi => hf i (mem_insert_of_mem hi))
    obtain ⟨n,hn,t,keep',ht⟩ := available_combine q 1 1 (keep _ ha) hq
    refine ⟨n,?_,t,fun u h => keep' u (keep u h),?_⟩
    · rw [card_insert_of_notMem hj]
      have := card_pos.mpr h
      omega
    simpa only [sum_insert hj,one_mul] using ht

theorem scale_readout [Semiring K] {p : Program K I r} {f : (I → K) → K}
    (a : K) (h : Available p f) : Available p (fun x => a * f x) := by
  obtain ⟨z,hz⟩ := h
  cases z with
  | zero => exact ⟨.zero,fun x => by simp [← hz x,Readout.eval]⟩
  | scaled c w => exact ⟨.scaled (a*c) w,fun x => by simp [← hz x,Readout.eval,mul_assoc]⟩

variable [Field K] [DecidableEq K] [Fintype I] [Fintype V]

theorem singleton_readout (p : Program K I r) (f : I → K) (h : nnz f ≤ 1) :
    Available p (fun x => f ⬝ᵥ x) := by
  have e (x : I → K) : ∑ i ∈ nz f, f i * x i = f ⬝ᵥ x :=
    sum_filter_of_ne fun _ _ hi => (ne_zero_and_ne_zero_of_mul hi).1
  rcases (nz f).eq_empty_or_nonempty with hs|hs
  · exact ⟨.zero,fun x => by simp [← e x,hs,Readout.eval]⟩
  have hh := card_pos.mpr hs
  unfold nnz at h
  obtain ⟨i,hi⟩ := card_eq_one.mp (show (nz f).card = 1 by omega)
  exact ⟨.scaled (f i) (.inl i),fun x => by simp [← e x,hi,Readout.eval]⟩

namespace Side

variable (A : Side K I V)

def binaryLoad (v : V) : ℕ :=
  if nnz (A.signal univ v) ≤ 1 then 0 else A.excess v

theorem binary_step (p : Program K I r) (v : V)
    (h : ∀ u ∈ A.parents univ v, Available p (fun x => A.signal univ u ⬝ᵥ x)) :
    ∃ n ≤ r + A.binaryLoad v, ∃ q : Program K I n,
      (∀ f, Available p f → Available q f) ∧
      Available q (fun x => A.signal univ v ⬝ᵥ x) := by
  by_cases hv : nnz (A.signal univ v) ≤ 1
  · exact ⟨r,Nat.le_add_right _ _,p,fun _ he => he,singleton_readout p _ hv⟩
  let s := (nz (A.external v)).disjSum (A.parents univ v)
  let f : I ⊕ V → (I → K) → K := Sum.elim
    (fun i x => A.external v i * x i)
    (fun u x => A.edge v u * (A.signal univ u ⬝ᵥ x))
  have hf : ∀ j ∈ s, Available p (f j) := by
    rintro (i|u) hu
    · exact ⟨.scaled (A.external v i) (.inl i), fun _ => rfl⟩
    exact scale_readout _ (h u (inr_mem_disjSum.mp hu))
  have he : (fun x => ∑ j ∈ s, f j x) = fun x => A.signal univ v ⬝ᵥ x := by
    funext x
    rw [sum_disjSum]
    have ha : ∑ i ∈ nz (A.external v), A.external v i * x i = A.external v ⬝ᵥ x :=
      sum_filter_of_ne fun _ _ hi => (ne_zero_and_ne_zero_of_mul hi).1
    have hb : ∑ u ∈ A.parents univ v, A.edge v u * (A.signal univ u ⬝ᵥ x) =
        ∑ u, A.edge v u * (A.signal univ u ⬝ᵥ x) :=
      sum_filter_of_ne fun _ _ hi => (ne_zero_and_ne_zero_of_mul hi).1
    simp only [f,Sum.elim_inl,Sum.elim_inr,ha,hb]
    simp only [dotProduct,A.signal_eq univ v,add_mul,sum_mul,sum_add_distrib,mul_sum,mul_assoc]
    rw [sum_comm (s:=univ) (t:=univ) (f:=fun u i => A.edge v u * (A.signal univ u i * x i))]
  have hh := combine_readouts p s f hf
  rw [he] at hh
  rw [binaryLoad,ite_eq_right hv]
  simpa only [s,card_disjSum,excess,degree,nnz] using hh

theorem binary_program (W : Finset V)
    (hw : ∀ v ∈ W, ∀ u ∈ A.parents univ v, u ∈ W) :
    ∃ n ≤ ∑ v ∈ W, A.binaryLoad v, ∃ p : Program K I n,
      ∀ v ∈ W, Available p (fun x => A.signal univ v ⬝ᵥ x) := by
  classical
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    rcases W.eq_empty_or_nonempty with h|h
    · subst W
      exact ⟨0,by simp,.nil,by simp⟩
    obtain ⟨v,hv,hm⟩ := exists_max_image W A.level h
    have he (w : V) (hwb : w ∈ W) (u : V) (hu : u ∈ A.parents univ w) : u ∈ W.erase v := by
      have lt := (A.earlier w u (mem_filter.mp hu).2).trans_le (hm w hwb)
      exact mem_erase.mpr ⟨fun e => lt.ne (congrArg A.level e),hw _ hwb _ hu⟩
    obtain ⟨n,hn,p,hp⟩ := ih (W.erase v) (erase_ssubset hv)
      (fun w h => he _ (mem_erase.mp h).2)
    obtain ⟨m,hm,q,keep,hq⟩ := A.binary_step p v (fun u hu => hp _ (he v hv u hu))
    refine ⟨m,?_,q,fun w hw => ?_⟩
    · rw [← sum_erase_add _ _ hv]
      omega
    by_cases h : w = v
    · exact h.symm ▸ hq
    exact keep _ (hp w (mem_erase.mpr ⟨h,hw⟩))

theorem binary_rows [Fintype O] (M : Matrix O I K)
    (h : ∀ o, ∃ v, M o = A.signal univ v) :
    complexity M ≤ ∑ v, A.binaryLoad v := by
  classical
  obtain ⟨n,hn,p,hp⟩ := A.binary_program univ (fun _ _ _ _ => mem_univ _)
  have hr (o : O) : Available p (fun x => M o ⬝ᵥ x) := by
    obtain ⟨v,hv⟩ := h o
    rw [hv]
    exact hp v (mem_univ _)
  choose z hz using hr
  refine (complexity_le_iff M _).mpr ⟨n,hn,⟨p,z⟩,?_⟩
  ext o i
  rw [Circuit.matrix_apply]
  exact (hz o (Pi.single i 1)).trans ((dotProduct_single (M o) 1 i).trans (mul_one _))

end Side

end FourierEndpoint.WireNetwork
