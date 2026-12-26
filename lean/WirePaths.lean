import WireDAG

open Finset

namespace FourierEndpoint.WireNetwork.Unleveled

variable {K I O V : Type*} {d : ℕ} [CommRing K] (G : Unleveled K I O V)

def pathProduct : (k : ℕ) → (Fin k → V) → V → I → K
  | 0, _, v, i => G.external v i
  | k+1, p, v, i => G.edge v (p 0) * pathProduct k (Fin.tail p) (p 0) i

theorem walk_of_product {k : ℕ} (p : Fin k → V) (v : V) (i : I)
    (ne : G.pathProduct k p v i ≠ 0) : G.Walk v (k+1) := by
  induction k generalizing v with
  | zero => exact .input v i ne
  | succ k ih =>
    rw [pathProduct] at ne
    exact .step (ih (Fin.tail p) (p 0) (fun h => ne (by rw [h,mul_zero])))
      (fun h => ne (by rw [h,zero_mul]))

variable [Fintype V]

def gatePaths (k : ℕ) (v : V) (i : I) : K :=
  ∑ p : Fin k → V, G.pathProduct k p v i

def pathMatrix (d : ℕ) : Matrix O I K :=
  Matrix.of fun o i => G.direct o i +
    ∑ v, G.sink o v * ∑ k ∈ range (d-1), G.gatePaths k v i

theorem gatePaths_zero (v : V) (i : I) : G.gatePaths 0 v i = G.external v i := by
  rw [gatePaths,Fintype.sum_unique,pathProduct]

theorem gatePaths_step (k : ℕ) (v : V) (i : I) :
    G.gatePaths (k+1) v i = ∑ u, G.edge v u * G.gatePaths k u i := by
  let e := Fin.consEquiv (n:=k) (fun _ => V)
  simp only [gatePaths,mul_sum]
  symm
  rw [← Fintype.sum_prod_type']
  apply Fintype.sum_equiv e
  intro x
  rw [pathProduct]
  simp [e,Fin.consEquiv]

theorem walk_of_gatePaths {k : ℕ} {v : V} {i : I} (ne : G.gatePaths k v i ≠ 0) :
    G.Walk v (k+1) := by
  obtain ⟨p,_,h⟩ := exists_ne_zero_of_sum_ne_zero ne
  exact G.walk_of_product p v i h

theorem computes_paths (h : G.DepthAtMost d) : G.Computes (G.pathMatrix d) := by
  let f (v : V) (i : I) := ∑ k ∈ range d, G.gatePaths k v i
  refine ⟨f,?_,?_⟩
  · intro v i
    have last : G.gatePaths d v i = 0 := by
      by_contra ne
      exact (Nat.not_succ_le_self d) (h.inner _ _ (G.walk_of_gatePaths ne))
    have top : f v i = ∑ k ∈ range (d+1), G.gatePaths k v i := by
      rw [sum_range_succ,last,add_zero]
    rw [top,sum_range_succ',G.gatePaths_zero,add_comm]
    apply congrArg (_ + ·)
    simp only [G.gatePaths_step,f,mul_sum]
    rw [sum_comm]
  · intro o i
    have hd := h.pos
    rw [pathMatrix, Matrix.of_apply]
    apply congrArg (_ + ·)
    apply sum_congr rfl
    intro v _
    have e : G.sink o v * G.gatePaths (d-1) v i = 0 := by
      by_cases he : G.sink o v = 0
      · rw [he,zero_mul]
      have z : G.gatePaths (d-1) v i = 0 := by
        by_contra ne
        have := h.last o v _ he (G.walk_of_gatePaths ne)
        omega
      rw [z,mul_zero]
    have split : f v i = (∑ k ∈ range (d-1), G.gatePaths k v i) + G.gatePaths (d-1) v i := by
      rw [← sum_range_succ, Nat.sub_add_cancel hd]
    rw [split,mul_add,e,add_zero]

theorem normalize_paths (h : G.DepthAtMost d) :
    (G.normalize h).transfer univ = G.pathMatrix d :=
  G.normalize_transfer h (G.computes_paths h)

theorem computes_iff_paths (h : G.DepthAtMost d) (M : Matrix O I K) :
    G.Computes M ↔ M = G.pathMatrix d := by
  constructor
  · intro hm
    exact (G.normalize_transfer h hm).symm.trans (G.normalize_paths h)
  · rintro rfl
    exact G.computes_paths h

end FourierEndpoint.WireNetwork.Unleveled

namespace FourierEndpoint.WireNetwork.Net

variable {K I O V : Type*} {d : ℕ} [CommRing K] (C : Net K I O V d)

def forgetLevels : Unleveled K I O V :=
  ⟨C.forward.external, C.forward.edge, C.sink, C.direct⟩

theorem walk_le_level {v : V} {k : ℕ} (hw : C.forgetLevels.Walk v k) :
    k ≤ C.forward.level v := by
  induction hw with
  | start v => exact Nat.zero_le _
  | input v i _ => exact C.forward.pos v
  | step _ h ih => exact Nat.lt_of_le_of_lt ih (C.forward.earlier _ _ h)

theorem forgetLevels_depth : C.forgetLevels.DepthAtMost d :=
  ⟨C.depth,fun v _ hw => (C.walk_le_level hw).trans (C.below v).le,
    fun _ v _ _ hw => lt_of_le_of_lt (C.walk_le_level hw) (C.below v)⟩

variable [Fintype V]

theorem forgetLevels_computes : C.forgetLevels.Computes (C.transfer univ) :=
  ⟨C.forward.signal univ,C.forward.signal_eq univ,fun _ _ => rfl⟩

theorem transfer_eq_paths : C.transfer univ = C.forgetLevels.pathMatrix d :=
  (C.forgetLevels.computes_iff_paths C.forgetLevels_depth _).mp C.forgetLevels_computes

theorem wires_eq_forgetLevels [DecidableEq K] [Fintype I] [Fintype O] :
    C.wires univ = C.forgetLevels.wires := rfl

end FourierEndpoint.WireNetwork.Net
