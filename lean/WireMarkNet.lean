import WireTagMass
import WireCoefficients

open Finset

namespace FourierEndpoint.WireNetwork.Net

open Marked

variable {K I O V : Type} {d : ℕ} [Field K]
    (G : Net K I O V d)

def tagIndex (v : V) : Fin (d-1) :=
  ⟨G.forward.level v - 1, by
    have := G.forward.pos v
    have := G.below v
    omega⟩

theorem tagIndex_lt {v u : V} (he : G.forward.edge v u ≠ 0) :
    G.tagIndex u < G.tagIndex v := by
  have := G.forward.earlier v u he
  have := G.forward.pos u
  change G.forward.level u - 1 < G.forward.level v - 1
  omega

variable [DecidableEq K] [Fintype O]

def outTag (U : Finset V) (v : V) : Tag d :=
  Pi.mulSingle (G.tagIndex v) (G.backward.degree U v)

theorem outTag_at (U : Finset V) (v : V) :
    G.outTag U v (G.tagIndex v) = G.backward.degree U v := by
  simp [outTag]

theorem outTag_other (U : Finset V) (v : V) {h : Fin (d-1)}
    (he : h ≠ G.tagIndex v) : G.outTag U v h = 1 := by
  simp [outTag,he]

theorem outTag_pos {U : Finset V} {v : V} (p : 0 < G.backward.degree U v) :
    ∀ h, 0 < G.outTag U v h := by
  intro h
  by_cases e : h = G.tagIndex v
  · rwa [e,outTag_at]
  · rw [outTag_other _ _ _ e]; exact Nat.one_pos

theorem reciprocal_outTag (U : Finset V) (v : V) :
    reciprocal (G.outTag U v) = (G.backward.degree U v : ℝ)⁻¹ := by
  rw [reciprocal,prod_eq_single (G.tagIndex v),outTag_at]
  · intro h _ he
    rw [outTag_other _ _ _ he,Nat.cast_one]
  · simp

theorem sink_degree_pos (U : Finset V) {v : V} {o : O} (e : G.sink o v ≠ 0) :
    0 < G.backward.degree U v := by
  have h : o ∈ nz (G.backward.external v) := (mem_nz _ _).mpr e
  exact lt_of_lt_of_le (card_pos.mpr ⟨o,h⟩) (Nat.le_add_right _ _)

theorem edge_degree_pos {U : Finset V} {v w : V} (hw : w ∈ U)
    (e : G.forward.edge w v ≠ 0) : 0 < G.backward.degree U v := by
  have h : w ∈ G.backward.parents U v := mem_filter.mpr ⟨hw,e⟩
  exact lt_of_lt_of_le (card_pos.mpr ⟨w,h⟩) (Nat.le_add_left _ _)

noncomputable def withTags (U : Finset V) : Net (MonoidAlgebra K (Tag d)) I O V d where
  depth := G.depth
  forward := {
    level := G.forward.level
    pos := G.forward.pos
    external v i := MonoidAlgebra.single 1 (G.forward.external v i)
    edge v u := MonoidAlgebra.single (G.outTag U u) (G.forward.edge v u)
    earlier v u h := G.forward.earlier v u (fun e => h (by rw [e,MonoidAlgebra.single_zero]))
  }
  below := G.below
  sink o v := MonoidAlgebra.single (G.outTag U v) (G.sink o v)
  direct o i := MonoidAlgebra.single 1 (G.direct o i)

theorem withTags_signal (U W : Finset V) :
    (fun v i => augment K d ((G.withTags U).forward.signal W v i)) =
      G.forward.signal W := by
  apply G.forward.signal_unique
  intro v i
  rw [Side.signal_eq]
  simp only [map_add,map_sum,map_mul,withTags,augment_single]

theorem withTags_transfer (U W : Finset V) :
    ((G.withTags U).transfer W).map (augment K d) = G.transfer W := by
  ext o i
  rw [Matrix.map_apply,transfer,transfer,Matrix.of_apply,Matrix.of_apply,map_add,map_sum]
  apply congrArg₂ (· + ·) (augment_single _ _)
  apply sum_congr rfl
  intro v _
  rw [map_mul]
  exact congrArg₂ (· * ·) (augment_single _ _) (congrFun (congrFun (G.withTags_signal U W) v) i)

end FourierEndpoint.WireNetwork.Net
