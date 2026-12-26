import WireFirstSplit

namespace FourierEndpoint.WireNetwork
open Finset
variable {K I O V : Type*} {d : ℕ}

private theorem sum_omit_subtype {T : Type*} [AddCommMonoid T]
    (p : V → Prop) [DecidablePred p] (U : Finset V) (f : V → T) :
    (∑ v ∈ U.filter p, f v) = ∑ v ∈ U.subtype p, f v.val := by
  apply sum_bij (fun v hv => ⟨v,(mem_filter.mp hv).2⟩)
  · intro v hv
    exact mem_subtype.mpr (mem_filter.mp hv).1
  · intro v hv w hw eq
    exact congrArg Subtype.val eq
  · intro v hv
    refine ⟨v.val, mem_filter.mpr ⟨mem_subtype.mp hv,v.property⟩,?_⟩
    exact Subtype.ext rfl
  · intro v hv
    rfl

namespace Net
variable [CommRing K] (G : Net K I O V d)

abbrev Omit (h : ℕ) := {v : V // G.forward.level v ≠ h}

/-- Remove the missing level from the indexing type and renumber
higher levels, retaining every wire between surviving vertices. -/
def compress (h : ℕ) (hp : 0 < h) (hd : h < d) :
    Net K I O (G.Omit h) (d-1) where
  depth := by omega
  forward := {
    level v := if G.forward.level v.val < h then G.forward.level v.val else G.forward.level v.val - 1
    pos v := by
      have vpos := G.forward.pos v.val
      have vne := v.property
      split <;> omega
    external v i := G.forward.external v.val i
    edge v u := G.forward.edge v.val u.val
    earlier v u he := by
      have earlier := G.forward.earlier v.val u.val he
      have vne := v.property
      have une := u.property
      split_ifs <;> omega
  }
  below v := by
    have vb := G.below v.val
    have vne := v.property
    have vpos := G.forward.pos v.val
    change (if G.forward.level v.val < h then G.forward.level v.val else G.forward.level v.val - 1) < d-1
    split_ifs <;> omega
  sink o v := G.sink o v.val
  direct := G.direct

/-- Compression preserves the source coefficient of each surviving
interior vertex. -/
theorem compress_signal (h : ℕ) (hp : 0 < h) (hd : h < d) (U : Finset V) :
    (G.compress h hp hd).forward.signal (U.subtype fun v => G.forward.level v ≠ h) =
      fun v i => G.forward.signal (U.filter fun u => G.forward.level u ≠ h) v.val i := by
  symm
  apply (G.compress h hp hd).forward.signal_unique
  intro v i
  rw [G.forward.signal_eq]
  change G.forward.external v.val i + _ = G.forward.external v.val i + _
  congr 1
  exact sum_omit_subtype _ U (fun u => G.forward.edge v.val u * G.forward.signal
    (U.filter fun w => G.forward.level w ≠ h) u i)

/-- Compression preserves the transfer including direct wires. -/
theorem compress_transfer (h : ℕ) (hp : 0 < h) (hd : h < d) (U : Finset V) :
    (G.compress h hp hd).transfer (U.subtype fun v => G.forward.level v ≠ h) =
      G.transfer (U.filter fun v => G.forward.level v ≠ h) := by
  ext o i
  simp only [transfer, Matrix.of_apply, compress_signal]
  change G.direct o i + _ = G.direct o i + _
  congr 1
  symm
  exact sum_omit_subtype _ U (fun v => G.sink o v * G.forward.signal
    (U.filter fun w => G.forward.level w ≠ h) v i)

variable [DecidableEq K] [Fintype I] [Fintype O]

omit [Fintype O] in
theorem compress_degree (h : ℕ) (hp : 0 < h) (hd : h < d) (U : Finset V)
    (v : G.Omit h) :
    (G.compress h hp hd).forward.degree (U.subtype fun w => G.forward.level w ≠ h) v =
      G.forward.degree (U.filter fun w => G.forward.level w ≠ h) v.val := by
  unfold Side.degree
  change nnz (G.forward.external v.val) + _ = nnz (G.forward.external v.val) + _
  congr 1
  unfold Side.parents
  symm
  apply card_bij (fun w hw => ⟨w,(mem_filter.mp (mem_filter.mp hw).1).2⟩)
  · intro w hw
    have hw' := mem_filter.mp hw
    exact mem_filter.mpr ⟨mem_subtype.mpr (mem_filter.mp hw'.1).1,hw'.2⟩
  · intro w hw x hx eq
    exact congrArg Subtype.val eq
  · intro w hw
    have hw' := mem_filter.mp hw
    refine ⟨w.val, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_subtype.mp hw'.1,w.property⟩,
      hw'.2⟩,Subtype.ext rfl⟩

theorem compress_inside (h : ℕ) (hp : 0 < h) (hd : h < d) (U : Finset V) :
    (G.compress h hp hd).inside (U.subtype fun v => G.forward.level v ≠ h) =
      G.inside (U.filter fun v => G.forward.level v ≠ h) := by
  unfold inside
  simp_rw [G.compress_degree h hp hd U]
  change (∑ v ∈ U.subtype (fun v => G.forward.level v ≠ h),
    (G.forward.degree (U.filter fun w => G.forward.level w ≠ h) v.val +
      nnz (G.backward.external v.val))) = _
  symm
  exact sum_omit_subtype _ U _

theorem compress_wires (h : ℕ) (hp : 0 < h) (hd : h < d) (U : Finset V) :
    (G.compress h hp hd).wires (U.subtype fun v => G.forward.level v ≠ h) =
      G.wires (U.filter fun v => G.forward.level v ≠ h) := by
  unfold wires
  rw [G.compress_inside h hp hd U]
  rfl

omit [DecidableEq K] [Fintype I] [Fintype O] in
theorem first_crossing_edge (k : ℕ) (v u : V)
    (hu : G.forward.level u < k+1) (hv : k+1 < G.forward.level v) :
    (G.requireThrough k).forward.edge v u =
      if G.forward.level u = k then G.forward.edge v u else 0 := by
  rw [G.requireThrough_edge]
  by_cases he : G.forward.level u = k
  · rw [ite_eq_left he,ite_eq_left (by omega)]
  · rw [ite_eq_right he,ite_eq_right (by omega)]

omit [DecidableEq K] [Fintype I] [Fintype O] in
theorem first_crossing_external (k : ℕ) (v : V) (i : I) (hv : k+1 < G.forward.level v) :
    (G.requireThrough k).forward.external v i =
      if k=0 then G.forward.external v i else 0 := by
  rw [G.requireThrough_external]
  by_cases he : k=0
  · simp [he]
  · simp [he,show G.forward.level v ≠ 1 by omega]

omit [DecidableEq K] [Fintype I] [Fintype O] in
theorem first_crossing_sink (k : ℕ) (o : O) (v : V) (hv : G.forward.level v < k+1) :
    (G.requireThrough k).sink o v =
      if G.forward.level v=k then G.sink o v else 0 := by
  rw [G.requireThrough_sink]
  by_cases he : G.forward.level v=k
  · simp [he]
  · rw [ite_eq_right he,ite_eq_right (by omega)]

end Net
end FourierEndpoint.WireNetwork
