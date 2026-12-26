import WireMarkNet

open Finset

namespace FourierEndpoint.WireNetwork.Net

open Marked

variable {K I O V : Type} {d : ℕ} [Field K] [DecidableEq K] [Fintype O]
    (G : Net K I O V d)

theorem forward_tag (U W : Finset V) (v : V) (i : I) {t : Tag d}
    (ht : t ∈ ((G.withTags U).forward.signal W v i).coeff.support)
    (h : Fin (d-1)) (hs : ∀ u ∈ W, G.tagIndex u < G.tagIndex v → h ≠ G.tagIndex u) :
    t h = 1 := by
  induction hn : G.forward.level v using Nat.strong_induction_on generalizing v t with
  | h n ih =>
    rw [Side.signal_eq] at ht
    rcases tag_add ht with a | a
    · have e : t = 1 := (tag_single a).1
      rw [e]; rfl
    obtain ⟨u,hu,he⟩ := tag_sum a
    obtain ⟨ne,q,hq,rfl⟩ := tag_shift he
    have lt := G.tagIndex_lt ne
    have z := ih (G.forward.level u) (by rw [← hn]; exact G.forward.earlier v u ne) u hq
      (fun w hw l => hs w hw (l.trans lt)) rfl
    rw [Pi.mul_apply,G.outTag_other U u (hs u hu lt),z,one_mul]

theorem backward_tag (U W : Finset V) (v : V) (o : O) {t : Tag d}
    (ht : t ∈ ((G.withTags U).backward.signal W v o).coeff.support)
    (h : Fin (d-1)) (hs : ∀ u ∈ W, G.tagIndex v < G.tagIndex u → h ≠ G.tagIndex u) :
    t h = G.outTag U v h := by
  induction hn : G.backward.level v using Nat.strong_induction_on generalizing v t with
  | h n ih =>
    rw [Side.signal_eq] at ht
    rcases tag_add ht with a | a
    · have e : t = G.outTag U v := (tag_single a).1
      rw [e]
    obtain ⟨u,hu,he⟩ := tag_sum a
    obtain ⟨ne,q,hq,rfl⟩ := tag_shift he
    have lt := G.tagIndex_lt ne
    have z := ih (G.backward.level u) (by rw [← hn]; exact G.backward.earlier v u ne) u hq
      (fun w hw l => hs w hw (lt.trans l)) rfl
    rw [Pi.mul_apply,z,G.outTag_other U u (hs u hu lt),mul_one]

theorem transfer_tag (U W : Finset V) (o : O) (i : I) {t : Tag d}
    (ht : t ∈ ((G.withTags U).transfer W o i).coeff.support)
    (h : Fin (d-1)) (hs : ∀ u ∈ W, h ≠ G.tagIndex u) : t h = 1 := by
  rw [transfer, Matrix.of_apply] at ht
  rcases tag_add ht with a | a
  · have e : t = 1 := (tag_single a).1
    rw [e]; rfl
  obtain ⟨v,hv,he⟩ := tag_sum a
  obtain ⟨_,q,hq,rfl⟩ := tag_shift he
  rw [Pi.mul_apply,G.outTag_other U v (hs v hv),
    G.forward_tag U W v i hq h (fun u hu _ => hs u hu),one_mul]

theorem backward_tag_pos (U : Finset V) (v : V) (o : O) {t : Tag d}
    (ht : t ∈ ((G.withTags U).backward.signal U v o).coeff.support) :
    ∀ h, 0 < t h := by
  induction hn : G.backward.level v using Nat.strong_induction_on generalizing v t with
  | h n ih =>
    rw [Side.signal_eq] at ht
    rcases tag_add ht with a | a
    · obtain ⟨e,ne⟩ := tag_single a
      rw [e]
      exact G.outTag_pos (G.sink_degree_pos U ne)
    obtain ⟨u,hu,he⟩ := tag_sum a
    obtain ⟨ne,q,hq,rfl⟩ := tag_shift he
    have z := ih (G.backward.level u) (by rw [← hn]; exact G.backward.earlier v u ne) u hq rfl
    exact fun h => Nat.mul_pos (G.outTag_pos (G.edge_degree_pos hu ne) h) (z h)

theorem transfer_tag_pos [Fintype I] (U : Finset V) (t : ↥(tags ((G.withTags U).transfer U))) :
    ∀ h, 0 < t.val h := by
  obtain ⟨o,i,ht⟩ := (mem_tags _ _).mp t.property
  rw [transfer_eq_backward] at ht
  rcases tag_add (Finsupp.mem_support_iff.mpr ht) with a | a
  · have e : t.val = 1 := (tag_single a).1
    rw [e]; exact fun _ => Nat.one_pos
  obtain ⟨v,_,he⟩ := tag_sum a
  rw [mul_comm] at he
  obtain ⟨_,q,hq,e⟩ := tag_shift he
  rw [← e,one_mul]
  exact G.backward_tag_pos U v o hq

end FourierEndpoint.WireNetwork.Net
