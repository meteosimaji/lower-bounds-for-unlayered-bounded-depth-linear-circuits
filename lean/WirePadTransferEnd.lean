import WirePadRelaySum

namespace FourierEndpoint.WireNetwork
open Finset
namespace Net

variable {K I O V : Type*} {d : ℕ} [CommRing K] [DecidableEq K]
    [Fintype I] [Fintype O] [Fintype V]
    [DecidableEq I] [DecidableEq O] [DecidableEq V]
    (G : Net K I O V d)

def padEndExternal (U : Finset V) (t : V ⊕ O) (i : I) : K :=
  if G.padEnd t = 1 then G.padWeight U (.inl i,t) else 0

def padEndWeight (U : Finset V) (t : V ⊕ O) (v : PadVertex I O V d) : K :=
  if G.padLevel v + 1 = G.padEnd t then
    match v with
    | .inl u => G.padWeight U (.inr u,t)
    | .inr r => if G.padLive U r ∧ r.1.2 = t then 1 else 0
  else 0

/-- Every original-source coefficient into a target is recovered by
partitioning its last segment into adjacent predecessors and last relays. -/
theorem padEndSum (U : Finset V) (t : V ⊕ O) (i : I)
    (f : I ⊕ V → K) (x : PadVertex I O V d → K)
    (hf : ∀ j, f (.inl j) = if j=i then 1 else 0)
    (hv : ∀ v, x (.inl v) = if v ∈ U then f (.inr v) else 0)
    (hr : ∀ r, x (.inr r) = if G.padLive U r then G.padWeight U r.1 * f r.1.1 else 0) :
    G.padEndExternal U t i +
       (∑ v : PadVertex I O V d, G.padEndWeight U t v * x v) =
       ∑ s : I ⊕ V, G.padWeight U (s,t) * f s := by
  classical
  have hendPos : 0 < G.padEnd t := by cases t <;> simp [padEnd,G.forward.pos,G.depth]
  have hendLe : G.padEnd t ≤ d := by
    cases t with
    | inl v => exact (G.below v).le
    | inr o => exact le_rfl
  by_cases first : G.padEnd t = 1
  · have zeroW (v : PadVertex I O V d) : G.padEndWeight U t v = 0 := by
      have h := G.padLevel_pos v
      simp [padEndWeight,first,show G.padLevel v ≠ 0 by omega]
    simp only [zeroW,zero_mul,sum_const_zero,add_zero]
    rw [padEndExternal,ite_eq_left first,Fintype.sum_sum_type]
    have zeroI (v : V) : G.padWeight U (.inr v,t)=0 := by
      by_contra hn
      have h := G.padWeight_forward U (.inr v,t) hn
      have hp := G.forward.pos v
      change G.forward.level v < G.padEnd t at h
      omega
    simp only [zeroI,zero_mul,sum_const_zero,add_zero]
    simp_rw [hf,mul_ite,mul_one,mul_zero]
    rw [Fintype.sum_ite_eq']
  · let q := G.padEnd t - 1
    have hq : 0 < q := by dsimp [q]; omega
    have hqd : q < d := by dsimp [q]; omega
    have eq : G.padEnd t = q+1 := by dsimp [q]; omega
    have orig (v : V) :
        G.padEndWeight U t (.inl v) * x (.inl v) =
        if G.forward.level v=q then G.padWeight U (.inr v,t)*f (.inr v) else 0 := by
      by_cases ha : v∈U
      · simp [padEndWeight,padLevel,hv,ha,eq]
      · have hw : G.padWeight U (.inr v,t)=0 := by cases t <;> simp [padWeight,ha]
        simp [padEndWeight,padLevel,hv,ha,hw]
    have relay (r : PadRelay I O V d) :
        G.padEndWeight U t (.inr r) * x (.inr r) =
        if padRelayLevel r=q ∧ r.1.2=t ∧ G.padLive U r
        then G.padWeight U r.1*f r.1.1 else 0 := by
      by_cases hL : padRelayLevel r=q <;> by_cases hT : r.1.2=t <;> by_cases hV : G.padLive U r <;>
        simp [padEndWeight,padLevel,hr,eq,hL,hT,hV]
    rw [padEndExternal,ite_eq_right first,zero_add,Fintype.sum_sum_type]
    simp_rw [orig,relay]
    rw [G.padRelaySum U t q hq hqd f]
    have adjSum : (∑ v : V, if G.forward.level v=q then G.padWeight U (.inr v,t)*f (.inr v) else 0) =
        ∑ s : I ⊕ V, if G.padStart s=q then G.padWeight U (s,t)*f s else 0 := by
      rw [Fintype.sum_sum_type]
      simp [padStart,show 0≠q by omega]
      apply sum_congr rfl
      intro v _
      by_cases he : G.forward.level v=q <;> simp [he]
    rw [adjSum,← sum_add_distrib]
    apply sum_congr rfl
    intro s _
    have qlt : q<G.padEnd t := by omega
    by_cases hw : G.padWeight U (s,t)=0
    · simp [hw]
    · have hs := G.padWeight_forward U (s,t) hw
      change G.padStart s < G.padEnd t at hs
      by_cases hEq : G.padStart s=q
      · simp [hEq]
      · have hlt : G.padStart s<q := by omega
        simp [hEq,hlt,qlt]

end Net
end FourierEndpoint.WireNetwork
