import WirePadSignal
import WirePadTransferEnd

namespace FourierEndpoint.WireNetwork
open Finset
namespace Net

variable {K I O V : Type*} {d : ℕ} [CommRing K] [Nontrivial K] [DecidableEq K]
    [Fintype I] [Fintype O] [Fintype V]
    [DecidableEq I] [DecidableEq O] [DecidableEq V]
    (G : Net K I O V d)

omit [Nontrivial K] [Fintype O] [DecidableEq O] in
theorem padIncoming_original (U : Finset V) (v : V) (i : I) :
    (∑ s : I ⊕ V, G.padWeight U (s,.inl v) * G.padSourceValue U i s) =
      G.padExpected U i (.inl v) := by
  classical
  rw [Fintype.sum_sum_type]
  by_cases hv : v∈U
  · simp only [padWeight,padSourceValue,padExpected,hv,ite_true,and_true]
    rw [Side.signal_eq]
    simp_rw [mul_ite,mul_one,mul_zero,ite_mul,zero_mul]
    rw [Fintype.sum_ite_eq']
    have hh : (∑ u : V, if u∈U then G.forward.edge v u * G.forward.signal U u i else 0) =
        ∑ u ∈ U, G.forward.edge v u * G.forward.signal U u i := by
      rw [← sum_filter]
      congr 1
      ext u
      simp
    rw [hh]
  · simp [padWeight,padSourceValue,padExpected,hv]

omit [Nontrivial K] [DecidableEq K] [Fintype O] [DecidableEq O] in
theorem padIncoming_output (U : Finset V) (o : O) (i : I) :
    (∑ s : I ⊕ V, G.padWeight U (s,.inr o) * G.padSourceValue U i s) = G.transfer U o i := by
  classical
  rw [Fintype.sum_sum_type]
  simp only [padWeight,padSourceValue]
  rw [transfer, Matrix.of_apply]
  simp_rw [mul_ite,mul_one,mul_zero,ite_mul,zero_mul]
  rw [Fintype.sum_ite_eq']
  have hh : (∑ u : V, if u∈U then G.sink o u * G.forward.signal U u i else 0) =
      ∑ u ∈ U, G.sink o u * G.forward.signal U u i := by
    rw [← sum_filter]
    congr 1
    ext u
    simp
  rw [hh]

omit [Nontrivial K] in
theorem padOriginal_recurrence (U : Finset V) (i : I) (v : V) :
    G.padExpected U i (.inl v) = (G.pad U).forward.external (.inl v) i +
      ∑ u : PadVertex I O V d, (G.pad U).forward.edge (.inl v) u * G.padExpected U i u := by
  have h := G.padEndSum U (.inl v) i (G.padSourceValue U i) (G.padExpected U i)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  rw [G.padIncoming_original U v i] at h
  have he : G.padEndExternal U (.inl v) i = (G.pad U).forward.external (.inl v) i := by rfl
  have hw (u : PadVertex I O V d) : G.padEndWeight U (.inl v) u = (G.pad U).forward.edge (.inl v) u := by
    cases u <;> rfl
  rw [he] at h
  simp_rw [hw] at h
  exact h.symm

omit [Nontrivial K] in
theorem padOutput_expected (U : Finset V) (o : O) (i : I) (hd : 2 ≤ d) :
    (∑ v : PadVertex I O V d, (G.pad U).sink o v * G.padExpected U i v) =
      G.transfer U o i := by
  have h := G.padEndSum U (.inr o) i (G.padSourceValue U i) (G.padExpected U i)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  rw [G.padIncoming_output U o i] at h
  have hz : G.padEndExternal U (.inr o) i = 0 := by
    simp [padEndExternal,padEnd,show d≠1 by omega]
  rw [hz,zero_add] at h
  have hw (v : PadVertex I O V d) : G.padEndWeight U (.inr o) v = (G.pad U).sink o v := by
    cases v <;> rfl
  simp_rw [hw] at h
  exact h

end Net
end FourierEndpoint.WireNetwork
