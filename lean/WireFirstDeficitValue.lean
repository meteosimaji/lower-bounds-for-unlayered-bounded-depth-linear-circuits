import WireFirstDeficit

/-! Exact-exponent specialization, independent of the implementation of
the spectral price. -/
namespace FourierEndpoint.WireNetwork.Net

universe u v w
variable {K : Type*} {I : Type u} {O : Type v} {V : Type w} {d : ℕ}
    [Field K] [DecidableEq K] [Fintype I] [Fintype O] [DecidableEq V]
    (G : Net K I O V d) (U : Finset V)

theorem price_first_exponent_deficit (hd : 2≤d) (p : TensorPrice K ℝ d)
    (q : TensorPrice K ℝ (d-1))
    (interpolate : ∀ M : Matrix O I K, p.value M ^ d ≤ (M.rank : ℝ)*q.value M^(d-1))
    {N E : ℝ} (hN : 0<N) (hcard : (Fintype.card O:ℝ)=N)
    (hvalue : p.value (G.transfer U)=N^E) :
    (d:ℝ)*(1-FourierEndpoint.FirstSkip.delta d N E)*N^E ≤ (G.wires U:ℝ) := by
  have cert : (((d-1:ℕ):ℝ)^2)^(d-1)*(Fintype.card O:ℝ) ≤
      (FourierEndpoint.FirstSkip.delta d N E)^(d-1)*(d:ℝ)*p.value (G.transfer U) := by
    rw [hcard,hvalue]
    exact (FourierEndpoint.FirstSkip.delta_large d hd hN).le
  have result := G.price_first_complete_deficit U hd p q interpolate
    (FourierEndpoint.FirstSkip.delta_nonneg d (E:=E) hN.le) cert
  rwa [hvalue] at result

end FourierEndpoint.WireNetwork.Net

#print axioms FourierEndpoint.WireNetwork.Net.price_first_exponent_deficit
