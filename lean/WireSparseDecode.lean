import WireSparseRows

open Matrix

namespace FourierEndpoint.WireNetwork.SparseRows

open scoped Classical

variable {K I O : Type} [Field K] [DecidableEq K] [Fintype I] [Fintype O]
    {M : Matrix O I K} {x y : I → K} {a b : K} {j l : ℕ} {o : O}

def Near (M : Matrix O I K) (j l : ℕ) (x : I → K) : Prop :=
  ∃ c : O → K, nnz c ≤ j ∧ nnz (x - c ᵥ* M) ≤ l

theorem near_small (h : nnz x ≤ l) : Near M j l x :=
  ⟨0, by simp [nnz,nz], by simpa using h⟩

theorem Near.step (hx : Near M j l x) : Near M (j+1) l x := by
  obtain ⟨u,hu,he⟩ := hx
  exact ⟨u,hu.trans (Nat.le_succ j),he⟩

theorem Near.solve (hx : Near M j l x) (hb : b ≠ 0)
    (he : M o = a • x + b • y) :
    Near M (j+1) l y := by
  classical
  obtain ⟨u,hu,hx⟩ := hx
  refine ⟨b⁻¹ • (Pi.single o (1:K) - a • u),?_,?_⟩
  · refine (nnz_smul _ _).trans ((nnz_sub _ _).trans ?_)
    rw [nnz_single,add_comm]
    exact Nat.add_le_add_right ((nnz_smul _ _).trans hu) _
  · have e : y - (b⁻¹ • (Pi.single o (1:K) - a • u)) ᵥ* M =
        (-(b⁻¹ * a)) • (x - u ᵥ* M) := by
      rw [Matrix.smul_vecMul,Matrix.sub_vecMul,Matrix.smul_vecMul,
        Matrix.single_one_vecMul,show M.row o = a • x + b • y from he]
      ext i
      simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      field_simp
      ring
    rw [e]
    exact (nnz_smul _ _).trans hx

noncomputable def code (M : Matrix O I K) (j l : ℕ) (x : I → K) : O → K :=
  if nnz x ≤ l then 0 else if h : Near M j l x then h.choose else 0

noncomputable def decode (M : Matrix O I K) (j l : ℕ) (x : I → K) : I → K :=
  code M j l x ᵥ* M

theorem decode_small (h : nnz x ≤ l) : decode M j l x = 0 := by
  simp [decode,code,h]

theorem Near.spec (hx : Near M j l x) :
    nnz (code M j l x) ≤ j ∧ nnz (x - decode M j l x) ≤ l := by
  unfold decode code
  split
  · rename_i h
    exact ⟨by simp [nnz,nz],by simpa using h⟩
  exact hx.choose_spec

theorem decode_pair (hu : RowUncertainty M) (hl : (2*j+3)*(2*l) < Fintype.card I)
    (hx : Near M (j+1) l x) (hy : Near M (j+1) l y)
    (he : M o = a • x + b • y) :
    M o = a • decode M (j+1) l x + b • decode M (j+1) l y := by
  classical
  let w := Pi.single o (1:K) -
    (a • code M (j+1) l x + b • code M (j+1) l y)
  have hw : nnz w ≤ 2*j+3 := by
    unfold w
    refine (nnz_sub _ _).trans ?_
    rw [nnz_single]
    have ho := (nnz_add (a • code M (j+1) l x) (b • code M (j+1) l y)).trans
      (Nat.add_le_add ((nnz_smul _ _).trans hx.spec.1) ((nnz_smul _ _).trans hy.spec.1))
    omega
  have ew : w ᵥ* M = M o - (a • decode M (j+1) l x + b • decode M (j+1) l y) := by
    unfold w
    rw [Matrix.sub_vecMul,Matrix.single_one_vecMul,Matrix.add_vecMul,
      Matrix.smul_vecMul,Matrix.smul_vecMul]
    rfl
  have hw' : nnz (w ᵥ* M) ≤ 2*l := by
    rw [ew,he,add_sub_add_comm,← smul_sub,← smul_sub,two_mul]
    exact (nnz_add _ _).trans (Nat.add_le_add ((nnz_smul _ _).trans hx.spec.2)
      ((nnz_smul _ _).trans hy.spec.2))
  have h0 : w = 0 := by
    by_contra hn
    exact hl.not_ge ((hu w hn).trans (Nat.mul_le_mul hw hw'))
  rw [h0,Matrix.zero_vecMul] at ew
  exact sub_eq_zero.mp ew.symm

end FourierEndpoint.WireNetwork.SparseRows
