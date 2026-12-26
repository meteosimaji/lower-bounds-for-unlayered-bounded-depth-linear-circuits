import WireMarkedPower

open Finset

namespace FourierEndpoint.WireNetwork.Marked

universe u v w z

variable {K I O : Type} [Field K] [DecidableEq K] [Fintype I] [Fintype O]
    {d : ℕ} {A : Type u} [Fintype A]


open Filter

theorem remove_polynomial {a b : ℝ} (hb : 0 ≤ b) (k : ℕ)
    (all : ∀ n : ℕ, 0 < n → a^n ≤ ((n:ℝ)+1)^k * b^n) : a ≤ b := by
  by_contra! lt
  have ha := lt_of_le_of_lt hb lt
  have hlim := (tendsto_pow_const_mul_const_pow_of_lt_one k
    (div_nonneg hb ha.le) ((div_lt_one ha).mpr lt)).const_mul ((2:ℝ)^k)
  rw [mul_zero] at hlim
  obtain ⟨n,hn,small⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (hlim.eventually (gt_mem_nhds (show (0:ℝ) < 1 from zero_lt_one)))).exists
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  change (2:ℝ)^k * ((n:ℝ)^k * (b/a)^n) < 1 at small
  rw [div_pow,← mul_assoc,← mul_pow,← mul_div_assoc,div_lt_iff₀ (pow_pos ha _),
    one_mul] at small
  exact small.not_ge ((all n hn).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (by linarith : (n:ℝ)+1 ≤ 2*n) _) (pow_nonneg hb _)))

omit [Fintype A] in
theorem sharp_of_powers (hd : 2 ≤ d) (p : TensorPrice.{0,0} K ℝ d) (cap : Cap p)
    (M : Matrix O I K) (T : Finset (Tag d)) (b : ℝ) (hb : 0 ≤ b)
    (c : Fin (d-1) → ℕ)
    (powers : ∀ m : ℕ,
      ∃ (B : Type u) (I' O' : Type) (_ : Fintype B) (_ : Fintype I') (_ : Fintype O')
        (v : B → Tag d) (G : B → Matrix O' I' K),
        p.value M ^ (m+1) ≤ p.value (∑ a, G a) ∧
        (∀ a, v a ∈ pool T (m+1)) ∧ (∀ a h, 0 < v a h) ∧
        mass v G ≤ b^(m+1) ∧
        ∀ h t, (piece v G t).rank * t h ≤ (pool T (m+1)).card * c h ^ (m+1)) :
    p.value M^d ≤ b * ∏ h, (c h : ℝ) := by
  apply remove_polynomial (by positivity) (T.card * (2*d-1))
  intro n hn
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨B,I',O',_,_,_,v,G,hv,hv',hp,hm,hh⟩ := powers m
  rw [← pow_mul,Nat.mul_comm d,pow_mul]
  refine (pow_le_pow_left₀ (pow_nonneg (p.unit.pos _) _) hv _).trans
    ((price_coarse p cap (pool_nonempty T _) hv' hp hm hh).trans ?_)
  rw [show d + (d - 1) = 2*d-1 by omega,pow_mul,
    mul_pow,← prod_pow]
  refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · apply pow_le_pow_left₀ (by positivity)
    exact_mod_cast pool_card T (m+1)
  simp only [Nat.cast_pow,le_refl]

theorem sharp (hd : 2 ≤ d) (p : TensorPrice.{0,0} K ℝ d) (cap : Cap p)
    (w : A → Tag d) (F : A → Matrix O I K) (b : ℕ) (c : Fin (d-1) → ℕ)
    (pos : ∀ a h, 0 < w a h)
    (mass : (∑ a, (entries (F a) : ℝ) / ∏ h, (w a h : ℝ)) ≤ b)
    (cuts : ∀ h, Resolves.{u,v,w,z} w F h (c h)) :
    p.value (∑ a, F a)^d ≤ (b : ℝ) * ∏ h, (c h : ℝ) := by
  obtain ⟨T,hw,hc⟩ := alphabet cuts
  apply sharp_of_powers.{u} hd p cap _ T b (Nat.cast_nonneg _) c
  intro m
  obtain ⟨B,I',O',iB,iI,iO,v,G,hv,hv',hp,hm,hh⟩ := power_data p hw pos mass hc m
  rw [Nat.cast_pow] at hm
  exact ⟨B,I',O',iB,iI,iO,v,G,hv,hv',hp,hm,fun h t => (hh h).bound t⟩

end FourierEndpoint.WireNetwork.Marked
