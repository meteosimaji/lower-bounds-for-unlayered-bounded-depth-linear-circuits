import WireTailInterpolation
import WireQueryBinary
import WireQueryWeights
import WireTailTree
import WireTreeRate
import WireSharpMain

open Finset

namespace FourierEndpoint.WireNetwork.PartialMatch

open Spectral BinaryPhase Marked

variable {K : Type} [Field K] {a h k w : ℕ}

def overlap (x y : Bits a) : ℕ := (ones x ∩ ones y).card

theorem ones_injective (a : ℕ) : Function.Injective (ones (a:=a)) := by
  intro x y same
  funext i
  have iff : x i ≠ 0 ↔ y i ≠ 0 := by
    simpa [ones] using (show i ∈ ones x ↔ i ∈ ones y by rw [same])
  exact (show ∀ s t : ZMod 2, (s ≠ 0 ↔ t ≠ 0) → s=t by decide) _ _ iff

theorem overlap_le (x y : Bits a) : overlap x y ≤ wt x :=
  card_le_card inter_subset_left

theorem overlap_compl (x y : Bits a) : overlap x (y+1) = wt x - overlap x y := by
  have eq : ones x ∩ ones (y+1) = ones x \ (ones x ∩ ones y) := by
    ext i
    simp only [ones,mem_inter,mem_sdiff,mem_filter,mem_univ,true_and,Pi.add_apply,Pi.one_apply,
      show ∀ z : ZMod 2, z+1 ≠ 0 ↔ z=0 by decide]
    tauto
  rw [overlap,eq,card_sdiff_of_subset inter_subset_left]
  rfl

theorem power_overlap (c : K) (x y : Bits a) : power c a x y = c^(overlap x y) := by
  have bit (i : Fin a) :
      seed c (x i) (y i) = if i ∈ ones x ∩ ones y then c else 1 := by
    simp only [ones,mem_inter,mem_filter,mem_univ,true_and]
    have cases₂ (z : ZMod 2) : z = 0 ∨ z = 1 := by revert z; decide
    rcases cases₂ (x i) with eq|eq <;> rcases cases₂ (y i) with eq'|eq' <;>
      rw [eq,eq'] <;> simp <;> rfl
  simp only [power,Matrix.of_apply,bit,← prod_filter,prod_const,overlap,filter_mem_eq_inter,
    univ_inter]

theorem subset_entry (x b : Bits a) :
    subsetMatrix a K x b = if ones b ⊆ ones x then 1 else 0 := by
  have eq : (∀ i, b i = 0 ∨ x i ≠ 0) ↔ ones b ⊆ ones x := by
    constructor
    · exact fun test _ hi => mem_filter.mpr ⟨mem_univ _,
        (test _).resolve_left (mem_filter.mp hi).2⟩
    intro sub i
    by_cases zero : b i = 0
    · exact Or.inl zero
    exact Or.inr (mem_filter.mp (sub (mem_filter.mpr ⟨mem_univ _,zero⟩))).2
  simp only [subsetMatrix,Matrix.of_apply,eq]

theorem subset_eval (v : ℕ → K) (x y : Bits a) :
    (∑ b : Bits a, subsetMatrix a K x b * v (wt b) * subsetMatrix a K y b) =
    binomEval v (overlap x y) := by
  let S := ones x ∩ ones y
  have each (b : Bits a) :
      subsetMatrix a K x b * v (wt b) * subsetMatrix a K y b =
        if ones b ⊆ S then v (wt b) else 0 := by
    rw [subset_entry,subset_entry]
    have eq : ones b ⊆ S ↔ ones b ⊆ ones x ∧ ones b ⊆ ones y := subset_inter_iff
    by_cases left : ones b ⊆ ones x <;> by_cases right : ones b ⊆ ones y <;> simp [eq,left,right]
  simp_rw [each]
  rw [← sum_filter]
  calc
    _ = ∑ U ∈ S.powerset, v U.card := by
      refine sum_bij (fun b _ => ones b) (fun _ hb => mem_powerset.mpr (mem_filter.mp hb).2)
        (fun _ _ _ _ eq => ones_injective a eq) ?_ (fun _ _ => rfl)
      intro U hu
      let b : Bits a := fun i => if i ∈ U then 1 else 0
      have eq : ones b = U := by ext i; simp [ones,b]
      exact ⟨b,mem_filter.mpr ⟨mem_univ _,eq.trans_subset (mem_powerset.mp hu)⟩,eq⟩
    _ = _ := by simp only [sum_powerset_apply_card,nsmul_eq_mul,binomEval,overlap,S]

theorem tail_eval (v : ℕ → K) (small : ∀ i, i < h → v i = 0) (x y : Bits a)
    (bound : wt x ≤ k) :
    (∑ b : Bits a, (if h ≤ wt b ∧ wt b ≤ k then subsetMatrix a K x b else 0) * v (wt b) *
      (if h ≤ wt b ∧ wt b ≤ k then subsetMatrix a K y b else 0)) =
    binomEval v (overlap x y) := by
  rw [← subset_eval]
  apply sum_congr rfl
  intro b _
  by_cases keep : h ≤ wt b ∧ wt b ≤ k
  · simp only [ite_eq_left keep]
  rw [ite_eq_right keep]
  by_cases low : wt b < h
  · simp [small _ low]
  have outside : ¬ones b ⊆ ones x := fun sub => keep
    ⟨le_of_not_gt low,(card_le_card sub).trans bound⟩
  simp [subset_entry,outside]

theorem bit_weight_sum (a : ℕ) (y : ℝ) :
    ∑ b : Bits a, y^wt b = (1+y)^a := by
  let f (i : ZMod 2) := if i ≠ 0 then y else 1
  have each (b : Bits a) : y^wt b = ∏ i, f (b i) := by
    unfold wt ones f
    rw [← prod_const,prod_filter]
  have count : ∑ i, f i = 1+y := by
    rw [show (univ : Finset (ZMod 2)) = {0,1} by decide]
    simp [f]
  simp_rw [each]
  rw [← Fintype.prod_sum (κ := fun _ : Fin a => ZMod 2) (fun _ p => f p)]
  simp only [count,prod_const,card_univ,Fintype.card_fin]

theorem low_count (a w : ℕ) {y : ℝ} (pos : 0 < y) (small : y ≤ 1) :
    ((univ.filter fun b : Bits a => wt b ≤ w).card : ℝ) ≤ (1+y)^a / y^w := by
  rw [le_div_iff₀ (by positivity),card_filter,Nat.cast_sum,sum_mul,← bit_weight_sum]
  apply sum_le_sum
  intro b _
  split
  · rename_i enough
    rw [Nat.cast_one,one_mul]
    exact pow_le_pow_of_le_one pos.le small enough
  rw [Nat.cast_zero,zero_mul]
  positivity

theorem low_rank [DecidableEq K] (v : ℕ → K) (degree : ∀ i, w < i → v i = 0)
    (L R : Matrix (Bits a) (Bits a) K) {y : ℝ} (pos : 0 < y) (small : y ≤ 1) :
    ((L * Matrix.diagonal (fun b => v (wt b)) * R.transpose).rank : ℝ) ≤ (1+y)^a / y^w := by
  have price := (Matrix.rank_mul_le_left (L * Matrix.diagonal (fun b => v (wt b))) R.transpose).trans
    (Matrix.rank_mul_le_right _ _)
  rw [Matrix.rank_diagonal,Fintype.card_subtype] at price
  refine le_trans (Nat.cast_le.mpr (price.trans (card_le_card ?_))) (low_count a w pos small)
  intro b hb
  exact mem_filter.mpr ⟨mem_univ _,le_of_not_gt (fun h => (mem_filter.mp hb).2 (degree _ h))⟩

end FourierEndpoint.WireNetwork.PartialMatch

open Finset

namespace FourierEndpoint.WireNetwork.PartialMatch

open Spectral BinaryPhase

variable {K : Type} [Field K] {a d : ℕ}

def prefixBits (a l : ℕ) : Bits a := fun i => if i.val < l then 1 else 0

theorem near_weight (x y : Bits a) (j : Fin a) (agree : ∀ i, i ≠ j → x i = y i) :
    wt x ≤ wt y + 1 := by
  have sub : ones x ⊆ insert j (ones y) := by
    intro i hi
    by_cases test : i = j
    · exact mem_insert.mpr (.inl test)
    apply mem_insert_of_mem
    simpa only [ones,mem_filter,agree i test] using hi
  exact (card_le_card sub).trans (card_insert_le _ _)

theorem prefix_balance (x : Bits a) (lo : a ≤ 2*d) (hi : 2*d ≤ a+1) :
    ∃ l ≤ a, wt (x+prefixBits a l) = d := by
  let f l := wt (x+prefixBits a l)
  have start : f 0 = wt x := by
    have eq : prefixBits a 0 = 0 := by ext; simp [prefixBits]
    simp [f,eq]
  have last : f a + f 0 = a := by
    have eq : prefixBits a a = 1 := by ext i; simp [prefixBits,i.isLt]
    rw [start]
    simpa [f,eq] using wt_add_one x
  change ∃ l ≤ a, f l = d
  by_contra! no
  have constant : ∀ l ≤ a, f l < d ↔ f 0 < d := by
    intro l
    induction l with
    | zero => exact fun _ => Iff.rfl
    | succ l ih =>
      intro hl
      have agree (i : Fin a) (ne : i ≠ ⟨l,hl⟩) :
          (x+prefixBits a l) i = (x+prefixBits a (l+1)) i := by
        have diff : i.val ≠ l := fun e => ne (Fin.ext e)
        simp [prefixBits,show i.val < l ↔ i.val < l+1 by omega]
      have left : f l ≤ f (l+1)+1 := near_weight _ _ _ agree
      have right : f (l+1) ≤ f l+1 := near_weight _ _ ⟨l,hl⟩ (fun i ne => (agree i ne).symm)
      have := ih (by omega)
      have := no l (by omega)
      have := no (l+1) hl
      omega
  have := constant a le_rfl
  have := no a le_rfl
  have := no 0 (Nat.zero_le _)
  omega

theorem phase_shift {c : K} (hc : c ≠ 0) (x y g : Bits a) :
    power c a x y = power c a x g * (power c a g (y+1))⁻¹ * power c a (x+g) (y+g) := by
  simp only [power,Matrix.of_apply,Pi.add_apply,Pi.one_apply,← prod_inv_distrib,
    ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  have bit (s t : ZMod 2) : seed c s t = if s=0 ∨ t=0 then 1 else c := by
    have cases₂ (z : ZMod 2) : z=0 ∨ z=1 := by revert z; decide
    rcases cases₂ s with rfl|rfl <;> rcases cases₂ t with rfl|rfl <;> simp <;> rfl
  simp only [bit]
  have cases₂ (z : ZMod 2) : z=0 ∨ z=1 := by revert z; decide
  rcases cases₂ (x i) with eq|eq <;> rcases cases₂ (y i) with eq'|eq' <;>
    rcases cases₂ (g i) with eq''|eq'' <;>
    simp [eq,eq',eq'',show (1:ZMod 2)+1=0 by decide,hc]

end FourierEndpoint.WireNetwork.PartialMatch

open Finset

namespace FourierEndpoint.WireNetwork.PartialMatch

open Spectral BinaryPhase Marked OrbitCover LocalBlock

variable {K L J : Type} [Field K] [Field L] [Fintype J] {a h k w n r : ℕ}

def translatedValue (u v : Bits a → Bits a) (left right : Bits a → L) (f : ℕ → L) :=
  Matrix.of fun x y => left x * right y * binomEval f (overlap (u x) (v y))

noncomputable def tailSelector (e : Fin a ↪ Fin n) (u : Bits a → Bits a) (left : Bits a → L) :=
  Matrix.of fun x y => if y = embed e (u x) then left x else 0

theorem tailSelector_cost [DecidableEq L] (e : Fin a ↪ Fin n) (u : Bits a → Bits a)
    (left : Bits a → L) : (entries (tailSelector e u left) : ℝ) ≤ 2^a := by
  have row (x : Bits a) : nnz (tailSelector e u left x) ≤ 1 := by
    have sub : nz (tailSelector e u left x) ⊆ {embed e (u x)} := by
      intro y hy
      by_contra no
      exact (mem_nz ..).mp hy (ite_eq_right (mt mem_singleton.mpr no))
    exact (card_le_card sub).trans (card_singleton _).le
  have bound := sum_le_sum (s:=univ) (fun x _ => row x)
  simp only [sum_const,card_univ,bits_card,smul_eq_mul,mul_one] at bound
  unfold entries
  exact_mod_cast bound

theorem translated_low [DecidableEq L] (u v : Bits a → Bits a) (left right : Bits a → L)
    (f : ℕ → L) (degree : ∀ i, w < i → f i = 0)
    {y : ℝ} (pos : 0 < y) (small : y ≤ 1) :
    Phi L 3 (translatedValue u v left right f)^3 ≤
      ((2:ℝ)^a)^2 * ((1+y)^a / y^w)^2 := by
  let W := Matrix.of fun x b => left x * subsetMatrix a L (u x) b
  let Z := Matrix.of fun x b => right x * subsetMatrix a L (v x) b
  let G := translatedValue u v left right f
  have factor : G = W * (Matrix.diagonal (fun b : Bits a => f (wt b)) : Matrix (Bits a) (Bits a) L) * Z.transpose := by
    ext x y
    rw [Matrix.mul_apply]
    simp only [G,translatedValue,W,Z,Matrix.of_apply,Matrix.transpose_apply,Matrix.mul_diagonal]
    rw [← subset_eval,mul_sum]
    apply sum_congr rfl
    intro b _
    ring
  have rank : (G.rank : ℝ) ≤ (1+y)^a / y^w := by
    rw [factor]
    exact low_rank _ degree _ _ pos small
  have cost : (entries G : ℝ) ≤ ((2:ℝ)^a)^2 := by
    have row (x : Bits a) : nnz (G x) ≤ Fintype.card (Bits a) := card_le_univ _
    have bound := sum_le_sum (s:=univ) (fun x _ => row x)
    simp only [sum_const,card_univ,bits_card,smul_eq_mul,← sq] at bound
    unfold entries
    exact_mod_cast bound
  exact (canonical_cap L (by decide : 2 ≤ 3) G).trans
    (mul_le_mul cost (pow_le_pow_left₀ (by positivity) rank 2) (by positivity) (by positivity))

theorem selected_tail (e : Fin a ↪ Fin n) (u : Bits a → Bits a) (left : Bits a → L)
    (T : Matrix (Query n k) (Bits a) L)
    (ht : ∀ x b, (∑ j, table n k L (embed e x) j * T j b) =
      if h ≤ wt b ∧ wt b ≤ k then subsetMatrix a L x b else 0) (x b : Bits a) :
    ((tailSelector e u left * table n k L)*T) x b =
      left x * if h ≤ wt b ∧ wt b ≤ k then subsetMatrix a L (u x) b else 0 := by
  have sel (j) : (tailSelector e u left * table n k L) x j =
      left x * table n k L (embed e (u x)) j := by
    simp [tailSelector,Matrix.mul_apply,ite_mul]
  rw [Matrix.mul_apply,← ht,mul_sum]
  simp only [sel,mul_assoc]

theorem translated_factor (e : Fin a ↪ Fin n) (u v : Bits a → Bits a)
    (left right : Bits a → L) (f : ℕ → L)
    (small : ∀ i, i < h → f i = 0) (light : ∀ x, left x ≠ 0 → wt (u x) ≤ k)
    (T : Matrix (Query n k) (Bits a) L)
    (ht : ∀ x b, (∑ j, table n k L (embed e x) j * T j b) =
      if h ≤ wt b ∧ wt b ≤ k then subsetMatrix a L x b else 0) :
    translatedValue u v left right f =
      (tailSelector e u left * table n k L) *
        (T * (Matrix.diagonal (fun b : Bits a => f (wt b)) : Matrix (Bits a) (Bits a) L) * T.transpose) *
        (tailSelector e v right * table n k L).transpose := by
  let W := tailSelector e u left * table n k L
  let Z := tailSelector e v right * table n k L
  have change_order : W * (T * (Matrix.diagonal (fun b : Bits a => f (wt b)) : Matrix (Bits a) (Bits a) L) * T.transpose) * Z.transpose =
      (W*T) * (Matrix.diagonal (fun b : Bits a => f (wt b)) : Matrix (Bits a) (Bits a) L) * (Z*T).transpose := by
    simp only [Matrix.transpose_mul,Matrix.mul_assoc]
  rw [change_order]
  unfold W Z
  ext x y
  rw [Matrix.mul_apply]
  simp only [translatedValue,Matrix.of_apply,Matrix.transpose_apply,Matrix.mul_diagonal,
    selected_tail e u left T ht,selected_tail e v right T ht]
  by_cases zero : left x = 0
  · simp [zero]
  rw [← tail_eval f small _ _ (light x zero),mul_sum]
  apply sum_congr rfl
  intro b _
  ring

end FourierEndpoint.WireNetwork.PartialMatch

open Finset

namespace FourierEndpoint.WireNetwork.PartialMatch

open Spectral BinaryPhase Marked OrbitCover LocalBlock

variable {K L J : Type} [Field K] [DecidableEq K] [Field L] [DecidableEq L]
    [Fintype J] {a h k w n r : ℕ} {z : ℝ}

theorem translated_high {φ : K →* K} (hl : DegreeLift φ r) (g : K →+* L)
    (Q : Matrix (Bits n) J K) (A : Matrix J (Query n k) K)
    (hh : ∀ x y, φ ((Q*A) x y) = table n k K x y)
    (e : Fin a ↪ Fin n) (hk : k ≤ n) (hz : 1 ≤ z)
    (u v : Bits a → Bits a) (left right : Bits a → L) (f : ℕ → L)
    (small : ∀ i, i < h → f i = 0) (light : ∀ x, left x ≠ 0 → wt (u x) ≤ k) :
    Phi L 3 (translatedValue u v left right f)^3 ≤
      ((2:ℝ)^a)^2 * (2^a + (3+z)^a/(3^(n-k)*z^h)) *
        (mean Q * mean A.transpose)^(2*r) := by
  classical
  obtain ⟨T,ht,hb⟩ := tail_middle L e hk h hz
  let B := T * (Matrix.diagonal (fun b : Bits a => f (wt b)) : Matrix (Bits a) (Bits a) L) * T.transpose
  let W := tailSelector e u left
  let Z := tailSelector e v right
  have eq : (table n k K).map g = table n k L := by ext; simp [table]
  have mask := mask_mean hl g (table n k K) (bitAction n k) (queryAction n k)
    (table_moves K) Q A hh B W Z
  rw [eq] at mask
  have factor : translatedValue u v left right f =
      (W*table n k L)*B*(Z*table n k L).transpose :=
    translated_factor e u v left right f small light T ht
  rw [← factor] at mask
  have pos : 0 < z := zero_lt_one.trans_le hz
  have cost : (entries B:ℝ) ≤ 2^a + (3+z)^a/(3^(n-k)*z^h) := by
    rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
    rw [sub_mul,sub_le_iff_le_add',mul_comm,mul_comm ((2:ℝ)^a)]
    exact hb _
  have volume : (entries W:ℝ) * entries B * entries Z ≤
      ((2:ℝ)^a)^2 * (2^a + (3+z)^a/(3^(n-k)*z^h)) := by
    have hw : (entries W:ℝ) ≤ 2^a := tailSelector_cost e u left
    have hv : (entries Z:ℝ) ≤ 2^a := tailSelector_cost e v right
    calc
      _ ≤ (2:ℝ)^a * (2^a + (3+z)^a/(3^(n-k)*z^h)) * 2^a := by gcongr
      _ = _ := by ring
  have cq : 0 < (Fintype.card (Query n k):ℝ) := by
    rw [query_count]
    exact_mod_cast Nat.mul_pos (Nat.choose_pos hk) (by positivity)
  have cx : 0 < (Fintype.card (Bits n):ℝ) := by positivity
  unfold LocalBlock.mean
  rw [div_mul_div_comm,div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
  exact mask.trans (mul_le_mul_of_nonneg_right volume (by positivity))

end FourierEndpoint.WireNetwork.PartialMatch

open Finset

namespace FourierEndpoint.WireNetwork.PartialMatch

open Spectral BinaryPhase Marked OrbitCover LocalBlock

variable {K L J : Type} [Field K] [DecidableEq K] [Field L] [DecidableEq L]
    [Fintype J] {a h k w n r d : ℕ} {z y : ℝ}

theorem tail_three_prices (A B C : ℕ → Matrix (Bits a) (Bits a) L) (bound : ℝ)
    (pos : 0 ≤ bound)
    (ha : ∀ i, Phi L 3 (A i)^3 ≤ bound)
    (hb : ∀ i, Phi L 3 (B i)^3 ≤ bound)
    (hc : ∀ i, Phi L 3 (C i)^3 ≤ bound) :
    Phi L 3 (∑ i ∈ range (a+1), (A i + B i + C i))^3 ≤
      (3*((a:ℝ)+1))^3 * bound := by
  let V := bound ^ ((3:ℝ)⁻¹)
  have cube : V^3 = bound := by
    unfold V
    rw [← Real.rpow_mul_natCast pos]
    norm_num
  have limit (x : ℝ) (hx : x^3 ≤ bound) : x ≤ V :=
    le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (show 0 ≤ V by unfold V; positivity)
      (hx.trans_eq cube.symm)
  let p := tensorPrice (canonicalPlane L) (canonicalPlane_laws L) 3 (by decide)
  have each (i : ℕ) : Phi L 3 (A i + B i + C i) ≤ 3*V := by
    exact (p.unit.add _ _).trans
      (add_le_add ((p.unit.add _ _).trans (add_le_add (limit _ (ha i)) (limit _ (hb i))))
        (limit _ (hc i)) |>.trans_eq (show V+V+V=3*V by ring))
  have sum : Phi L 3 (∑ i ∈ range (a+1), (A i + B i + C i)) ≤ 3*((a:ℝ)+1)*V := by
    refine (price_sum p _ (fun i => A i + B i + C i)).trans
      ((sum_le_sum (fun i _ => each i)).trans_eq ?_)
    rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    ring
  exact (pow_le_pow_left₀ (price_nonneg _ _ _) sum 3).trans_eq (by rw [mul_pow,cube])

theorem tail_image {φ : K →* K} (hl : DegreeLift φ r)
    (Q : Matrix (Bits n) J K) (A : Matrix J (Query n k) K)
    (hh : ∀ x y, φ ((Q*A) x y) = table n k K x y)
    (ha : a ≤ n) (hk : k ≤ n) (hd : d ≤ k)
    (lo : a ≤ 2*d) (hi : 2*d ≤ a+1) (start : h ≤ d) (stop : d ≤ 2*h)
    (width : 2*h ≤ d+w) (hz : 1 ≤ z) (hy : 0 < y) (sy : y ≤ 1) :
    ((2:ℝ)^a)^(Real.sqrt 5-1) ≤
      (3*((a:ℝ)+1))^3 * max (((1+y)^a/y^w)^2)
        ((2^a + (3+z)^a/(3^(n-k)*z^h)) * (mean Q * mean A.transpose)^(2*r)) := by
  classical
  let L := AlgebraicClosure K
  let e := Fin.castLEEmb ha
  obtain ⟨c,hc⟩ := Infinite.exists_notMem_finset ({0,1} : Finset L)
  simp at hc
  obtain ⟨f,g,j,deg,hg,hj,interp⟩ := binom_decomposition (fun i => c^i) d h w start stop width
  choose b hb ht using (fun x : Bits a => prefix_balance x lo hi)
  let u (i : ℕ) (x : Bits a) := x + prefixBits a i
  let v (i : ℕ) (x : Bits a) := u i x + 1
  let left (i : ℕ) (x : Bits a) := if b x = i then power c a x (prefixBits a i) else 0
  let right (i : ℕ) (x : Bits a) := (power c a (prefixBits a i) (x+1))⁻¹
  let X i := translatedValue (u i) (u i) (left i) (right i) f
  let Y i := translatedValue (u i) (u i) (left i) (right i) g
  let Z i := translatedValue (u i) (v i) (left i) (right i) j
  have light (i : ℕ) (x : Bits a) (ne : left i x ≠ 0) : wt (u i x) ≤ k := by
    have test : b x = i := by by_contra no; exact ne (ite_eq_right no)
    rw [← test]
    exact (ht x).trans_le hd
  have full : (∑ i ∈ range (a+1), (X i + Y i + Z i)) = power c a := by
    ext x y
    rw [Matrix.sum_apply,sum_eq_single_of_mem (b x) (mem_range.mpr (Nat.lt_succ_of_le (hb x)))]
    · simp only [X,Y,Z,Matrix.add_apply,translatedValue,Matrix.of_apply,left,ite_true,right,v,
        overlap_compl,show wt (u (b x) x) = d from ht x]
      rw [phase_shift hc.1 x y (prefixBits a (b x)),power_overlap c (x+_) (y+_)]
      change _ = _ * c^overlap (u (b x) x) (u (b x) y)
      rw [interp _ ((overlap_le ..).trans_eq (ht x))]
      ring
    intro i _ ne
    simp [X,Y,Z,translatedValue,left,Ne.symm ne]
  let C := (2:ℝ)^a + (3+z)^a/(3^(n-k)*z^h)
  let H := max (((1+y)^a/y^w)^2) (C * (mean Q * mean A.transpose)^(2*r))
  let bound := ((2:ℝ)^a)^2 * H
  have pos : 0 ≤ H := le_trans (sq_nonneg _) (le_max_left ..)
  have b0 : 0 ≤ bound := mul_nonneg (sq_nonneg _) pos
  have first (i : ℕ) : Phi L 3 (X i)^3 ≤ bound :=
    (translated_low _ _ _ _ f deg hy sy).trans
      (mul_le_mul_of_nonneg_left (le_max_left ..) (sq_nonneg _))
  have next (i : ℕ) (u' : Bits a → Bits a) (t : ℕ → L) (low : ∀ s, s < h → t s = 0) :
      Phi L 3 (translatedValue (u i) u' (left i) (right i) t)^3 ≤ bound := by
    have estimate := translated_high hl (algebraMap K L) Q A hh e hk hz
      (u i) u' (left i) (right i) t low (light i)
    rw [mul_assoc (((2:ℝ)^a)^2)] at estimate
    exact estimate.trans (mul_le_mul_of_nonneg_left (le_max_right ..) (sq_nonneg _))
  have total := tail_three_prices X Y Z bound b0 first (fun i => next i (u i) g hg)
    (fun i => next i (v i) j hj)
  rw [full,Phi_power hc.1 hc.2 _ (by decide)] at total
  have scale : (((2:ℝ)^a)^exponent 3)^3 = ((2:ℝ)^a)^2 * ((2:ℝ)^a)^(Real.sqrt 5-1) := by
    let N := (2:ℝ)^a
    have np : 0 < N := by unfold N; positivity
    change (N^exponent 3)^3 = N^2 * N^(Real.sqrt 5-1)
    rw [← Real.rpow_mul_natCast np.le,← Real.rpow_natCast,← Real.rpow_add np]
    congr 1
    norm_num [exponent]
    ring
  apply le_of_mul_le_mul_left _ (show 0 < ((2:ℝ)^a)^2 by positivity)
  rw [← scale]
  exact total.trans_eq (by unfold bound H C; ring)

end FourierEndpoint.WireNetwork.PartialMatch
