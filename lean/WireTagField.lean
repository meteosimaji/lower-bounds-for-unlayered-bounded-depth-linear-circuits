import WireMarked
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Data.PNat.Basic

namespace FourierEndpoint.WireNetwork.Marked

variable (K : Type) [Field K] {d : ℕ}

abbrev PosTag (d : ℕ) := Fin (d-1) → ℕ+

abbrev TagField (d : ℕ) := FractionRing (MonoidAlgebra K (PosTag d))

def positiveTag (t : Tag d) : PosTag d :=
  fun h => ⟨max 1 (t h),by omega⟩

noncomputable def tagChar (t : Tag d) : TagField K d :=
  algebraMap (MonoidAlgebra K (PosTag d)) (TagField K d)
    (MonoidAlgebra.of K (PosTag d) (positiveTag t))

theorem tagChar_mul {t s : Tag d} (ht : ∀ h, 0 < t h) (hs : ∀ h, 0 < s h) :
    tagChar K (t * s) = tagChar K t * tagChar K s := by
  have e : positiveTag (t * s) = positiveTag t * positiveTag s := by
    funext h
    apply PNat.eq
    exact (max_eq_right (Nat.mul_pos (ht h) (hs h))).trans
      (congrArg₂ Nat.mul (max_eq_right (ht h)).symm (max_eq_right (hs h)).symm)
  unfold tagChar
  rw [e,map_mul,map_mul]

theorem extract_tag (t : Tag d) (ht : ∀ h, 0 < t h) :
    ∃ f : TagField K d →ₗ[K] K, ∀ s : Tag d, (∀ h, 0 < s h) →
      f (tagChar K s) = if s = t then 1 else 0 := by
  classical
  let R := MonoidAlgebra K (PosTag d)
  let e := (IsScalarTower.toAlgHom K R (TagField K d)).toLinearMap
  have hi : Function.Injective e := IsFractionRing.injective R (TagField K d)
  obtain ⟨r,hr⟩ := LinearMap.exists_leftInverse_of_injective e (LinearMap.ker_eq_bot.mpr hi)
  let c : R →ₗ[K] K :=
    { toFun := fun x => x.coeff (positiveTag t)
      map_add' := fun x y => by rw [MonoidAlgebra.coeff_add]; rfl
      map_smul' := fun x y => by rw [MonoidAlgebra.coeff_smul]; rfl }
  refine ⟨c.comp r,?_⟩
  intro s hs
  have eq : positiveTag s = positiveTag t ↔ s = t := by
    refine ⟨fun h => ?_,fun h => congrArg _ h⟩
    ext i
    have hi' : max 1 (s i) = max 1 (t i) := congrArg PNat.val (congrFun h i)
    rwa [max_eq_right (hs i),max_eq_right (ht i)] at hi'
  let x := MonoidAlgebra.of K (PosTag d) (positiveTag s)
  change c ((r.comp e) x) = _
  rw [hr,LinearMap.id_apply]
  change (MonoidAlgebra.of K (PosTag d) (positiveTag s)).coeff (positiveTag t) = _
  rw [MonoidAlgebra.of_apply,MonoidAlgebra.coeff_single,Finsupp.single_apply,if_congr eq rfl rfl]

end FourierEndpoint.WireNetwork.Marked
