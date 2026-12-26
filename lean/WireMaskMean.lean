import WireMaskCost
import WireOrbitEstimate
import WireSupportLift
import WireFieldExtension

open Finset

namespace FourierEndpoint.WireNetwork.OrbitCover

open LocalBlock Marked Spectral

variable {G X Y H J K L : Type} [Group G] [Fintype G] [Fintype X] [Fintype Y]
    [Fintype H] [Fintype J] [Field K] [DecidableEq K] [Field L] [DecidableEq L]
    {r p m : ℕ}

def DegreeLift (φ : K →* K) (r : ℕ) : Prop :=
  ∀ {X Y J : Type} [Fintype J] (Q : Matrix X J K) (A : Matrix J Y K) (t u : ℕ),
    (∀ x, nnz (Q x) ≤ t) → (∀ y, nnz (A.transpose y) ≤ u) →
    ∃ (I : Type) (_ : Fintype I) (U : Matrix X I K) (V : Matrix I Y K),
        U*V = (Q*A).map φ ∧ (∀ x, nnz (U x) ≤ t^r) ∧ (∀ y, nnz (V.transpose y) ≤ u^r)

theorem identity_lift (K : Type) [Field K] [DecidableEq K] :
    DegreeLift (MonoidHom.id K) 1 := by
  intro X Y J inst Q A t u ht hu
  exact ⟨J,inst,Q,A,rfl,by simpa,by simpa⟩

theorem indicator_lift [Fintype K] [ExpChar K p] (hp : 1 ≤ p) (hc : Fintype.card K = p^r) :
    DegreeLift (supportHom K) (r*(p-1)) := by
  intro X Y J inst Q A t u ht hu
  obtain ⟨U,V,h,hl,hr⟩ := SupportLift.from_support (M:=(Q*A).map (supportHom K))
    hp hc (fun _ _ => rfl) ht hu
  exact ⟨_,inferInstance,U,V,h,hl,hr⟩

theorem power_image_cost {φ : K →* K} (hl : DegreeLift φ r)
    (f : K →+* L) (P : Matrix X Y K)
    (B : Matrix Y Y L) (W V : Matrix H X L) (m : ℕ)
    (Q : Matrix (Fin m → X) J K) (A : Matrix J (Fin m → Y) K)
    (t u : ℕ) (hh : ∀ x y, φ ((Q*A) x y) = matrixPower m P x y)
    (ht : ∀ x, nnz (Q x) ≤ t) (hu : ∀ y, nnz (A.transpose y) ≤ u) :
    (Phi L 3 ((W*P.map f)*B*(V*P.map f).transpose)^3)^m ≤
      ((entries W:ℝ) * entries B * entries V)^m * ((u:ℝ)*t)^(2*r) := by
  obtain ⟨I,inst,U,T,he,hx,hy⟩ := hl Q A t u ht hu
  have eq : U.map f * T.map f = matrixPower m (P.map f) := by
    rw [← Matrix.map_mul, he, show (Q*A).map φ = matrixPower m P by ext; exact hh _ _]
    ext x y
    simp only [Matrix.map_apply,matrixPower,Matrix.of_apply,map_prod]
  have hv := mask_volume _ (matrixPower m B) (matrixPower m W) (matrixPower m V)
    _ _ eq (fun x => (nnz_mapField f (U x)).trans_le (hx x))
    (fun y => (nnz_mapField f (T.transpose y)).trans_le (hy y))
  rw [matrixPower_mul,matrixPower_mul,matrixPower_mul,
    show (matrixPower m (V * P.map f)).transpose = matrixPower m (V * P.map f).transpose from rfl,
    matrixPower_mul,matrixPower_price (by decide),entries_power,entries_power,entries_power] at hv
  rw [← pow_mul, mul_comm 3 m, pow_mul]
  simp only [Nat.cast_pow,← mul_pow] at hv
  rw [mul_comm 2 r,pow_mul]
  exact hv

theorem mask_mean {φ : K →* K} (hl : DegreeLift φ r) (f : K →+* L)
    (P : Matrix X Y K) (U : Orbit G X) (V : Orbit G Y)
    (act : ∀ g x y, P (U.perm g x) (V.perm g y) = P x y)
    (Q : Matrix X J K) (A : Matrix J Y K) (hh : ∀ x y, φ ((Q*A) x y) = P x y)
    (B : Matrix Y Y L) (W Z : Matrix H X L) :
    Phi L 3 ((W*P.map f)*B*(Z*P.map f).transpose)^3 *
      ((Fintype.card X:ℝ)*Fintype.card Y)^(2*r) ≤
      (entries W:ℝ) * entries B * entries Z *
        ((entries Q:ℝ) * entries A.transpose)^(2*r) := by
  let C := (entries W:ℝ) * entries B * entries Z
  have cz : 0 ≤ C := by unfold C; positivity
  let z := Phi L 3 ((W*P.map f)*B*(Z*P.map f).transpose)^3
  rcases cz.eq_or_lt with zero|pos
  · let t := Fintype.card (Fin 1 → J)
    have base : z^1 ≤ C^1 * ((t:ℝ)*t)^(2*r) :=
      power_image_cost hl f P B W Z 1 (matrixPower 1 Q) (matrixPower 1 A)
        t t (power_image hh 1) (fun _ => card_le_univ _) (fun _ => card_le_univ _)
    rw [← zero,pow_one,pow_one,zero_mul] at base
    change z * _ ≤ C * _
    rw [← zero,zero_mul]
    exact mul_nonpos_of_nonpos_of_nonneg base (by positivity)
  have bound : (z / C) * ((Fintype.card X:ℝ)*Fintype.card Y)^(2*r) ≤
      ((entries Q:ℝ) * entries A.transpose)^(2*r) := by
    apply image_mean φ U V act Q A hh
    intro m _ I _ R T l u h ht hu
    rw [div_pow,div_le_iff₀ (pow_pos pos m),mul_comm]
    exact power_image_cost hl f P B W Z m R T l u h ht hu
  rw [div_mul_eq_mul_div,div_le_iff₀ pos,mul_comm _ C] at bound
  exact bound

end FourierEndpoint.WireNetwork.OrbitCover
