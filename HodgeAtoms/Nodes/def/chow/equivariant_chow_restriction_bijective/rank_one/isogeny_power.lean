module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import TauCeti.AlgebraicGeometry.GroupScheme.Isogeny.Basic
import HodgeAtoms.Nodes.Concepts.localized_equivariant_chow_isogeny_restriction.coefficient_ring
import Mathlib.LinearAlgebra.TensorProduct.Tower

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti
open scoped TensorProduct

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k]

local notation "S" => Spec (CommRingCat.of k)
local notation "T" => SplitTorus.groupScheme k (ULift (Fin 1))
local notation "Lat" => ULift (Fin 1) →₀ ℤ
local notation "Λ" => SplitTorus.characterGroup (ULift (Fin 1))
local notation "e₀" => (Finsupp.single (⟨0⟩ : ULift (Fin 1)) (1 : ℤ))

/-- The coordinate of a point of the one-dimensional torus after an endomorphism given by
the `n`-th power on the generating character is the `n`-th power of the coordinate. -/
theorem rankOneTorus_coordinate_power (f : Λ ⟶ Λ) (n : ℤ)
    (hn : (f.hom.hom : Multiplicative (Lat) →* Multiplicative (Lat)) (Multiplicative.ofAdd e₀) =
      Multiplicative.ofAdd (n • e₀))
    (p : (Spec (CommRingCat.of k)).asOver S ⟶ (T).X) :
    SplitTorus.schemePointsMulEquiv (R := k) (A := k)
        (p ≫ (DiagonalizableGroup.groupSchemeMap k f).hom.hom) ⟨0⟩ =
      SplitTorus.schemePointsMulEquiv (R := k) (A := k) p ⟨0⟩ ^ n := by
  have key : ∀ χ : Multiplicative (Lat) →* kˣ, χ (Multiplicative.ofAdd (n • e₀)) =
      χ (Multiplicative.ofAdd e₀) ^ n := fun χ => by rw [ofAdd_zsmul, map_zpow]
  rw [SplitTorus.schemePointsMulEquiv_eq_freeAbelianCharEquiv,
    SplitTorus.schemePointsMulEquiv_eq_freeAbelianCharEquiv,
    DiagonalizableGroup.schemePointsMulEquiv_groupSchemeMap,
    freeAbelianCharEquiv_apply, freeAbelianCharEquiv_apply, MonoidHom.comp_apply]
  exact (congrArg _ hn).trans (key _)

/-- Every homomorphism of the character group of the one-dimensional torus is a power on the
generating character. -/
theorem rankOneCharacter_power (f : Λ ⟶ Λ) :
    ∃ n : ℤ, (f.hom.hom : Multiplicative (Lat) →* Multiplicative (Lat)) (Multiplicative.ofAdd e₀) =
      Multiplicative.ofAdd (n • e₀) := by
  let x : Lat := Multiplicative.toAdd
    ((f.hom.hom : Multiplicative (Lat) →* Multiplicative (Lat)) (Multiplicative.ofAdd e₀))
  refine ⟨x ⟨0⟩, ?_⟩
  apply Multiplicative.toAdd.injective
  change x = x ⟨0⟩ • e₀
  apply Finsupp.ext
  rintro ⟨i⟩
  obtain rfl := Fin.eq_zero i
  rw [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]

/-- An isogeny of the one-dimensional torus is, up to an automorphism of the torus (the
identity or the inversion), the `n`-th power map for a positive integer `n`. -/
theorem rankOneIsogeny_power (b : T ⟶ T) (hb : GroupScheme.IsIsogeny b) :
    ∃ (φ : T ≅ T) (n : ℕ), 0 < n ∧
      ∀ p : (Spec (CommRingCat.of k)).asOver S ⟶ (T).X,
        SplitTorus.schemePointsMulEquiv (R := k) (A := k) (p ≫ (b ≫ φ.hom).hom.hom) ⟨0⟩ =
          SplitTorus.schemePointsMulEquiv (R := k) (A := k) p ⟨0⟩ ^ n := by
  let h₁ := DiagonalizableGroup.schemeFunctor_obj k (op (Λ))
  let full := DiagonalizableGroup.fullyFaithfulSchemeFunctor k
  let arrow := eqToHom h₁ ≫ b ≫ eqToHom h₁.symm
  let f : Λ ⟶ Λ := (full.preimage arrow).unop
  have hf : DiagonalizableGroup.groupSchemeMap k f = b := by
    have h := full.map_preimage arrow
    rw [DiagonalizableGroup.schemeFunctor_map] at h
    exact (cancel_epi (eqToHom h₁)).mp
      ((cancel_mono (eqToHom h₁.symm)).mp (by simpa only [Category.assoc, arrow, f] using h))
  obtain ⟨n, hn⟩ := rankOneCharacter_power f
  have hn0 : n ≠ 0 := by
    intro h
    rw [h, zero_smul] at hn
    let L : (Lat) →ₗ[ℤ] (Lat) := f.hom.hom.toAdditive.toIntLinearMap
    have hi : Function.Injective (L.baseChange ℚ) :=
      (isogenyCoefficientRing_facts (r := 1) (s := 1) f (by rw [hf]; exact hb)).1.injective
    have h0 : L e₀ = 0 := congrArg Multiplicative.toAdd hn
    have h1 : (1 : ℚ) ⊗ₜ[ℤ] (e₀ : Lat) = 0 := by
      apply hi
      rw [LinearMap.baseChange_tmul, h0, TensorProduct.tmul_zero, map_zero]
    let c : (Lat) →ₗ[ℤ] ℤ := Finsupp.lapply (⟨0⟩ : ULift (Fin 1))
    have h2 : (1 : ℚ) ⊗ₜ[ℤ] c e₀ = (0 : ℚ ⊗[ℤ] ℤ) := by
      have h3 := congrArg (LinearMap.lTensor ℚ c) h1
      rwa [LinearMap.lTensor_tmul, map_zero] at h3
    have h4 := congrArg (TensorProduct.rid ℤ ℚ) h2
    rw [TensorProduct.rid_tmul, map_zero] at h4
    have h5 : c e₀ = 1 := Finsupp.single_eq_same
    rw [h5, one_smul] at h4
    exact one_ne_zero h4
  by_cases h : 0 ≤ n
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h
    refine ⟨Iso.refl _, m, by omega, fun p => ?_⟩
    rw [Iso.refl_hom, Category.comp_id, ← hf, rankOneTorus_coordinate_power f m hn, zpow_natCast]
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -n by omega)
    let ν : Λ ⟶ Λ := FGCommGrpCat.ofHom (invMonoidHom (α := Multiplicative (Lat)))
    have hν : ν ≫ ν = 𝟙 _ := by
      apply FGCommGrpCat.hom_ext
      apply MonoidHom.ext
      intro x
      exact inv_inv (x : Multiplicative (Lat))
    have hν1 : (ν.hom.hom : Multiplicative (Lat) →* Multiplicative (Lat)) (Multiplicative.ofAdd e₀) =
        Multiplicative.ofAdd ((-1 : ℤ) • e₀) := by
      rw [neg_one_smul]
      rfl
    let v := DiagonalizableGroup.groupSchemeMap k ν
    have hv : v ≫ v = 𝟙 _ := by
      rw [← DiagonalizableGroup.groupSchemeMap_comp, hν, DiagonalizableGroup.groupSchemeMap_id]
    refine ⟨⟨v, v, hv, hv⟩, m, by omega, fun p => ?_⟩
    have hc : (b ≫ v).hom.hom = b.hom.hom ≫ v.hom.hom := rfl
    change SplitTorus.schemePointsMulEquiv (R := k) (A := k) (p ≫ (b ≫ v).hom.hom) ⟨0⟩ = _
    rw [hc, ← Category.assoc, ← hf, rankOneTorus_coordinate_power ν (-1) hν1,
      rankOneTorus_coordinate_power f n hn, ← zpow_mul, ← zpow_natCast, ← hm, mul_neg_one]

end HodgeAtoms.Stack
