module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.Algebra.MvPolynomial.Expand
import StacksFrontier.AlgebraicGeometry.Variety.RationalPointsHomExt
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.piece_descriptions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points

public section

open CategoryTheory AlgebraicGeometry MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- The algebra endomorphism of a polynomial ring raising every variable to a fixed positive
power is finite. -/
theorem mvPolynomial_expand_finite {R : Type u} [CommRing R] (J : Type u) [Finite J] {n : ℕ}
    (hn : 0 < n) : (MvPolynomial.expand (R := R) (σ := J) n).toRingHom.Finite := by
  refine RingHom.IsIntegral.to_finite (fun p => ?_) ?_
  · induction p using MvPolynomial.induction_on with
    | C a =>
      have h := (MvPolynomial.expand (R := R) (σ := J) n).toRingHom.isIntegralElem_map
        (x := MvPolynomial.C a)
      have e : (MvPolynomial.expand (R := R) (σ := J) n).toRingHom (MvPolynomial.C a) =
        MvPolynomial.C a := MvPolynomial.expand_C n a
      rwa [e] at h
    | add p q hp hq => exact hp.add _ hq
    | mul_X p i hp =>
      refine hp.mul _ ?_
      refine ⟨Polynomial.X ^ n - Polynomial.C (MvPolynomial.X i),
        Polynomial.monic_X_pow_sub_C _ hn.ne', ?_⟩
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
      exact sub_eq_zero.mpr (MvPolynomial.expand_X n i).symm
  · refine RingHom.FiniteType.of_comp_finiteType (f := MvPolynomial.C) ?_
    have e : (MvPolynomial.expand (R := R) (σ := J) n).toRingHom.comp MvPolynomial.C =
        (MvPolynomial.C : R →+* MvPolynomial J R) :=
      RingHom.ext fun a => MvPolynomial.expand_C n a
    rw [e]
    rw [← MvPolynomial.algebraMap_eq]
    exact RingHom.finiteType_algebraMap.mpr inferInstance

/-- Raising all coordinates of an affine space over an affine base to a fixed positive power is
a finite surjective morphism. -/
theorem affineSpace_power_finite (R : CommRingCat.{u}) (J : Type u) [Finite J] {n : ℕ}
    (hn : 0 < n) (Φ : AffineSpace J (Spec R) ⟶ AffineSpace J (Spec R))
    (hS : Φ ≫ (AffineSpace J (Spec R) ↘ Spec R) = AffineSpace J (Spec R) ↘ Spec R)
    (hΦ : ∀ j, Φ.appTop (AffineSpace.coord (Spec R) j) = AffineSpace.coord (Spec R) j ^ n) :
    IsFinite Φ ∧ Surjective Φ := by
  let ψ : CommRingCat.of (MvPolynomial J R) ⟶ CommRingCat.of (MvPolynomial J R) :=
    CommRingCat.ofHom (MvPolynomial.expand (R := R) (σ := J) n).toRingHom
  have hψ : ψ.hom.Finite := mvPolynomial_expand_finite (R := R) J hn
  have h1 : IsFinite (Spec.map ψ) := (IsFinite.SpecMap_iff ψ).mpr hψ
  have h2 : Surjective (Spec.map ψ) :=
    ⟨hψ.to_isIntegral.comap_surjective (MvPolynomial.expand_injective hn)⟩
  have e : (AffineSpace.SpecIso J R).inv ≫ Φ = Spec.map ψ ≫ (AffineSpace.SpecIso J R).inv := by
    apply AffineSpace.hom_ext
    · rw [Category.assoc, hS, Category.assoc, AffineSpace.SpecIso_inv_over, ← Spec.map_comp]
      congr 1
      exact CommRingCat.hom_ext (RingHom.ext fun a => (MvPolynomial.expand_C n a).symm)
    · intro j
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hΦ, map_pow,
        AffineSpace.SpecIso_inv_appTop_coord, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
        AffineSpace.SpecIso_inv_appTop_coord, ← CommRingCat.comp_apply,
        ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply, ← map_pow]
      exact congrArg _ (MvPolynomial.expand_X n j).symm
  have e' : Φ = (AffineSpace.SpecIso J R).hom ≫ Spec.map ψ ≫ (AffineSpace.SpecIso J R).inv := by
    rw [← e, Iso.hom_inv_id_assoc]
  rw [e']
  exact ⟨inferInstance, inferInstance⟩

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "𝔸" J:max => (Over.mk (AffineSpace J S ↘ S) : Over S)

/-- An endomorphism of the open subset of affine space where some coordinate is nonzero, raising
all coordinates of complex points to a fixed positive power, is finite and surjective. -/
theorem puncturedAffine_power_finite {J : Type} [Finite J] {n : ℕ} (hn : 0 < n) {U : Over S}
    (ε : U ⟶ 𝔸 J) [IsOpenImmersion ε.left] [AlgebraicGeometry.IsReduced U.left]
    [LocallyOfFiniteType U.hom]
    (hU : ∀ z : ComplexPoint (𝔸 J), z.left (IsLocalRing.closedPoint ℂ) ∈ Set.range ε.left ↔
      ∃ j : J, (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
        (z.left.appTop (AffineSpace.coord S j)) ≠ 0)
    (i : U ⟶ U)
    (hi : ∀ (u : ComplexPoint U) (j : J),
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
        (((u ≫ i) ≫ ε).left.appTop (AffineSpace.coord S j)) =
      ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
        ((u ≫ ε).left.appTop (AffineSpace.coord S j))) ^ n) :
    IsFinite i.left ∧ Surjective i.left := by
  let Φ₀ : AffineSpace J S ⟶ AffineSpace J S :=
    AffineSpace.homOfVector (AffineSpace J S ↘ S) (fun j => AffineSpace.coord S j ^ n)
  have hS : Φ₀ ≫ (AffineSpace J S ↘ S) = AffineSpace J S ↘ S := AffineSpace.homOfVector_over _ _
  have hc : ∀ j, Φ₀.appTop (AffineSpace.coord S j) = AffineSpace.coord S j ^ n :=
    AffineSpace.homOfVector_appTop_coord _ _
  obtain ⟨hf, hs⟩ := affineSpace_power_finite (CommRingCat.of ℂ) J hn Φ₀ hS hc
  let Φ : 𝔸 J ⟶ 𝔸 J := Over.homMk Φ₀ hS
  have hval : ∀ (z : ComplexPoint (𝔸 J)) (j : J), (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
      ((z ≫ Φ).left.appTop (AffineSpace.coord S j)) =
      ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (z.left.appTop (AffineSpace.coord S j))) ^ n := by
    intro z j
    have h : (z ≫ Φ).left.appTop (AffineSpace.coord S j) =
        z.left.appTop (AffineSpace.coord S j) ^ n := by
      rw [Over.comp_left, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
      exact (congrArg z.left.appTop (hc j)).trans (map_pow _ _ _)
    rw [h, map_pow]
  have hcomm : i ≫ ε = ε ≫ Φ := by
    have : IsSeparated (𝔸 J).hom := inferInstanceAs (IsSeparated (AffineSpace J S ↘ S))
    have : LocallyOfFiniteType (𝔸 J).hom :=
      inferInstanceAs (LocallyOfFiniteType (AffineSpace J S ↘ S))
    apply Stacks.Varieties.overHom_ext_of_points
    intro p
    apply Over.OverMorphism.ext
    apply AffineSpace.hom_ext
    · exact (p ≫ i ≫ ε).w.trans (p ≫ ε ≫ Φ).w.symm
    · intro j
      apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom).injective
      rw [← Category.assoc, hi, ← Category.assoc, hval]
  have hpre : Φ₀ ⁻¹ᵁ ε.left.opensRange = ε.left.opensRange := by
    have : LocallyOfFiniteType (AffineSpace J S ↘ S) := inferInstance
    apply opens_eq_of_closedPoints (AffineSpace J S ↘ S)
    intro x
    obtain ⟨z, rfl⟩ := (ClosedPointAction.closedPointEquiv (AffineSpace J S ↘ S)).surjective x
    rw [ClosedPointAction.closedPointEquiv_val]
    refine (hU (z ≫ Φ)).trans (Iff.trans ?_ (hU z).symm)
    refine exists_congr fun j => ?_
    rw [hval, ne_eq, pow_eq_zero_iff hn.ne']
  have hp : IsPullback i.left ε.left ε.left Φ₀ :=
    IsOpenImmersion.isPullback i.left ε.left ε.left Φ₀
      (congrArg CommaMorphism.left hcomm).symm hpre
  exact ⟨MorphismProperty.of_isPullback (P := @IsFinite) hp.flip hf,
    MorphismProperty.of_isPullback (P := @Surjective) hp.flip hs⟩

end HodgeAtoms.Stack
