module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.frame_difference
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.differential_jet
public import Mathlib.Algebra.Category.ModuleCat.Basic

import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.lift_difference

public section
namespace HodgeAtoms.Stack
open CategoryTheory HomologicalComplex
open Stacks.ComplexShape (upIntRelNegOneZero)

/-- On a common affine chart, realize the conormal values of a representative by an actual
first-order map. The comparison with a single chosen lift is in the derived category. -/
theorem coneSpecialization_chosenJet {k R A σ : Type} [CommRing k] [CommRing R] [CommRing A]
    [Algebra k R] [Algebra k A] [Algebra.Smooth k R]
    (I J : Ideal A) (le : I ≤ J) (U V : Ideal R) (uv : U ≤ V)
    (γ : σ → R) (gen : U = Ideal.span (Set.range γ))
    (a : R →ₐ[k] A ⧸ I) (hv : V.map a.toRingHom = J.map (Ideal.Quotient.mk I))
    {C B : Type*} [Category* C] [Category* B] [Abelian C] [Abelian B]
    [HasDerivedCategory C] [HasDerivedCategory B]
    (F : C ⥤ B) [F.Additive] (L : DerivedCategory C ⥤ DerivedCategory B)
    (α : DerivedCategory.Q ⋙ L ⟶ F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    {X Y : C} (d : X ⟶ Y) [IsIso (α.app (double d upIntRelNegOneZero))]
    {M : B} {χ : L.obj (DerivedCategory.Q.obj (double d upIntRelNegOneZero)) ⟶
      (DerivedCategory.singleFunctor B (-1)).obj M} {p : F.obj X ⟶ M}
    (hp : RepresentsInDegree F L α (-1) (double d upIntRelNegOneZero) M χ
      (F.map (doubleXIso₀ d upIntRelNegOneZero).hom ≫ p))
    (G : B ⥤ ModuleCat.{1} (A ⧸ I)) [G.Additive]
    (e : G.obj M →ₗ[A ⧸ I] I.Cotangent) (s : σ → G.obj (F.obj X))
    (ω : KaehlerDifferential k R →ₛₗ[a.toRingHom] G.obj (F.obj Y))
    (hd : ∀ i, ω (KaehlerDifferential.D k R (γ i)) = (G.map (F.map d)) (s i)) :
    let b := fun i => e (G.map p (s i))
    let π := Ideal.Quotient.factorₐ k (Ideal.pow_le_self (I := I) (by decide : 2 ≠ 0))
    Submodule.span (A ⧸ I) (Set.range b) = ⊤ →
    ∀ (f : R →ₐ[k] A ⧸ I ^ 2), π.comp f = a → ∀ (q : F.obj X ⟶ M),
      RepresentsInDegree F L α (-1) (double d upIntRelNegOneZero) M χ
        (F.map (doubleXIso₀ d upIntRelNegOneZero).hom ≫ q) →
      (∀ i, I.cotangentToQuotientSquare (e (G.map q (s i))) = f (γ i)) →
    ∃ u : R →ₐ[k] A ⧸ I ^ 2, π.comp u = a ∧
      (∀ i, u (γ i) = I.cotangentToQuotientSquare (b i)) ∧
      U.map u.toRingHom = I.map (Ideal.Quotient.mk (I ^ 2)) ∧
      V.map u.toRingHom = J.map (Ideal.Quotient.mk (I ^ 2)) := by
  intro b π hb f hf q hq eq
  refine coneSpecialization_differentialJet I J le U V uv γ gen a hv b hb ?_
  intro g hg
  obtain ⟨l, hl⟩ := coneSpecialization_liftDifference I a f g hf hg
  obtain ⟨t, ht⟩ := coneSpecialization_frameDifference F L α d hp hq
  refine ⟨(e.comp (G.map t).hom).comp ω + l, fun i => ?_⟩
  rw [LinearMap.add_apply, map_add, hl, LinearMap.comp_apply, hd, LinearMap.comp_apply]
  change I.cotangentToQuotientSquare (e ((G.map (F.map d) ≫ G.map t) (s i))) + _ = _
  rw [← G.map_comp, ← ht, G.map_sub]
  change I.cotangentToQuotientSquare (e (G.map p (s i) - G.map q (s i))) + _ = _
  rw [map_sub, map_sub, eq, sub_add_sub_cancel]

end HodgeAtoms.Stack
