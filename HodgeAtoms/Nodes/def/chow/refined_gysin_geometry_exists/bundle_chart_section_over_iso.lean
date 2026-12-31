module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleChartMorphism
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleChartSection
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleChartMorphism.api

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Transporting the base of a bundle chart morphism by an isomorphism in `Over u.base` replaces
the chart morphism by its inverse composite without changing the representing section. -/
theorem bundleChartSection_eq_over_iso_iff {X : StackInGroupoids.{u}} {hX : IsDeligneMumford X}
    {d : ℕ} {E : StackFiniteLocallyFreeModule X}
    (V : AlgebraicVectorBundleTotalSpaceZeroSection X hX d E)
    {u : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor}
    {y : Pseudofunctor.CoGrothendieck V.total.toSchPseudofunctor}
    (a : (Pseudofunctor.CoGrothendieck.map V.proj).obj y ⟶ u)
    {C : Over u.base} (e : C ≅ Over.mk a.base)
    (φ : C ⟶ (MorphismProperty.Over.forget _ _ u.base).obj
      ((totalSpaceScheme u.base).obj (E.pullback u))) :
    e.hom ≫ bundleChartMorphism V a = φ ↔
      V.universal.1 (op y) = bundleChartSection E a (e.inv ≫ φ) := by
  rw [← bundleChartMorphism_eq_iff V a (e.inv ≫ φ)]
  constructor
  · intro h
    simpa using congrArg (e.inv ≫ ·) h
  · intro h
    simpa using congrArg (e.hom ≫ ·) h

end HodgeAtoms.Stack
