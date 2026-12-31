module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleChartMorphism
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleChartSection
import all HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleChartMorphism

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The chart morphism of the total space of a bundle at a point is `φ` exactly when the universal
section at that point is the section given by `φ`. -/
theorem bundleChartMorphism_eq_iff {X : StackInGroupoids.{u}} {hX : IsDeligneMumford X} {d : ℕ}
    {E : StackFiniteLocallyFreeModule X}
    (V : AlgebraicVectorBundleTotalSpaceZeroSection X hX d E)
    {u : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor}
    {y : Pseudofunctor.CoGrothendieck V.total.toSchPseudofunctor}
    (a : (Pseudofunctor.CoGrothendieck.map V.proj).obj y ⟶ u)
    (φ : Over.mk a.base ⟶ (MorphismProperty.Over.forget _ _ u.base).obj
      ((totalSpaceScheme u.base).obj (E.pullback u))) :
    bundleChartMorphism V a = φ ↔ V.universal.1 (op y) = bundleChartSection E a φ :=
  (bundleChartSection_eq_iff E a φ (V.universal.1 (op y))).symm.trans eq_comm

end HodgeAtoms.Stack
