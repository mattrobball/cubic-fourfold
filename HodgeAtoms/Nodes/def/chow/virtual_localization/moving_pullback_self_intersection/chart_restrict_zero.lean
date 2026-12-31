module

public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleChartMorphism
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleChartMorphism.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.chart_zero
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.universal_zero

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- If a chart morphism gives the zero linear form after restriction along an arrow of
test points, its restriction is isomorphic to a point of the zero section. -/
theorem bundle_iso_zero_of_chart_restriction {X : StackInGroupoids.{u}}
    {hX : IsDeligneMumford X} {d : ℕ} {E : StackFiniteLocallyFreeModule X}
    (V : AlgebraicVectorBundleTotalSpaceZeroSection X hX d E)
    {u : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor}
    {y : Pseudofunctor.CoGrothendieck V.total.toSchPseudofunctor}
    (a : (Pseudofunctor.CoGrothendieck.map V.proj).obj y ⟶ u)
    {S : Scheme.{u}} (z : V.total.toSchPseudofunctor.obj ⟨op S⟩)
    (f : (⟨S, z⟩ : V.total.toSchPseudofunctor.CoGrothendieck) ⟶ y)
    (h : relativeSpecSymmetricAlgebraPullbackHomEquiv
        ((FiniteLocallyFreeSheaf.toQuasicoherent u.base).obj (E.pullback u).dual)
        (Over.mk (f.base ≫ a.base))
        ((Over.homMk f.base rfl : Over.mk (f.base ≫ a.base) ⟶ Over.mk a.base) ≫
          bundleChartMorphism V a) = 0) :
    Nonempty (z ≅ (V.zero.app ⟨op S⟩).toFunctor.obj
      ((V.proj.app ⟨op S⟩).toFunctor.obj z)) := by
  let g := (Pseudofunctor.CoGrothendieck.map V.proj).map f
  have hc : bundleChartMorphism V (g ≫ a) =
      (Over.homMk g.base rfl : Over.mk (g ≫ a).base ⟶ Over.mk a.base) ≫
        bundleChartMorphism V a := by
    apply (bundleChartMorphism_eq_iff V (g ≫ a) _).mpr
    have hu := (bundleChartMorphism_eq_iff V a _).mp rfl
    exact (V.universal.2 f.op).symm.trans
      ((congrArg ((E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map g.op) hu).trans
        (map_bundleChartSection E g a (bundleChartMorphism V a)))
  apply bundle_iso_zero_of_universal_zero V z
  apply universal_zero_of_bundleChartMorphism V (g ≫ a)
  rw [hc]
  exact h

end HodgeAtoms.Stack
