module

public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleChartMorphism
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleChartMorphism.api

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Vanishing of a bundle point's linear form on a chart implies vanishing of the
universal section at that point. -/
theorem universal_zero_of_bundleChartMorphism {X : StackInGroupoids.{u}}
    {hX : IsDeligneMumford X} {d : ℕ} {E : StackFiniteLocallyFreeModule X}
    (V : AlgebraicVectorBundleTotalSpaceZeroSection X hX d E)
    {u : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor}
    {y : Pseudofunctor.CoGrothendieck V.total.toSchPseudofunctor}
    (a : (Pseudofunctor.CoGrothendieck.map V.proj).obj y ⟶ u)
    (h : relativeSpecSymmetricAlgebraPullbackHomEquiv
        ((FiniteLocallyFreeSheaf.toQuasicoherent u.base).obj (E.pullback u).dual)
        (Over.mk a.base) (bundleChartMorphism V a) = 0) :
    V.universal.1 (op y) = (0 : E.carrier.val.presheaf.obj
      (op ((Pseudofunctor.CoGrothendieck.map V.proj).obj y))) := by
  have hs : totalSpaceHomEquiv (E.pullback u) (Over.mk a.base) (bundleChartMorphism V a) = 0 := by
    rw [totalSpaceHomEquiv_apply]
    erw [h, Limits.comp_zero, Scheme.Modules.dualHomUnitEquiv_zero]
  refine ((bundleChartMorphism_eq_iff V a _).mp rfl).trans ?_
  apply (bundleChartSection_eq_iff E a _ _).mpr
  refine (Equiv.symm_apply_eq _).mpr ?_
  rw [hs]
  refine (Equiv.symm_apply_eq _).mpr ?_
  exact (map_zero ((E.pullbackIso u).hom.app (op (Over.mk a))).hom).trans
    (Scheme.Modules.unitHomEquivTop_zero _).symm

end HodgeAtoms.Stack
