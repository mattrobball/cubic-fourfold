module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nativeEtaleSingleComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.nativeZariskiLiftComplexes
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nativeEtaleSingleComparison

public noncomputable section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.SchemeEtaleZariski HodgeAtoms.Stack
open CategoryTheory.Sheaf MonoidalCategory MonoidalClosed HomologicalComplex
open scoped MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] TauCeti.SheafOfModules.monoidalPreadditive
attribute [local instance] TauCeti.SheafOfModules.monoidalCategory
attribute [local instance] TauCeti.SheafOfModules.monoidalClosed
attribute [local instance] HodgeAtoms.SchemeEtaleZariski.zariskiHasDerivedCategory

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms

/-- The native-to-étale single comparison is the pullback of the single comparison of the native
Zariski module lift, followed by the single-complex comparison of the total left pullback. -/
theorem nativeEtaleSingleComparison_eq_comp (T : Scheme.{0}) (n : ℤ) (M : T.Modules) :
    nativeEtaleSingleComparison T n M =
      (ringedToposTotalLeftPullback _ _ (etaleZariskiRingedToposMorphism T)).map
          (((nativeZariskiModuleLift T).mapDerivedCategorySingleFunctor n).hom.app M) ≫
        ringedToposSinglePullbackComparison (etaleZariskiRingedToposMorphism T) n
          ((nativeZariskiModuleLift T).obj M) := by
  delta nativeEtaleSingleComparison
  with_reducible rfl

/-- The arrow from the étale realization of the structure sheaf of a scheme to the unit of its
small étale site is the native-to-étale single comparison of the structure sheaf, followed by the
unit comparisons of the module lift and of the module pullback. -/
theorem nativeEtaleStructureSheaf_eq_single (T : Scheme.{0}) :
    letI : (modulePullback (zariskiLiftedCommRingSheaf.{0, 1} T).1
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
        (etaleZariskiRingedToposMorphism T)).Monoidal :=
      modulePullbackMonoidal (zariskiLiftedCommRingSheaf.{0, 1} T).1
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
        (etaleZariskiRingedToposMorphism T)
    nativeEtaleStructureSheaf T =
      nativeEtaleSingleComparison T 0 (SheafOfModules.unit T.ringCatSheaf) ≫
        (DerivedCategory.singleFunctor _ (0 : ℤ)).map
          ((modulePullback _ _ (etaleZariskiRingedToposMorphism T)).map
            (TauCeti.SheafOfModules.sheafificationUnitIso
              (zariskiLiftedCommRingSheaf.{0, 1} T).1).hom) ≫
        (DerivedCategory.singleFunctor _ (0 : ℤ)).map
          (Functor.OplaxMonoidal.η (modulePullback (zariskiLiftedCommRingSheaf.{0, 1} T).1
            (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
            (etaleZariskiRingedToposMorphism T))) := by
  delta nativeEtaleStructureSheaf
  with_reducible rfl

end HodgeAtoms
