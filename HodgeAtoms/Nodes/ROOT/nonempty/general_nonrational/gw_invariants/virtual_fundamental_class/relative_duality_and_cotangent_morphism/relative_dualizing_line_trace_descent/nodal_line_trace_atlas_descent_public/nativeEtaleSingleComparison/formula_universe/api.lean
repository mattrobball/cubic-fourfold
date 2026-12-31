module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nativeEtaleSingleComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_derived_pushforward_comparison.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nativeEtaleSingleComparison

public noncomputable section

open CategoryTheory AlgebraicGeometry CategoryTheory.Sheaf MonoidalCategory
open HodgeAtoms.SchemeEtaleZariski HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] TauCeti.SheafOfModules.monoidalPreadditive
attribute [local instance] TauCeti.SheafOfModules.monoidalCategory
attribute [local instance] TauCeti.SheafOfModules.monoidalClosed
attribute [local instance] HodgeAtoms.SchemeEtaleZariski.zariskiHasDerivedCategory
  nativeZariskiModuleLift_additive nativeZariskiModuleLift_preservesFiniteLimits
  nativeZariskiModuleLift_preservesFiniteColimits

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

/-- For any scheme `T` in universe `u`, degree `n`, and Zariski module `M`, the native-to-étale
single comparison is the étale pullback of the single comparison of the native Zariski module
lift, followed by the single-complex comparison of the étale-to-Zariski ringed-topos morphism. -/
theorem nativeEtaleSingleComparison_eq_comp_universe (T : Scheme.{u}) (n : ℤ) (M : T.Modules) :
    nativeEtaleSingleComparison T n M =
      (ringedToposTotalLeftPullback _ _ (etaleZariskiRingedToposMorphism T)).map
          (((nativeZariskiModuleLift T).mapDerivedCategorySingleFunctor n).hom.app M) ≫
        ringedToposSinglePullbackComparison (etaleZariskiRingedToposMorphism T) n
          ((nativeZariskiModuleLift T).obj M) := by
  delta nativeEtaleSingleComparison
  with_reducible rfl

/-- For any scheme `T` in universe `u`, the native-to-étale structure sheaf morphism is the
degree-zero native-to-étale single comparison on the structure sheaf, followed by the module
pullback of `sheafificationUnitIso` and the unit comparison of `modulePullback`. -/
theorem nativeEtaleStructureSheaf_eq_single_universe (T : Scheme.{u}) :
    letI : (modulePullback (zariskiLiftedCommRingSheaf.{u, u + 1} T).1
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
        (etaleZariskiRingedToposMorphism T)).Monoidal :=
      modulePullbackMonoidal (zariskiLiftedCommRingSheaf.{u, u + 1} T).1
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
        (etaleZariskiRingedToposMorphism T)
    nativeEtaleStructureSheaf T =
      nativeEtaleSingleComparison T 0 (SheafOfModules.unit T.ringCatSheaf) ≫
        (DerivedCategory.singleFunctor _ (0 : ℤ)).map
          ((modulePullback _ _ (etaleZariskiRingedToposMorphism T)).map
            (TauCeti.SheafOfModules.sheafificationUnitIso
              (zariskiLiftedCommRingSheaf.{u, u + 1} T).1).hom) ≫
        (DerivedCategory.singleFunctor _ (0 : ℤ)).map
          (Functor.OplaxMonoidal.η (modulePullback (zariskiLiftedCommRingSheaf.{u, u + 1} T).1
            (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
            (etaleZariskiRingedToposMorphism T))) := by
  delta nativeEtaleStructureSheaf
  with_reducible rfl

end HodgeAtoms
