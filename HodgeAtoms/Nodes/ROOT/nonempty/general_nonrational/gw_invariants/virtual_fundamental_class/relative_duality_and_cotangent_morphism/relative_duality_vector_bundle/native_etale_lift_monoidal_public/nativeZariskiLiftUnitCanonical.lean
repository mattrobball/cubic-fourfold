module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.IsCanonicalNativeZariskiLiftMonoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.nativeZariskiLiftAssembly
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.nativeZariskiLiftUnitDerived
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.nativeZariskiLiftCanonicalApi.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.nativeZariskiLiftUnitCompDiagram
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.nativeEtaleStructureSheafFormula.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.ringedToposUnitSquare
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison.api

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

namespace NativeZariskiLiftAssembly

variable (T : Scheme.{0})

/-- The unit comparison of the descended monoidal structure, solved for the localization
identification of the derived tensor unit of the lifted Zariski site. -/
theorem descendedMonoidal_η_eq :
    letI : MonoidalCategory (DerivedCategory T.Modules) := schemeDerivedMonoidal T
    letI : MonoidalCategory (DerivedCategory
        (SheafOfModules.{1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{0, 1} T).1))) :=
      derived_monoidal_structure (zariskiLiftedCommRingSheaf.{0, 1} T).1
    letI : (nativeZariskiDerivedLift T).Monoidal := descendedMonoidal T
    (nativeZariskiDerivedLift T).map (schemeDerivedTensorUnitIso T).inv ≫
      Functor.OplaxMonoidal.η (nativeZariskiDerivedLift T) =
      ((nativeZariskiModuleLift T).mapDerivedCategorySingleFunctor (0 : ℤ)).hom.app
          (𝟙_ (T.Modules)) ≫
        (DerivedCategory.singleFunctor _ (0 : ℤ)).map
          (TauCeti.SheafOfModules.sheafificationUnitIso
            (zariskiLiftedCommRingSheaf.{0, 1} T).1).hom ≫
        ((DerivedCategory.quotientCompQhIso (SheafOfModules.{1} (ringCatSheaf
          (zariskiLiftedCommRingSheaf.{0, 1} T).1))).app
            (HomologicalComplex.tensorUnit _ (ComplexShape.up ℤ))).inv := by
  letI : MonoidalCategory (DerivedCategory T.Modules) := schemeDerivedMonoidal T
  letI : MonoidalCategory (DerivedCategory
      (SheafOfModules.{1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{0, 1} T).1))) :=
    derived_monoidal_structure (zariskiLiftedCommRingSheaf.{0, 1} T).1
  letI : (nativeZariskiDerivedLift T).Monoidal := descendedMonoidal T
  have hD := descendedMonoidal_derivedUnit T
  rw [← Category.assoc, Iso.eq_comp_inv, Category.assoc]
  exact hD

/-- The unit comparisons of the descended monoidal structure and of the total left pullback to
the small étale site compose to the canonical arrow of structure sheaves. -/
theorem descendedMonoidal_η_comp_η :
    letI : MonoidalCategory (DerivedCategory T.Modules) := schemeDerivedMonoidal T
    letI : MonoidalCategory (DerivedCategory
        (SheafOfModules.{1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{0, 1} T).1))) :=
      derived_monoidal_structure (zariskiLiftedCommRingSheaf.{0, 1} T).1
    letI : (nativeZariskiDerivedLift T).Monoidal := descendedMonoidal T
    letI : MonoidalCategory (DerivedCategory (SheafOfModules.{1} (ringCatSheaf
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor)))) :=
      derived_monoidal_structure (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
    letI : (ringedToposTotalLeftPullback (zariskiLiftedCommRingSheaf.{0, 1} T).1
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
        (etaleZariskiRingedToposMorphism T)).Monoidal :=
      (pullback_symmetric_monoidal _ _ (etaleZariskiRingedToposMorphism T)).toMonoidal
    (ringedToposTotalLeftPullback _ _ (etaleZariskiRingedToposMorphism T)).map
        ((nativeZariskiDerivedLift T).map (schemeDerivedTensorUnitIso T).inv) ≫
      ((ringedToposTotalLeftPullback _ _ (etaleZariskiRingedToposMorphism T)).map
          (Functor.OplaxMonoidal.η (nativeZariskiDerivedLift T)) ≫
        Functor.OplaxMonoidal.η
          (ringedToposTotalLeftPullback (zariskiLiftedCommRingSheaf.{0, 1} T).1
            (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
            (etaleZariskiRingedToposMorphism T))) ≫
      ((DerivedCategory.quotientCompQhIso (SheafOfModules.{1} (ringCatSheaf
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor)))).app
          (HomologicalComplex.tensorUnit _ (ComplexShape.up ℤ))).hom =
    nativeEtaleStructureSheaf T := by
  letI : MonoidalCategory (DerivedCategory T.Modules) := schemeDerivedMonoidal T
  letI : MonoidalCategory (DerivedCategory
      (SheafOfModules.{1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{0, 1} T).1))) :=
    derived_monoidal_structure (zariskiLiftedCommRingSheaf.{0, 1} T).1
  letI : (nativeZariskiDerivedLift T).Monoidal := descendedMonoidal T
  letI : MonoidalCategory (DerivedCategory (SheafOfModules.{1} (ringCatSheaf
      (structureSheafCommRing (schemeStack T).toSchPseudofunctor)))) :=
    derived_monoidal_structure (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
  letI : (ringedToposTotalLeftPullback (zariskiLiftedCommRingSheaf.{0, 1} T).1
      (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
      (etaleZariskiRingedToposMorphism T)).Monoidal :=
    (pullback_symmetric_monoidal _ _ (etaleZariskiRingedToposMorphism T)).toMonoidal
  letI : (modulePullback (zariskiLiftedCommRingSheaf.{0, 1} T).1
      (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
      (etaleZariskiRingedToposMorphism T)).Monoidal := modulePullbackMonoidal _ _
        (etaleZariskiRingedToposMorphism T)
  have hDmap := congrArg (ringedToposTotalLeftPullback _ _
    (etaleZariskiRingedToposMorphism T)).map (descendedMonoidal_η_eq T)
  rw [Functor.map_comp, Functor.map_comp, Functor.map_comp] at hDmap
  have hStruct := nativeEtaleStructureSheaf_eq_single T
  rw [nativeEtaleSingleComparison_eq_comp, Category.assoc] at hStruct
  have hH := totalLeftPullback_η_single _ _ (etaleZariskiRingedToposMorphism T)
  have hnat := ringedToposSinglePullbackComparison_naturality
    (etaleZariskiRingedToposMorphism T) (0 : ℤ)
      (TauCeti.SheafOfModules.sheafificationUnitIso (zariskiLiftedCommRingSheaf.{0, 1} T).1).hom
  exact canonicalUnit_comp_calc
    (ringedToposTotalLeftPullback _ _ (etaleZariskiRingedToposMorphism T)) _ _ _ _ _ _ _ _ _ _ _ _
    hDmap hH hnat hStruct

/-- The descended monoidal structure on the native Zariski derived lift is canonical for the
unit. -/
theorem descendedMonoidal_canonicalUnit :
    IsCanonicalNativeZariskiLiftUnit T (descendedMonoidal T) := by
  rw [isCanonicalNativeZariskiLiftUnit_iff]
  exact descendedMonoidal_η_comp_η T

end NativeZariskiLiftAssembly

end HodgeAtoms
