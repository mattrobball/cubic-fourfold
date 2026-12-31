module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.existsClosedProjection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.closedGenerator
public section

namespace HodgeAtoms.Stack.CotangentLocal

open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

attribute [local instance 1100] CategoryTheory.Limits.hasFiniteLimits_of_hasCountableLimits
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false


local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "EtaleRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))
local notation "εP" X:arg => etaleZariskiRingedToposMorphism X

attribute [local irreducible] etaleZariskiRingedToposMorphism inducedEtaleRingedToposMorphism

attribute [-instance] instHasWeakSheafifyAddCommGrpCat_hodgeAtoms
attribute [local irreducible] Sheaf.modulePullback Sheaf.modulePullbackDirectImageAdjunction
set_option cleanup.letToHave false
open scoped AlgebraicGeometry
attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison in
/-- Base change of the closed projection for a map whose mate induces the conormal map on sections. -/
theorem closedChartProjection_baseChange
    {U P U' P' : Scheme.{u}} {i : U ⟶ P} {i' : U' ⟶ P'} {h : U' ⟶ U}
    {r : P' ⟶ P} [IsClosedImmersion i] [IsClosedImmersion i'] (w : i' ≫ r = h ≫ i)
    {M : SheafOfModules.{u+1} (ringCatSheaf (structureSheafCommRing (schemeStack U).toSchPseudofunctor))}
    {M' : SheafOfModules.{u+1} (ringCatSheaf (structureSheafCommRing (schemeStack U').toSchPseudofunctor))}
    (model : uliftModulePresheaf.{u + 1} U.ringCatSheaf.obj ((Scheme.Modules.pullback i).obj i.ker.sheaf).val ≅
      schemeEtaleZariskiModulePresheaf U M)
    (model' : uliftModulePresheaf.{u + 1} U'.ringCatSheaf.obj
      ((Scheme.Modules.pullback i').obj i'.ker.sheaf).val ≅ schemeEtaleZariskiModulePresheaf U' M')
    [loc : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing U)))]
    [loc' : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing U')))]
    (I : RelativeDmCotangentPresentation (schemeStackMap i))
    (I' : RelativeDmCotangentPresentation (schemeStackMap i')) :
    let hPdm := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)
    let hUdm := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)
    let hP'dm := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')
    let hU'dm := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U')
    let gi := inducedEtaleRingedToposMorphism (schemeStackMap i) hPdm hUdm
    let gi' := inducedEtaleRingedToposMorphism (schemeStackMap i') hP'dm hU'dm
    let gr := inducedEtaleRingedToposMorphism (schemeStackMap r) hPdm hP'dm
    let gh := inducedEtaleRingedToposMorphism (schemeStackMap h) hUdm hU'dm
    ∀ (e : RingedToposMorphism.Iso (gi.comp gh) (gr.comp gi'))
      (closed : (DerivedCategory.TStructure.t.truncGE (-1)).obj
        (@RelativeDmCotangentPresentation.cotangentObject (schemeStack U) (schemeStack P) _
          hUdm hPdm.isAlgebraicStack I loc) ≅ ((DerivedCategory.singleFunctor _ 0).obj M)⟦(1 : ℤ)⟧)
      (closed' : (DerivedCategory.TStructure.t.truncGE (-1)).obj
        (@RelativeDmCotangentPresentation.cotangentObject (schemeStack U') (schemeStack P') _
          hU'dm hP'dm.isAlgebraicStack I' loc') ≅ ((DerivedCategory.singleFunctor _ 0).obj M')⟦(1 : ℤ)⟧)
      (k : (modulePullback.{u+1} _ _ gh).obj M ⟶ M'),
    isChartConormalEnd i I M model closed →
    isChartConormalEnd i' I' M' model' closed' →
    let f := (Scheme.Modules.pullback h).map i.conormalObjIsoPullbackKer.inv ≫
      conormalSquareMap w ≫ i'.conormalObjIsoPullbackKer.hom
    let mate := (modulePullbackDirectImageAdjunction.{u+1} _ _ gh).homEquiv M M' k
    (∀ (W : U.Opens) (s : Γ((Scheme.Modules.pullback i).obj i.ker.sheaf, W)),
      model'.hom.app (op (h ⁻¹ᵁ W)) (ULift.up (f.app _ (h.pullbackSections _ W s))) =
        chartMateSection h mate W (model.hom.app (op W) (ULift.up s))) →
    let t := DerivedCategory.TStructure.t (C := SheafOfModules.{u+1} (ringCatSheaf (EtaleRing U)))
    let t' := DerivedCategory.TStructure.t (C := SheafOfModules.{u+1} (ringCatSheaf (EtaleRing U')))
    let γ := (t.truncGEπ (-1)).app _ ≫ ((t.truncGE (-1)).mapIso (schemeCotangentPresentationIso i I) ≪≫
      closed).hom ≫ (((DerivedCategory.singleFunctors _).shiftIso 1 (-1) 0 (by simp)).hom.app M)
    let γ' := (t'.truncGEπ (-1)).app _ ≫ ((t'.truncGE (-1)).mapIso (schemeCotangentPresentationIso i' I') ≪≫
      closed').hom ≫ (((DerivedCategory.singleFunctors _).shiftIso 1 (-1) 0 (by simp)).hom.app M')
    (ringedToposTotalLeftPullback.{u+1} _ _ gh).map γ ≫ ringedToposSinglePullbackComparison gh (-1) M ≫
      (DerivedCategory.singleFunctor _ (-1)).map k = ringedToposCotangentBaseChange.{u+1} gi gi' gr gh e ≫ γ' := by
  refine fun e closed closed' k hc hc' hs => ?_
  refine (exists_closedChartProjection w model model' I I' e closed closed' hc hc').elim fun y H => ?_
  have hk : k = y := closedChartMate_of_generators w model model' I closed hc k y hs H.1
  subst y
  exact H.2

end HodgeAtoms.Stack.CotangentLocal
