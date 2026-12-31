module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_conormal_generators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.base_change_two_steps.ideal_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.conormal_end_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.truncation_base_change.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.closedMateExt
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.ringedClosedProjection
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
/-- The closed projection admits a base change map sending ideal generators to their pullbacks. -/
theorem exists_closedChartProjection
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
          hU'dm hP'dm.isAlgebraicStack I' loc') ≅ ((DerivedCategory.singleFunctor _ 0).obj M')⟦(1 : ℤ)⟧),
    isChartConormalEnd i I M model closed →
    isChartConormalEnd i' I' M' model' closed' →
    ∃ y : (Sheaf.modulePullback.{u + 1} _ _ gh).obj M ⟶ M',
    let mate := (Sheaf.modulePullbackDirectImageAdjunction _ _ gh).homEquiv M M' y
    (∀ (V : P.Opens) (x : Γ(i.ker.sheaf, V)) (x' : Γ(i'.ker.sheaf, r ⁻¹ᵁ V)),
      Scheme.Modules.Hom.app i'.ker.sheafι (r ⁻¹ᵁ V) x' =
        r.app V (Scheme.Modules.Hom.app i.ker.sheafι V x) →
      HEq (model'.hom.app (op (i' ⁻¹ᵁ (r ⁻¹ᵁ V))) (ULift.up (i'.pullbackSections i'.ker.sheaf (r ⁻¹ᵁ V) x')))
        (chartMateSection h mate (i ⁻¹ᵁ V)
          (model.hom.app (op (i ⁻¹ᵁ V)) (ULift.up (i.pullbackSections i.ker.sheaf V x))))) ∧
    let t := DerivedCategory.TStructure.t (C := SheafOfModules.{u+1} (ringCatSheaf (EtaleRing U)))
    let t' := DerivedCategory.TStructure.t (C := SheafOfModules.{u+1} (ringCatSheaf (EtaleRing U')))
    let γ := (t.truncGEπ (-1)).app _ ≫ ((t.truncGE (-1)).mapIso (schemeCotangentPresentationIso i I) ≪≫
      closed).hom ≫ (((DerivedCategory.singleFunctors _).shiftIso 1 (-1) 0 (by simp)).hom.app M)
    let γ' := (t'.truncGEπ (-1)).app _ ≫ ((t'.truncGE (-1)).mapIso (schemeCotangentPresentationIso i' I') ≪≫
      closed').hom ≫ (((DerivedCategory.singleFunctors _).shiftIso 1 (-1) 0 (by simp)).hom.app M')
    (ringedToposTotalLeftPullback.{u+1} _ _ gh).map γ ≫ ringedToposSinglePullbackComparison gh (-1) M ≫
      (DerivedCategory.singleFunctor _ (-1)).map y = ringedToposCotangentBaseChange.{u+1} gi gi' gr gh e ≫ γ' := by
  refine fun e closed closed' hc hc' => ?_
  obtain ⟨rP,b,m,c,l,hE,hb,hm,hpb,hT,hcl⟩ := (isChartConormalEnd_iff i I M model closed).mp hc
  obtain ⟨rP',b',m',c',l',hE',hb',hm',hpb',hT',hcl'⟩ :=
    (isChartConormalEnd_iff i' I' M' model' closed').mp hc'
  obtain ⟨z,hz,hd⟩ := exists_ringedClosedProjection _ _ _ _ e
    (schemeCotangentPresentationIso i I) (schemeCotangentPresentationIso i' I')
    (closed := closed) (closed' := closed') hT hT' c c' hcl hcl'
  have hg := chartConormalMate_generators w model model' e rP b m c hE hb hm hpb
    rP' b' m' c' hE' hb' hm' hpb' z hz
  refine Exists.intro ((Sheaf.modulePullback.{u+1} _ _
    (inducedEtaleRingedToposMorphism (schemeStackMap h) (SDM U) (SDM U'))).map c.inv ≫ z ≫ c'.hom) ?_
  refine And.intro ?_ ?_
  · with_reducible exact hg
  rw [conormalTruncationMap_def, conormalTruncationMap_def] at hd
  exact hd.symm

end HodgeAtoms.Stack.CotangentLocal
