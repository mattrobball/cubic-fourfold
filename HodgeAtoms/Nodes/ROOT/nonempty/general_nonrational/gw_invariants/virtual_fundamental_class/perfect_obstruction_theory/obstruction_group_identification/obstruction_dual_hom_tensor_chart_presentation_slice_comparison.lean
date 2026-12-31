module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.of_scheme_charts.chart_comparison
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.of_scheme_charts.derived_square_kInjective
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.of_scheme_charts.over_kInjective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartSliceModules_isEquivalence_general
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.proper_direct_image_upper_bound.Child1
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.proper_direct_image_upper_bound.proper_stack_direct_image_cohomological_bound_homology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.slice_module_restriction_exact
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SitePointStalkAdditive
import StacksFrontier.CategoryTheory.Sites.Modules.ExtensionByZeroExactnessGeneral
import StacksFrontier.Homology.Injectives.KInjective.RightAdjointOfExact

public noncomputable section

open CategoryTheory Opposite CategoryTheory.Sheaf CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.SheafOfModules
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] HasDerivedCategory.standard _root_.Child1

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option linter.style.haveILetI false

universe u

/-- The derived functor on modules obtained by restricting to the slice at an étale chart
and transporting the slice modules to the chart's algebraic space. -/
noncomputable abbrev sliceChartRawDerived {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    DerivedCategory (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) ⥤
    DerivedCategory (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (ofAlgSpace U.V).toSchPseudofunctor))) := by
  classical
  let R := ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)
  let F := SheafOfModules.overFunctor.{u + 1} R U
  haveI hlimF : Limits.PreservesFiniteLimits F := (sliceModuleRestriction_exact R U).1.1
  haveI hcolF : Limits.PreservesFiniteColimits F := (sliceModuleRestriction_exact R U).1.2
  haveI haddF : F.Additive :=
    preservesFiniteColimits_le_additiveFunctor _ _ _ inferInstance
  haveI hEqN : (normalChartSliceModules hX U).IsEquivalence :=
    normalChartSliceModules_isEquivalence_general hX U
  haveI hlimN : Limits.PreservesFiniteLimits (normalChartSliceModules hX U) := inferInstance
  haveI hcolN : Limits.PreservesFiniteColimits (normalChartSliceModules hX U) := inferInstance
  haveI haddN : (normalChartSliceModules hX U).Additive :=
    preservesFiniteColimits_le_additiveFunctor _ _ _ inferInstance
  haveI hlimE : Limits.PreservesFiniteLimits (F ⋙ normalChartSliceModules hX U) :=
    @Limits.comp_preservesFiniteLimits _ _ _ _ _ _ _ _ hlimF hlimN
  haveI hcolE : Limits.PreservesFiniteColimits (F ⋙ normalChartSliceModules hX U) :=
    @Limits.comp_preservesFiniteColimits _ _ _ _ _ _ _ _ hcolF hcolN
  haveI haddE : (F ⋙ normalChartSliceModules hX U).Additive :=
    @Stacks.additive_comp _ _ _ _ _ _ _ _ _ _ _ haddF haddN
  exact (F ⋙ normalChartSliceModules hX U).mapDerivedCategory

/-- The derived functor on modules obtained by restricting to the slice at an étale chart
and transporting the slice modules to the chart's algebraic space. -/
noncomputable abbrev sliceChartDerivedFunctor {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    DerivedCategory (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) ⥤
    DerivedCategory (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (ofAlgSpace U.V).toSchPseudofunctor))) :=
  sliceChartRawDerived hX U

theorem sliceChartDerivedFunctor_eq_raw {X : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    sliceChartDerivedFunctor hX U = sliceChartRawDerived hX U :=
  rfl

/-- For a morphism `f : X → S` of Deligne–Mumford stacks and a cartesian section pair
over étale charts `U` of `X` and `V` of `S`, the unbounded derived pushforward along `f`,
restricted to the slice over `V` and transported to the chart's algebraic space, is naturally
isomorphic to the restriction to `U` and transport followed by the unbounded derived
pushforward along the induced morphism of the chart algebraic spaces. -/
theorem derivedChartDirectImageComparison
    {X S : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X S)
    (hS : IsDeligneMumford S) (hX : IsDeligneMumford X)
    (V : AlgebraicSpaceEtaleObject S.toSchPseudofunctor)
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (s : (sectionPairPresheaf f V hS hX).obj (op U))
    (hcart : ∀ Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
      Function.Bijective (fun a : Z ⟶ U => (sectionPairPresheaf f V hS hX).map a.op s)) :
    let hV : IsDeligneMumford (ofAlgSpace V.V) := algebraicSpace_isDeligneMumford V.V
    let hU : IsDeligneMumford (ofAlgSpace U.V) := algebraicSpace_isDeligneMumford U.V
    let φ : Sheaf.RingedToposMorphism (structureSheafCommRing S.toSchPseudofunctor)
        (structureSheafCommRing X.toSchPseudofunctor) :=
      inducedEtaleRingedToposMorphism f hS hX
    let φ' : Sheaf.RingedToposMorphism
        (structureSheafCommRing (ofAlgSpace V.V).toSchPseudofunctor)
        (structureSheafCommRing (ofAlgSpace U.V).toSchPseudofunctor) :=
      inducedEtaleRingedToposMorphism (algebraicSpaceStackMap s.1) hV hU
    Nonempty (
      unboundedTotalDirectImage φ ⋙ sliceChartDerivedFunctor hS V ≅
      sliceChartDerivedFunctor hX U ⋙ unboundedTotalDirectImage φ') := by
  classical
  intro hV hU φ φ'
  let RX := ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)
  let RS := ringCatSheaf (structureSheafCommRing S.toSchPseudofunctor)
  let A := SheafOfModules.{u + 1} RX
  let B := SheafOfModules.{u + 1} RS
  let A' := SheafOfModules.{u + 1}
    (ringCatSheaf (structureSheafCommRing (ofAlgSpace U.V).toSchPseudofunctor))
  let B' := SheafOfModules.{u + 1}
    (ringCatSheaf (structureSheafCommRing (ofAlgSpace V.V).toSchPseudofunctor))
  let E : A ⥤ A' :=
    SheafOfModules.overFunctor.{u + 1} RX U ⋙ normalChartSliceModules hX U
  let E' : B ⥤ B' :=
    SheafOfModules.overFunctor.{u + 1} RS V ⋙ normalChartSliceModules hS V
  let F : A ⥤ B := Sheaf.moduleDirectImage φ
  let F' : A' ⥤ B' := Sheaf.moduleDirectImage φ'
  haveI hFadd : F.Additive := _root_.Child1 φ
  haveI hF'add : F'.Additive := _root_.Child1 φ'
  have hElim : Limits.PreservesFiniteLimits
      (SheafOfModules.overFunctor.{u + 1} RX U) :=
    (sliceModuleRestriction_exact RX U).1.1
  have hEcol : Limits.PreservesFiniteColimits
      (SheafOfModules.overFunctor.{u + 1} RX U) :=
    (sliceModuleRestriction_exact RX U).1.2
  haveI hEadd : (SheafOfModules.overFunctor.{u + 1} RX U).Additive :=
    preservesFiniteColimits_le_additiveFunctor _ _ _ inferInstance
  have hE'lim : Limits.PreservesFiniteLimits
      (SheafOfModules.overFunctor.{u + 1} RS V) :=
    (sliceModuleRestriction_exact RS V).1.1
  have hE'col : Limits.PreservesFiniteColimits
      (SheafOfModules.overFunctor.{u + 1} RS V) :=
    (sliceModuleRestriction_exact RS V).1.2
  haveI hE'add : (SheafOfModules.overFunctor.{u + 1} RS V).Additive :=
    preservesFiniteColimits_le_additiveFunctor _ _ _ inferInstance
  haveI : (normalChartSliceModules hX U).IsEquivalence :=
    normalChartSliceModules_isEquivalence_general hX U
  have hNlim : Limits.PreservesFiniteLimits (normalChartSliceModules hX U) := inferInstance
  have hNcol : Limits.PreservesFiniteColimits (normalChartSliceModules hX U) := inferInstance
  haveI hNadd : (normalChartSliceModules hX U).Additive :=
    preservesFiniteColimits_le_additiveFunctor _ _ _ inferInstance
  haveI : (normalChartSliceModules hS V).IsEquivalence :=
    normalChartSliceModules_isEquivalence_general hS V
  have hN'lim : Limits.PreservesFiniteLimits (normalChartSliceModules hS V) := inferInstance
  have hN'col : Limits.PreservesFiniteColimits (normalChartSliceModules hS V) := inferInstance
  haveI hN'add : (normalChartSliceModules hS V).Additive :=
    preservesFiniteColimits_le_additiveFunctor _ _ _ inferInstance
  haveI : E.Additive := @Stacks.additive_comp _ _ _ _ _ _ _ _ _ _ _ hEadd hNadd
  haveI : E'.Additive := @Stacks.additive_comp _ _ _ _ _ _ _ _ _ _ _ hE'add hN'add
  haveI : Limits.PreservesFiniteLimits E :=
    @Limits.comp_preservesFiniteLimits _ _ _ _ _ _ _ _ hElim hNlim
  haveI : Limits.PreservesFiniteColimits E :=
    @Limits.comp_preservesFiniteColimits _ _ _ _ _ _ _ _ hEcol hNcol
  haveI : Limits.PreservesFiniteLimits E' :=
    @Limits.comp_preservesFiniteLimits _ _ _ _ _ _ _ _ hE'lim hN'lim
  haveI : Limits.PreservesFiniteColimits E' :=
    @Limits.comp_preservesFiniteColimits _ _ _ _ _ _ _ _ hE'col hN'col
  let WA := HomotopyCategory.quasiIso A (ComplexShape.up ℤ)
  let WA' := HomotopyCategory.quasiIso A' (ComplexShape.up ℤ)
  haveI hRDF : (unboundedTotalDirectImage φ).IsRightDerivedFunctor
      (unboundedTotalDirectImageComparison φ) WA :=
    unboundedTotalDirectImage_isRightDerivedFunctor φ
  haveI hRDF' : (unboundedTotalDirectImage φ').IsRightDerivedFunctor
      (unboundedTotalDirectImageComparison φ') WA' :=
    unboundedTotalDirectImage_isRightDerivedFunctor φ'
  haveI hHRDF : ((F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)).HasRightDerivedFunctor WA :=
    Functor.HasRightDerivedFunctor.mk' (RF := unboundedTotalDirectImage φ)
      (α := unboundedTotalDirectImageComparison φ) (L := DerivedCategory.Qh) (W := WA)
  haveI hHRDF' : ((F'.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)).HasRightDerivedFunctor WA' :=
    Functor.HasRightDerivedFunctor.mk' (RF := unboundedTotalDirectImage φ')
      (α := unboundedTotalDirectImageComparison φ') (L := DerivedCategory.Qh) (W := WA')
  let isoF : unboundedTotalDirectImage φ ≅
      Stacks.Homology.DerivedSquare.totalRightDerived F :=
    Functor.rightDerivedUnique (unboundedTotalDirectImage φ)
      (Stacks.Homology.DerivedSquare.totalRightDerived F)
      (unboundedTotalDirectImageComparison φ)
      (Stacks.Homology.DerivedSquare.totalRightDerivedUnit F) WA
  let isoF' : unboundedTotalDirectImage φ' ≅
      Stacks.Homology.DerivedSquare.totalRightDerived F' :=
    Functor.rightDerivedUnique (unboundedTotalDirectImage φ')
      (Stacks.Homology.DerivedSquare.totalRightDerived F')
      (unboundedTotalDirectImageComparison φ')
      (Stacks.Homology.DerivedSquare.totalRightDerivedUnit F') WA'
  obtain ⟨c⟩ := stackProperDirectImageChartComparison f hS hX V U s hcart
  have hK : ∀ I : CochainComplex A ℤ, I.IsKInjective →
      CochainComplex.IsKInjective
        ((E.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) := by
    intro I hI
    haveI : CochainComplex.IsKInjective I := hI
    let F0 := SheafOfModules.overFunctor.{u + 1} RX U
    have hex := Stacks.SheafOfModules.extensionByZero_exact.{u + 1, u + 1, u + 1, u + 1} RX U
    haveI : (Stacks.SheafOfModules.extensionByZero.{u + 1, u + 1, u + 1, u + 1} RX U).Additive :=
      (Stacks.SheafOfModules.extensionByZeroAdjunction.{u + 1, u + 1, u + 1, u + 1} RX U).left_adjoint_additive
    haveI : Limits.PreservesFiniteLimits
        (Stacks.SheafOfModules.extensionByZero.{u + 1, u + 1, u + 1, u + 1} RX U) := hex.1
    haveI : Limits.PreservesFiniteColimits
        (Stacks.SheafOfModules.extensionByZero.{u + 1, u + 1, u + 1, u + 1} RX U) := hex.2
    have h1 : CochainComplex.IsKInjective
        ((F0.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) :=
      overFunctor_mapHomologicalComplex_isKInjective.{u + 1, u + 1, u + 1, u + 1} RX U I
    haveI : CochainComplex.IsKInjective
        ((F0.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) := h1
    have h2 := @Stacks.Injectives.isKInjective_mapHomologicalComplex_of_isEquivalence _ _ _ _ _ _
      (normalChartSliceModules hX U) _ _
      ((F0.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) h1
    exact @CochainComplex.isKInjective_of_iso _ _ _ _ _
      ((@Functor.mapHomologicalComplexCompIso _ _ _ _ _ _ _ _ _ _ _ _ _ (Iso.refl _)
        (inferInstance : F0.PreservesZeroMorphisms)
        (inferInstance : (normalChartSliceModules hX U).PreservesZeroMorphisms)
        (inferInstance : (F0 ⋙ normalChartSliceModules hX U).PreservesZeroMorphisms)
        (ComplexShape.up ℤ)).app I) h2
  have hIso : IsIso (Stacks.Homology.DerivedSquare.derivedSquare c.hom) :=
    derivedSquareIsoOfKInjective (F := F) (F' := F') (E := E) (E' := E') c hK
  haveI : IsIso (Stacks.Homology.DerivedSquare.derivedSquare c.hom) := hIso
  refine ⟨Functor.isoWhiskerRight isoF E'.mapDerivedCategory ≪≫
    asIso (Stacks.Homology.DerivedSquare.derivedSquare c.hom) ≪≫
    Functor.isoWhiskerLeft E.mapDerivedCategory isoF'.symm⟩

/-- On a module placed in degree zero, the slice-chart derived functor is the
degree-zero placement of its value. -/
theorem sliceChartDerivedFunctor_obj_single
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (M : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) :
    Nonempty
      ((sliceChartDerivedFunctor hX U).obj
          ((DerivedCategory.singleFunctor (SheafOfModules.{u + 1}
            (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) 0).obj M) ≅
        (DerivedCategory.singleFunctor (SheafOfModules.{u + 1}
          (ringCatSheaf (structureSheafCommRing
            (ofAlgSpace U.V).toSchPseudofunctor))) 0).obj
          ((normalChartSliceModules hX U).obj
            ((SheafOfModules.overFunctor.{u + 1}
              (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) U).obj M))) := by
  classical
  let R := ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)
  let F := SheafOfModules.overFunctor.{u + 1} R U
  haveI hlimF : Limits.PreservesFiniteLimits F := (sliceModuleRestriction_exact R U).1.1
  haveI hcolF : Limits.PreservesFiniteColimits F := (sliceModuleRestriction_exact R U).1.2
  haveI haddF : F.Additive :=
    preservesFiniteColimits_le_additiveFunctor _ _ _ inferInstance
  haveI hEqN : (normalChartSliceModules hX U).IsEquivalence :=
    normalChartSliceModules_isEquivalence_general hX U
  haveI hlimN : Limits.PreservesFiniteLimits (normalChartSliceModules hX U) := inferInstance
  haveI hcolN : Limits.PreservesFiniteColimits (normalChartSliceModules hX U) := inferInstance
  haveI haddN : (normalChartSliceModules hX U).Additive :=
    preservesFiniteColimits_le_additiveFunctor _ _ _ inferInstance
  haveI hlimE : Limits.PreservesFiniteLimits (F ⋙ normalChartSliceModules hX U) :=
    @Limits.comp_preservesFiniteLimits _ _ _ _ _ _ _ _ hlimF hlimN
  haveI hcolE : Limits.PreservesFiniteColimits (F ⋙ normalChartSliceModules hX U) :=
    @Limits.comp_preservesFiniteColimits _ _ _ _ _ _ _ _ hcolF hcolN
  haveI haddE : (F ⋙ normalChartSliceModules hX U).Additive :=
    @Stacks.additive_comp _ _ _ _ _ _ _ _ _ _ _ haddF haddN
  have hslice : sliceChartDerivedFunctor hX U =
      (F ⋙ normalChartSliceModules hX U).mapDerivedCategory := rfl
  refine ⟨?_⟩
  rw [hslice]
  exact (Functor.mapDerivedCategorySingleFunctor (F ⋙ normalChartSliceModules hX U) 0).app M

end HodgeAtoms.Stack
