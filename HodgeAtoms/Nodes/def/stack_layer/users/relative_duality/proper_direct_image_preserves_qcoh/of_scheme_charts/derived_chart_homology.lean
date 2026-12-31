module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.proper_direct_image_upper_bound.Child1
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.of_scheme_charts.chart_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.kinjective_computation
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.of_scheme_charts.slice_square_homology
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.of_scheme_charts.over_kInjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartSliceModules_isEquivalence_general
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_functors_are_inverse
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.slice_module_restriction_exact
import StacksFrontier.Homology.Injectives.KInjective.RightAdjointOfExact
import StacksFrontier.CategoryTheory.Sites.Modules.ExtensionByZeroExactnessGeneral
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SitePointStalkAdditive

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

universe u

/-- Derived base change to a cartesian étale chart, on cohomology sheaves. Let `s` be a section
pair for `f` at the chart `V` of `S` over the chart `U` of `X`, cartesian in the sense that
restricting it identifies maps into `U` with section pairs at `V`. For every `M` in `D(O_X)`
there is `M'` in `D(O_U)` (the restriction of `M` to `U`, transported to the small étale site of
`U`) whose cohomology sheaves are the transported restrictions of those of `M`, and the
transported restriction to `V` of each cohomology sheaf of `Rφ_* M` is the corresponding
cohomology sheaf of `Rγ_* M'`, where `γ` is the stack map of the space map of `s`. -/
@[blueprint "def.stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.of_scheme_charts.derived_chart_homology"]
theorem derivedChartHomology
    {X S : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X S)
    (hS : IsDeligneMumford S) (hX : IsDeligneMumford X)
    (V : AlgebraicSpaceEtaleObject S.toSchPseudofunctor)
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (s : (sectionPairPresheaf f V hS hX).obj (op U))
    (hcart : ∀ Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
      Function.Bijective (fun a : Z ⟶ U => (sectionPairPresheaf f V hS hX).map a.op s)) :
    letI : HasDerivedCategory (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) := HasDerivedCategory.standard _
    letI : HasDerivedCategory (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing S.toSchPseudofunctor))) := HasDerivedCategory.standard _
    letI : HasDerivedCategory (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (ofAlgSpace U.V).toSchPseudofunctor))) :=
      HasDerivedCategory.standard _
    letI : HasDerivedCategory (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (ofAlgSpace V.V).toSchPseudofunctor))) :=
      HasDerivedCategory.standard _
    letI : (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism f hS hX)).Additive :=
      _root_.Child1 _
    letI : (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism (algebraicSpaceStackMap s.1)
      (algebraicSpace_isDeligneMumford V.V) (algebraicSpace_isDeligneMumford U.V))).Additive :=
      _root_.Child1 _
    ∀ M : DerivedCategory (SheafOfModules.{u + 1}
        (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))),
      ∃ M' : DerivedCategory (SheafOfModules.{u + 1}
          (ringCatSheaf (structureSheafCommRing (ofAlgSpace U.V).toSchPseudofunctor))),
        (∀ j : ℤ, Nonempty ((DerivedCategory.homologyFunctor _ j).obj M' ≅
          (normalChartSliceModules hX U).obj
            (((HomologicalComplexUpToQuasiIso.homologyFunctor
              (C := SheafOfModules.{u + 1}
                (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
              (c := ComplexShape.up ℤ) j).obj M).over U))) ∧
        ∀ i : ℤ, Nonempty ((normalChartSliceModules hS V).obj
            (((HomologicalComplexUpToQuasiIso.homologyFunctor
              (C := SheafOfModules.{u + 1}
                (ringCatSheaf (structureSheafCommRing S.toSchPseudofunctor)))
              (c := ComplexShape.up ℤ) i).obj
                ((unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hS hX)).obj M)).over V) ≅
          (DerivedCategory.homologyFunctor _ i).obj
            ((unboundedTotalDirectImage (inducedEtaleRingedToposMorphism (algebraicSpaceStackMap s.1)
              (algebraicSpace_isDeligneMumford V.V) (algebraicSpace_isDeligneMumford U.V))).obj M')) := by
  intro M
  letI : HasDerivedCategory (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) :=
    HasDerivedCategory.standard _
  letI : HasDerivedCategory (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing S.toSchPseudofunctor))) :=
    HasDerivedCategory.standard _
  letI : HasDerivedCategory (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (ofAlgSpace U.V).toSchPseudofunctor))) :=
    HasDerivedCategory.standard _
  letI : HasDerivedCategory (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (ofAlgSpace V.V).toSchPseudofunctor))) :=
    HasDerivedCategory.standard _
  letI : (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism f hS hX)).Additive :=
    _root_.Child1 _
  letI : (Sheaf.moduleDirectImage
      (inducedEtaleRingedToposMorphism (algebraicSpaceStackMap s.1)
        (algebraicSpace_isDeligneMumford V.V)
        (algebraicSpace_isDeligneMumford U.V))).Additive :=
    _root_.Child1 _
  haveI : (normalChartSliceModules hX U).IsEquivalence :=
    normalChartSliceModules_isEquivalence_general hX U
  haveI : (normalChartSliceModules hS V).IsEquivalence :=
    normalChartSliceModules_isEquivalence_general hS V
  haveI haddNU : (normalChartSliceModules hX U).Additive :=
    preservesFiniteColimits_le_additiveFunctor _ _ _ inferInstance
  haveI haddNV : (normalChartSliceModules hS V).Additive :=
    preservesFiniteColimits_le_additiveFunctor _ _ _ inferInstance
  haveI hlimNU : Limits.PreservesFiniteLimits (normalChartSliceModules hX U) := inferInstance
  haveI hcolNU : Limits.PreservesFiniteColimits (normalChartSliceModules hX U) := inferInstance
  haveI hlimNV : Limits.PreservesFiniteLimits (normalChartSliceModules hS V) := inferInstance
  haveI hcolNV : Limits.PreservesFiniteColimits (normalChartSliceModules hS V) := inferInstance
  haveI : (normalChartSliceModules hX U).PreservesHomology :=
    Functor.preservesHomologyOfExact _
  haveI : (normalChartSliceModules hS V).PreservesHomology :=
    Functor.preservesHomologyOfExact _
  haveI hlimOU : Limits.PreservesFiniteLimits (SheafOfModules.overFunctor.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) U) :=
    (sliceModuleRestriction_exact.{u + 1} _ U).1.1
  haveI hlimOV : Limits.PreservesFiniteLimits (SheafOfModules.overFunctor.{u + 1} (ringCatSheaf (structureSheafCommRing S.toSchPseudofunctor)) V) :=
    (sliceModuleRestriction_exact.{u + 1} _ V).1.1
  haveI hcolOU : Limits.PreservesFiniteColimits (SheafOfModules.overFunctor.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) U) :=
    (sliceModuleRestriction_exact.{u + 1} _ U).1.2
  haveI hcolOV : Limits.PreservesFiniteColimits (SheafOfModules.overFunctor.{u + 1} (ringCatSheaf (structureSheafCommRing S.toSchPseudofunctor)) V) :=
    (sliceModuleRestriction_exact.{u + 1} _ V).1.2
  haveI haddOU : (SheafOfModules.overFunctor.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) U).Additive :=
    preservesFiniteColimits_le_additiveFunctor _ _ _ inferInstance
  haveI haddOV : (SheafOfModules.overFunctor.{u + 1} (ringCatSheaf (structureSheafCommRing S.toSchPseudofunctor)) V).Additive :=
    preservesFiniteColimits_le_additiveFunctor _ _ _ inferInstance
  haveI : (SheafOfModules.overFunctor.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) U).PreservesHomology :=
    Functor.preservesHomologyOfExact _
  haveI : (SheafOfModules.overFunctor.{u + 1} (ringCatSheaf (structureSheafCommRing S.toSchPseudofunctor)) V).PreservesHomology :=
    Functor.preservesHomologyOfExact _
  haveI : (((SheafOfModules.overFunctor.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) U)) ⋙ (normalChartSliceModules hX U)).Additive :=
    @Stacks.additive_comp _ _ _ _ _ _ _ _ _ _ _ haddOU haddNU
  haveI : (((SheafOfModules.overFunctor.{u + 1} (ringCatSheaf (structureSheafCommRing S.toSchPseudofunctor)) V)) ⋙ (normalChartSliceModules hS V)).Additive :=
    @Stacks.additive_comp _ _ _ _ _ _ _ _ _ _ _ haddOV haddNV
  haveI : Limits.PreservesFiniteLimits (((SheafOfModules.overFunctor.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) U)) ⋙ (normalChartSliceModules hX U)) :=
    @Limits.comp_preservesFiniteLimits _ _ _ _ _ _ _ _ hlimOU hlimNU
  haveI : Limits.PreservesFiniteColimits (((SheafOfModules.overFunctor.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) U)) ⋙ (normalChartSliceModules hX U)) :=
    @Limits.comp_preservesFiniteColimits _ _ _ _ _ _ _ _ hcolOU hcolNU
  haveI : Limits.PreservesFiniteLimits (((SheafOfModules.overFunctor.{u + 1} (ringCatSheaf (structureSheafCommRing S.toSchPseudofunctor)) V)) ⋙ (normalChartSliceModules hS V)) :=
    @Limits.comp_preservesFiniteLimits _ _ _ _ _ _ _ _ hlimOV hlimNV
  haveI : Limits.PreservesFiniteColimits (((SheafOfModules.overFunctor.{u + 1} (ringCatSheaf (structureSheafCommRing S.toSchPseudofunctor)) V)) ⋙ (normalChartSliceModules hS V)) :=
    @Limits.comp_preservesFiniteColimits _ _ _ _ _ _ _ _ hcolOV hcolNV
  haveI : (((SheafOfModules.overFunctor.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) U)) ⋙ (normalChartSliceModules hX U)).PreservesHomology :=
    Functor.preservesHomologyOfExact _
  haveI : (((SheafOfModules.overFunctor.{u + 1} (ringCatSheaf (structureSheafCommRing S.toSchPseudofunctor)) V)) ⋙ (normalChartSliceModules hS V)).PreservesHomology :=
    Functor.preservesHomologyOfExact _
  obtain ⟨I, i, hi, hI⟩ := unbounded_k_injective_replacement _ _
    (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))
    (DerivedCategory.Q.objPreimage M)
  haveI : CochainComplex.IsKInjective I := hI
  haveI : QuasiIso i := hi
  obtain ⟨_, _, _, _, _, _, h₁φ⟩ := kinjective_computation
    (inducedEtaleRingedToposMorphism f hS hX) (DerivedCategory.Q.objPreimage M)
  obtain ⟨_, cφ, _⟩ := h₁φ I i hi hI
  obtain ⟨c⟩ := stackProperDirectImageChartComparison f hS hX V U s hcart
  have hAI : CochainComplex.IsKInjective
      ((((SheafOfModules.overFunctor.{u + 1}
        (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) U) ⋙
        (normalChartSliceModules hX U)).mapHomologicalComplex (ComplexShape.up ℤ)).obj I) := by
    have hex := Stacks.SheafOfModules.extensionByZero_exact.{u + 1, u + 1, u + 1, u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) U
    haveI : (Stacks.SheafOfModules.extensionByZero.{u + 1, u + 1, u + 1, u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) U).Additive :=
      (Stacks.SheafOfModules.extensionByZeroAdjunction.{u + 1, u + 1, u + 1, u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) U).left_adjoint_additive
    haveI : Limits.PreservesFiniteLimits
        (Stacks.SheafOfModules.extensionByZero.{u + 1, u + 1, u + 1, u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) U) :=
      hex.1
    haveI : Limits.PreservesFiniteColimits
        (Stacks.SheafOfModules.extensionByZero.{u + 1, u + 1, u + 1, u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) U) :=
      hex.2
    have h1 := overFunctor_mapHomologicalComplex_isKInjective.{u + 1, u + 1, u + 1, u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) U I
    haveI : CochainComplex.IsKInjective
        (((SheafOfModules.overFunctor.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) U).mapHomologicalComplex (ComplexShape.up ℤ)).obj I) := h1
    have h2 := @Stacks.Injectives.isKInjective_mapHomologicalComplex_of_isEquivalence _ _ _ _ _ _ (normalChartSliceModules hX U) _ _ (((SheafOfModules.overFunctor.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) U).mapHomologicalComplex (ComplexShape.up ℤ)).obj I) h1
    haveI : CochainComplex.IsKInjective
        (((normalChartSliceModules hX U).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (((SheafOfModules.overFunctor.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) U).mapHomologicalComplex (ComplexShape.up ℤ)).obj I)) := h2
    exact @CochainComplex.isKInjective_of_iso _ _ _ _ _
      ((@Functor.mapHomologicalComplexCompIso _ _ _ _ _ _ _ _ _ _ _ _ _ (Iso.refl _)
        (inferInstance : (SheafOfModules.overFunctor.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) U).PreservesZeroMorphisms)
        (inferInstance : (normalChartSliceModules hX U).PreservesZeroMorphisms)
        (inferInstance : ((SheafOfModules.overFunctor.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) U) ⋙ (normalChartSliceModules hX U)).PreservesZeroMorphisms) (ComplexShape.up ℤ)).app I) h2
  have hiA : QuasiIso
      ((Functor.mapHomologicalComplex
        ((SheafOfModules.overFunctor.{u + 1}
          (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) U) ⋙
          (normalChartSliceModules hX U)) (ComplexShape.up ℤ)).map i) :=
    inferInstance
  obtain ⟨_, _, _, _, _, _, h₁γ⟩ := kinjective_computation
    (inducedEtaleRingedToposMorphism (algebraicSpaceStackMap s.1)
      (algebraicSpace_isDeligneMumford V.V) (algebraicSpace_isDeligneMumford U.V))
    ((((SheafOfModules.overFunctor.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) U) ⋙
      (normalChartSliceModules hX U)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (DerivedCategory.Q.objPreimage M))
  obtain ⟨_, cγ, _⟩ := h₁γ _
    ((Functor.mapHomologicalComplex
      ((SheafOfModules.overFunctor.{u + 1}
        (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) U) ⋙
        (normalChartSliceModules hX U)) (ComplexShape.up ℤ)).map i)
    hiA hAI
  refine ⟨DerivedCategory.Q.obj
    ((((SheafOfModules.overFunctor.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) U) ⋙
      (normalChartSliceModules hX U)).mapHomologicalComplex (ComplexShape.up ℤ)).obj I), ?_, ?_⟩
  · intro j
    haveI : IsIso (HomologicalComplex.homologyMap i j) :=
      (quasiIsoAt_iff_isIso_homologyMap i j).mp (hi.quasiIsoAt j)
    exact ⟨(DerivedCategory.homologyFunctorFactors _ j).app _ ≪≫
      Stacks.HomologicalComplex.mapHomologyIso I ((SheafOfModules.overFunctor.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) U) ⋙ (normalChartSliceModules hX U)) j ≪≫
      (Functor.mapIso ((SheafOfModules.overFunctor.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) U) ⋙ (normalChartSliceModules hX U)) (asIso (HomologicalComplex.homologyMap i j))).symm ≪≫
      Functor.mapIso ((SheafOfModules.overFunctor.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) U) ⋙ (normalChartSliceModules hX U))
        (((DerivedCategory.homologyFunctorFactors _ j).app _).symm ≪≫
          (DerivedCategory.homologyFunctor _ j).mapIso
            (DerivedCategory.Q.objObjPreimageIso M))⟩
  · intro i'
    haveI : IsIso (DerivedCategory.Q.map
        ((Functor.mapHomologicalComplex ((SheafOfModules.overFunctor.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) U) ⋙ (normalChartSliceModules hX U)) (ComplexShape.up ℤ)).map i)) :=
      Localization.inverts DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) _ hiA
    have step2 := sliceSquare_homologyIso (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism f hS hX)) (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism (algebraicSpaceStackMap s.1) (algebraicSpace_isDeligneMumford V.V) (algebraicSpace_isDeligneMumford U.V))) ((SheafOfModules.overFunctor.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) U) ⋙ (normalChartSliceModules hX U)) ((SheafOfModules.overFunctor.{u + 1} (ringCatSheaf (structureSheafCommRing S.toSchPseudofunctor)) V) ⋙ (normalChartSliceModules hS V)) c I i'
    exact ⟨Functor.mapIso ((SheafOfModules.overFunctor.{u + 1} (ringCatSheaf (structureSheafCommRing S.toSchPseudofunctor)) V) ⋙ (normalChartSliceModules hS V))
          ((DerivedCategory.homologyFunctor _ i').mapIso
              ((unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hS hX)).mapIso
                (DerivedCategory.Q.objObjPreimageIso M).symm) ≪≫
            (DerivedCategory.homologyFunctor _ i').mapIso cφ) ≪≫
        Functor.mapIso ((SheafOfModules.overFunctor.{u + 1} (ringCatSheaf (structureSheafCommRing S.toSchPseudofunctor)) V) ⋙ (normalChartSliceModules hS V)) ((DerivedCategory.homologyFunctorFactors _ i').app _) ≪≫
        step2 ≪≫
        ((DerivedCategory.homologyFunctorFactors _ i').app _).symm ≪≫
        (DerivedCategory.homologyFunctor _ i').mapIso cγ.symm ≪≫
        (DerivedCategory.homologyFunctor _ i').mapIso
          ((unboundedTotalDirectImage (inducedEtaleRingedToposMorphism (algebraicSpaceStackMap s.1) (algebraicSpace_isDeligneMumford V.V) (algebraicSpace_isDeligneMumford U.V))).mapIso
            (asIso (DerivedCategory.Q.map
              ((Functor.mapHomologicalComplex ((SheafOfModules.overFunctor.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) U) ⋙ (normalChartSliceModules hX U)) (ComplexShape.up ℤ)).map i))))⟩
end HodgeAtoms.Stack
