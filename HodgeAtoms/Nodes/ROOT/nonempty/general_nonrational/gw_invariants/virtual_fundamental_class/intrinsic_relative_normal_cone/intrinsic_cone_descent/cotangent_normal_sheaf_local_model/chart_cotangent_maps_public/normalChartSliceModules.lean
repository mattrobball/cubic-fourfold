module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_embedding_chart
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_forward_preserves_localization
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_presheaf_is_sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image_adjunction_public.moduleDirectImage_comp_underlying
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Restriction
public import TauCeti.Algebra.Homology.DerivedCategory.KInjective
public import TauCeti.CategoryTheory.Sites.CommRingCat
public import TauCeti.CategoryTheory.Sites.Continuous

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite Bicategory TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

section

variable {X S : StackInGroupoids.{u}} {p : StackInGroupoids.Hom X S}
  (hS : IsAlgebraicStack S) (chart : RelativeConeEmbeddingChart p)
  (hU : IsDeligneMumford (schemeStack chart.U)) (hP : IsDeligneMumford (schemeStack chart.P))
  [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack chart.P)))))]
  [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack chart.U)))))]

variable (P : RelativeDmCotangentPresentation chart.toTarget)
  (U : RelativeDmCotangentPresentation (chart.toSource.vcomp p))
  (I : RelativeDmCotangentPresentation (schemeStackMap chart.i))



end


/-- Identify the structure sheaf on the small étale site of the chart with the
restriction from the slice, along the specified slice chart functor. -/
def normalChartSliceStructureIso {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    let F := sliceChartFunctor hX Z
    let J := etaleTopology X.toSchPseudofunctor
    let U := (ofAlgSpace Z.V).toSchPseudofunctor
    let K := etaleTopology U
    letI := sliceChartDense hX Z
    (F.sheafPushforwardContinuous CommRingCat.{u + 1} K (J.over Z)).obj
      ((structureSheafCommRing X.toSchPseudofunctor).over Z) ≅ structureSheafCommRing U := by
  intro F J U K
  letI := sliceChartDense hX Z
  have hXsheaf : Presheaf.IsSheaf J (structurePresheaf X.toSchPseudofunctor) :=
    Presheaf.isSheaf_of_isSheaf_comp _ _ (forget₂ CommRingCat RingCat)
      (private_decl% (structurePresheaf_isSheaf X))
  have hUsheaf : Presheaf.IsSheaf K (structurePresheaf U) :=
    Presheaf.isSheaf_of_isSheaf_comp _ _ (forget₂ CommRingCat RingCat)
      (private_decl% (structurePresheaf_isSheaf (ofAlgSpace Z.V)))
  exact ObjectProperty.isoMk _
    (Functor.isoWhiskerLeft (F.op ⋙ (Over.forget Z).op) (isoSheafify _ hXsheaf).symm ≪≫
      isoSheafify _ hUsheaf)

/-- Transport module sheaves on the stack's étale slice to the small étale site
of the chart via the canonical structure-sheaf identification. -/
def normalChartSliceModules {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    SheafOfModules.{u + 1} (ringCatSheaf ((structureSheafCommRing X.toSchPseudofunctor).over Z)) ⥤
      SheafOfModules.{u + 1}
        (ringCatSheaf (structureSheafCommRing (ofAlgSpace Z.V).toSchPseudofunctor)) := by
  let K := etaleTopology (ofAlgSpace Z.V).toSchPseudofunctor
  letI := sliceChartDense hX Z
  exact SheafOfModules.pushforward (F := sliceChartFunctor hX Z)
    ((sheafCompose K (forget₂ CommRingCat RingCat.{u + 1})).map (normalChartSliceStructureIso hX Z).inv)

set_option backward.isDefEq.respectTransparency false in
/-- The section restriction condition for an arbitrary module adjunction and
underlying direct-image identification. -/
private def normalChartMateCondition {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    let Y := ofAlgSpace Z.V
    let hY := algebraicSpace_isDeligneMumford Z.V
    let R := structureSheafCommRing X.toSchPseudofunctor
    let T := structureSheafCommRing Y.toSchPseudofunctor
    let η := inducedEtaleRingedToposMorphism Z.v hX hY
    let res := SheafOfModules.overFunctor.{u + 1} (ringCatSheaf R) Z ⋙ normalChartSliceModules hX Z
    let J := etaleTopology X.toSchPseudofunctor
    let K := etaleTopology Y.toSchPseudofunctor
    let U := SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{u + 1})
    let W := SheafOfModules.toSheaf (ringCatSheaf T) ⋙ sheafCompose K (forget AddCommGrpCat.{u + 1})
    ∀ (adj : Sheaf.modulePullback R T η ⊣ Sheaf.moduleDirectImage η)
      (typeDirectImage : Sheaf.moduleDirectImage η ⋙ U ≅ W ⋙ η.geometric.R)
      (comparison : Sheaf.modulePullback R T η ≅ res), Prop := by
  intro Y hY R T η res J K U W adj typeDirectImage comparison
  let C := sliceChartFunctor hX Z
  let pairs := sectionPairFunctor Z.v hX hY
  exact ∀ (M : SheafOfModules.{u + 1} (ringCatSheaf R))
      (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
      (W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
      (f : (C.obj W).left ⟶ V) (x : M.val.obj (op V))
      (s : (pairs.obj V).obj.obj (op W)),
    s.1 = EtaleSiteHom.φ f →
    (∀ (Q : Scheme.{u}ᵒᵖ) (z : W.V.obj.obj Q),
      HEq (((Pseudofunctor.StrongTrans.isoApp s.2.symm ⟨Q⟩).hom.toNatTrans).app
        (ULift.up (Discrete.mk z))) ((EtaleSiteHom.α f Q z).hom)) →
    let mate := adj.homEquiv M (res.obj M) (comparison.hom.app M)
    let onTypes := U.map mate ≫ typeDirectImage.hom.app (res.obj M)
    (onTypes.hom.app (op V) x).hom.app (op W) s = M.val.map f.op x


set_option backward.isDefEq.respectTransparency false in
private theorem normalChartMateCondition_intro {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    let Y := ofAlgSpace Z.V
    let hY := algebraicSpace_isDeligneMumford Z.V
    let R := structureSheafCommRing X.toSchPseudofunctor
    let T := structureSheafCommRing Y.toSchPseudofunctor
    let η := inducedEtaleRingedToposMorphism Z.v hX hY
    let res := SheafOfModules.overFunctor.{u + 1} (ringCatSheaf R) Z ⋙ normalChartSliceModules hX Z
    let J := etaleTopology X.toSchPseudofunctor
    let K := etaleTopology Y.toSchPseudofunctor
    let U := SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{u + 1})
    let W := SheafOfModules.toSheaf (ringCatSheaf T) ⋙ sheafCompose K (forget AddCommGrpCat.{u + 1})
    ∀ (adj : Sheaf.modulePullback R T η ⊣ Sheaf.moduleDirectImage η)
      (typeDirectImage : Sheaf.moduleDirectImage η ⋙ U ≅ W ⋙ η.geometric.R)
      (comparison : Sheaf.modulePullback R T η ≅ res),
    (
      let C := sliceChartFunctor hX Z
      let pairs := sectionPairFunctor Z.v hX hY
      ∀ (M : SheafOfModules.{u + 1} (ringCatSheaf R))
          (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
          (W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
          (f : (C.obj W).left ⟶ V) (x : M.val.obj (op V))
          (s : (pairs.obj V).obj.obj (op W)),
        s.1 = EtaleSiteHom.φ f →
        (∀ (Q : Scheme.{u}ᵒᵖ) (z : W.V.obj.obj Q),
          HEq (((Pseudofunctor.StrongTrans.isoApp s.2.symm ⟨Q⟩).hom.toNatTrans).app
            (ULift.up (Discrete.mk z))) ((EtaleSiteHom.α f Q z).hom)) →
        let mate := adj.homEquiv M (res.obj M) (comparison.hom.app M)
        let onTypes := U.map mate ≫ typeDirectImage.hom.app (res.obj M)
        (onTypes.hom.app (op V) x).hom.app (op W) s = M.val.map f.op x) → normalChartMateCondition hX Z adj typeDirectImage comparison := by
  intro Y hY R T η res J K U W adj typeDirectImage comparison h
  exact h

set_option backward.isDefEq.respectTransparency false in
private theorem normalChartMateCondition_elim {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    let Y := ofAlgSpace Z.V
    let hY := algebraicSpace_isDeligneMumford Z.V
    let R := structureSheafCommRing X.toSchPseudofunctor
    let T := structureSheafCommRing Y.toSchPseudofunctor
    let η := inducedEtaleRingedToposMorphism Z.v hX hY
    let res := SheafOfModules.overFunctor.{u + 1} (ringCatSheaf R) Z ⋙ normalChartSliceModules hX Z
    let J := etaleTopology X.toSchPseudofunctor
    let K := etaleTopology Y.toSchPseudofunctor
    let U := SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{u + 1})
    let W := SheafOfModules.toSheaf (ringCatSheaf T) ⋙ sheafCompose K (forget AddCommGrpCat.{u + 1})
    ∀ (adj : Sheaf.modulePullback R T η ⊣ Sheaf.moduleDirectImage η)
      (typeDirectImage : Sheaf.moduleDirectImage η ⋙ U ≅ W ⋙ η.geometric.R)
      (comparison : Sheaf.modulePullback R T η ≅ res),
    normalChartMateCondition hX Z adj typeDirectImage comparison →
  let C := sliceChartFunctor hX Z
  let pairs := sectionPairFunctor Z.v hX hY
  ∀ (M : SheafOfModules.{u + 1} (ringCatSheaf R))
      (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
      (W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
      (f : (C.obj W).left ⟶ V) (x : M.val.obj (op V))
      (s : (pairs.obj V).obj.obj (op W)),
    s.1 = EtaleSiteHom.φ f →
    (∀ (Q : Scheme.{u}ᵒᵖ) (z : W.V.obj.obj Q),
      HEq (((Pseudofunctor.StrongTrans.isoApp s.2.symm ⟨Q⟩).hom.toNatTrans).app
        (ULift.up (Discrete.mk z))) ((EtaleSiteHom.α f Q z).hom)) →
    let mate := adj.homEquiv M (res.obj M) (comparison.hom.app M)
    let onTypes := U.map mate ≫ typeDirectImage.hom.app (res.obj M)
    (onTypes.hom.app (op V) x).hom.app (op W) s = M.val.map f.op x := by
  intro Y hY R T η res J K U W adj typeDirectImage comparison h
  exact h


set_option backward.isDefEq.respectTransparency false in
/-- The comparison with the small étale pullback is normalized by the adjunction:
on a section pair, the adjoint takes a section to its restriction along the
corresponding arrow out of the composite chart. -/
@[no_expose] def normalChartModulePullbackComparison {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    let Y := ofAlgSpace Z.V
    let hY := algebraicSpace_isDeligneMumford Z.V
    let R := structureSheafCommRing X.toSchPseudofunctor
    let T := structureSheafCommRing Y.toSchPseudofunctor
    let η := inducedEtaleRingedToposMorphism Z.v hX hY
    let res := SheafOfModules.overFunctor.{u + 1} (ringCatSheaf R) Z ⋙ normalChartSliceModules hX Z
    ∀ (_ : Sheaf.modulePullback R T η ≅ res), Prop := by
  intro Y hY R T η res comparison
  let J := etaleTopology X.toSchPseudofunctor
  let K := etaleTopology Y.toSchPseudofunctor
  let U := SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{u + 1})
  let adj := Sheaf.modulePullbackDirectImageAdjunction R T η
  let typeDirectImage := eqToIso (Sheaf.moduleDirectImage_comp_underlying η)
  let C := sliceChartFunctor hX Z
  let pairs := sectionPairFunctor Z.v hX hY
  exact normalChartMateCondition hX Z adj typeDirectImage comparison

set_option backward.isDefEq.respectTransparency false in
/-- Derive the specified ordinary étale comparison on the slice and the chart,
using the derived pullback comparison on cochain representatives. -/
@[no_expose] def normalChartDerivedPullbackComparison {X : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    let R := structureSheafCommRing X.toSchPseudofunctor
    let Y := ofAlgSpace Z.V
    let T := structureSheafCommRing Y.toSchPseudofunctor
    let A := SheafOfModules.{u + 1} (ringCatSheaf R)
    let B := SheafOfModules.{u + 1} (ringCatSheaf (R.over Z))
    let E := SheafOfModules.{u + 1} (ringCatSheaf T)
    let res : A ⥤ B := SheafOfModules.overFunctor (ringCatSheaf R) Z
    let chart := normalChartSliceModules hX Z
    ∀ [HasDerivedCategory.{u + 1} A] [HasDerivedCategory.{u + 1} B] [HasDerivedCategory.{u + 1} E]
      [PreservesFiniteLimits res] [PreservesFiniteColimits res] [res.Additive]
      [PreservesFiniteLimits chart] [PreservesFiniteColimits chart] [chart.Additive],
      (dmStackDerivedPullback Z.v hX (algebraicSpace_isDeligneMumford Z.V) ≅
        res.mapDerivedCategory ⋙ chart.mapDerivedCategory) → Prop := by
  intro R Y T A B E res chart locA locB locE hResLim hResColim hResAdd hChartLim hChartColim hChartAdd e
  let η := inducedEtaleRingedToposMorphism Z.v hX (algebraicSpace_isDeligneMumford Z.V)
  let pull := Sheaf.modulePullback R T η
  letI : pull.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R T η).choose
  let shape := ComplexShape.up ℤ
  exact ∃ ordinary : pull ≅ res ⋙ chart,
    normalChartModulePullbackComparison hX Z ordinary ∧
    ∀ K : CochainComplex A ℤ,
      e.hom.app (DerivedCategory.Q.obj K) ≫
        chart.mapDerivedCategory.map (res.mapDerivedCategoryFactors.hom.app K) ≫
        chart.mapDerivedCategoryFactors.hom.app ((res.mapHomologicalComplex shape).obj K) =
      (Sheaf.ringedToposPullbackCochainComparison R T η).app K ≫
        DerivedCategory.Q.map ((NatIso.mapHomologicalComplex ordinary shape).hom.app K)

end HodgeAtoms.Stack
