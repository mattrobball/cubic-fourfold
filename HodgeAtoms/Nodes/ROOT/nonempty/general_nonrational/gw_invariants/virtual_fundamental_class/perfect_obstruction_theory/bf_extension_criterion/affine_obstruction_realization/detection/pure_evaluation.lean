module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_affine_restrictions
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroFibreComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroLiftCategory
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroTestCotangentPullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.etale_associated_module_functor
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.test_glued
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.retract_direct
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.split_etale_ideal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.restriction
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.section_boundary
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.split_difference
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.split_etale_ideal.split_etale_chart_data

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».c.square_zero_thickening
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "Rep" T:max => (schemeStack T).toSchPseudofunctor
set_option quotPrecheck false in
local notation "SchemeDM" T:max =>
  (show IsDeligneMumford (schemeStack T) from
    algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T))
local notation "EtaleRing" T:max => ringCatSheaf (structureSheafCommRing (Rep T))
set_option quotPrecheck false in
local notation "GT(" R ", " e ")" =>
  ((Scheme.ΓSpecIso R).symm ≪≫ Scheme.Γ.mapIso (Iso.op e)).commRingCatIsoToRingEquiv


/-- Model one associated module by a split ideal and another by
a module on the affine thickening via restriction of scalars. -/
theorem affineObstruction_split_coefficients
    (R : CommRingCat.{u}) (U : Scheme.{u}) (eU : U ≅ Spec R) [IsAffine U]
    (E : ShortComplex (ModuleCat.{u} R)) :
    letI := etaleAssociatedModuleFunctor_preservesZeroMorphisms.{u,u} R U eU
    let M := (E.map (etaleAssociatedModuleFunctor.{u,u} R U eU)).map
      (SheafOfModules.restrictScalars (structureSheafComparison (schemeStack U)).hom)
    ∃ (T : Scheme.{u}) (_ : IsAffine T) (i : U ⟶ T) (_ : IsSquareZeroThickening i)
      (p : T ⟶ U) (_ : i ≫ p = 𝟙 U) (_ : comparisonIdeal i ≅ M.X₃)
      (R' : CommRingCat.{u}) (eT : T ≅ Spec R') (J : ModuleCat.{u} R'),
      Nonempty ((SheafOfModules.restrictScalars (structureSheafComparison (schemeStack T)).hom).obj
        ((etaleAssociatedModuleFunctor R' T eT).obj J) ≅
        (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism
          (schemeStackMap i) (SchemeDM T) (SchemeDM U))).obj M.X₁) := by
  intro M
  let : Module (MulOpposite R) E.X₃ :=
    Module.compHom E.X₃ (RingEquiv.toOpposite R).symm.toRingHom
  let : IsCentralScalar R E.X₃ := ⟨fun _ _ => rfl⟩
  let R' := CommRingCat.of (TrivSqZeroExt R E.X₃)
  let T := Spec R'
  let eT : T ≅ Spec R' := Iso.refl _
  let i : U ⟶ T := eU.hom ≫ Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom R R E.X₃).toRingHom)
  let p : T ⟶ U := Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom R E.X₃)) ≫ eU.inv
  have hi : IsSquareZeroThickening i := splitEtale_isSquareZero R U eU E.X₃
  have hp : i ≫ p = 𝟙 U := splitEtale_comp_projection R U eU E.X₃
  obtain ⟨e⟩ := comparisonIdeal_splitSquareZero_iso R U eU E.X₃
  let ρ : R' →+* R := (GT(R, eU)).symm.toRingHom.comp
    (i.appTop.hom.comp (GT(R', eT)).toRingHom)
  have hρ : ∀ x, GT(R, eU) (ρ x) = i.appTop (GT(R', eT) x) :=
    fun x => (GT(R, eU)).apply_symm_apply _
  obtain ⟨eN⟩ := affineDirectImage_restrictScalars i R' R eT eU ρ hρ E.X₁
  exact ⟨T, inferInstance, i, hi, p, hp, e, R', eT, (ModuleCat.restrictScalars ρ).obj E.X₁, ⟨eN⟩⟩

/-- A connecting map admits a universal evaluation factoring through a
scheme cotangent object, with direct image coefficients. -/
theorem affineObstruction_pure_evaluation
    {U T : Scheme.{u}} [IsAffine U] [IsAffine T]
    (i : U ⟶ T) (hi : IsSquareZeroThickening i) (p : T ⟶ U) (hp : i ≫ p = 𝟙 U)
    (S : StackInGroupoids.{u}) (q : Rep U ⟶ S.toSchPseudofunctor)
    (hS : IsAlgebraicStack S)
    (A : RelativeDmCotangentPresentation (X := schemeStack U) (S := S) q)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing U))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing T))]
    (M : ShortComplex (SheafOfModules.{u+1} (EtaleRing U))) (e : comparisonIdeal i ≅ M.X₃)
 :
    let L := A.cotangentObject (SchemeDM U) hS
    let D := DerivedCategory.singleFunctor (SheafOfModules.{u + 1} (EtaleRing U)) 0
    ∀ (hM : M.ShortExact) (d : L ⟶ D.obj M.X₃),
    ∃ (a : T ⟶ U)
      (εq : (show Rep T ⟶ S.toSchPseudofunctor from (schemeStackMap a).vcomp q) ≅ schemeStackMap p ≫ q)
      (C : RelativeDmCotangentPresentation (X := schemeStack T) (S := S) ((schemeStackMap a).vcomp q))
      (B : RelativeDmCotangentPresentation (X := schemeStack T) (S := schemeStack U) (schemeStackMap p)),
      let N := (Sheaf.moduleDirectImage
        (inducedEtaleRingedToposMorphism (schemeStackMap i) (SchemeDM T) (SchemeDM U))).obj M.X₁
      let φ := inducedEtaleRingedToposMorphism (schemeStackMap a) (SchemeDM U) (SchemeDM T)
      let P : DerivedCategory (SheafOfModules.{u + 1} (EtaleRing U)) ⥤ DerivedCategory (SheafOfModules.{u + 1} (EtaleRing T)) := Sheaf.ringedToposTotalLeftPullback _ _ φ
      let z := (RelativeDmCotangentDescent (SchemeDM U) (SchemeDM T) hS hS q
        ((schemeStackMap a).vcomp q) (schemeStackMap a) (𝟙 S.toSchPseudofunctor)
        (Bicategory.rightUnitor (a := Rep T) (b := S.toSchPseudofunctor)
          ((schemeStackMap a).vcomp q)).symm A C).val
      let u := (dmDerivedPullbackIdentityIso (schemeStack T) (SchemeDM T)).inv.app
          (C.cotangentObject (SchemeDM T) hS) ≫
        (RelativeDmCotangentDescent (SchemeDM T) (SchemeDM T) hS (SchemeDM U).isAlgebraicStack
          ((schemeStackMap a).vcomp q) (schemeStackMap p) (𝟙 (Rep T)) q
          (Bicategory.leftUnitor (a := Rep T) (b := S.toSchPseudofunctor)
            ((schemeStackMap a).vcomp q) ≪≫ εq) C B).val
      let su := (DerivedCategory.singleFunctors (SheafOfModules.{u + 1} (EtaleRing U))).shiftIso 1 (-1) 0 (by decide)
      let st := (DerivedCategory.singleFunctors (SheafOfModules.{u + 1} (EtaleRing T))).shiftIso 1 (-1) 0 (by decide)
      ∃ (v : (Sheaf.modulePullback _ _ φ).obj M.X₁ ⟶ N)
        (η : B.cotangentObject (SchemeDM T) (SchemeDM U).isAlgebraicStack ⟶
          ((DerivedCategory.singleFunctor _ 0).obj N)⟦(1 : ℤ)⟧),
        (∀ Z : SheafOfModules.{u+1} (EtaleRing U), Function.Bijective
          (fun g : Z ⟶ M.X₁ => (Sheaf.modulePullback _ _ φ).map g ≫ v)) ∧
        P.map ((d ≫ hM.singleδ) ≫ su.hom.app M.X₁) ≫ ringedToposSinglePullbackComparison φ (-1) M.X₁ ≫
          (DerivedCategory.singleFunctor _ (-1)).map v = z ≫ (u ≫ η) ≫ st.hom.app N := by
  intro L D hM d
  obtain ⟨a, ha, εq, C, B, h⟩ := affineObstruction_split_difference i hi p hp S q hS A M.X₃ e d
  refine ⟨a, εq, C, B, ?_⟩
  intro N φ P z u su st
  exact affineObstruction_section_boundary i hi a ha hM d z u h

end HodgeAtoms.Stack
