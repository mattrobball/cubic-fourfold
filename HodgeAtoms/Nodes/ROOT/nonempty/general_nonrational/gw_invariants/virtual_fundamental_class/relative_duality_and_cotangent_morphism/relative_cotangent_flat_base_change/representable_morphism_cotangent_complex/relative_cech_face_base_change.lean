module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_composition_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_diagram_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.alg_space_cotangent_base_change_cartesian_flat
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.representable_flat_induces_ringed_topos_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_pullback_flat

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "SpaceMap" m:arg =>
  HodgeAtoms.Stack.ofPresheafHom
    (InducedCategory.Hom.hom m : AlgSpace.toPresheaf.obj _ ⟶ AlgSpace.toPresheaf.obj _)

/-- In any Cartesian face square of a morphism of semisimplicial algebraic spaces whose
target face map is representable smooth, the source module pullback is exact and the
small-étale ringed-topos cotangent base-change map is invertible for the canonical
2-cell comparison. -/
@[blueprint "relative_cech_face_base_change"]
theorem relativeCechDiagramMap_face_baseChange
    {D E : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (g : D ⟶ E)
    {k n : SemiSimplexCategoryᵒᵖ} (φ : k ⟶ n)
    (hqSmooth : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Smooth) (SpaceMap (E.map φ)))
    (hcart : IsPullback (D.map φ).hom (g.app k).hom (g.app n).hom (E.map φ).hom)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf
      (structureSheafCommRing (ofAlgSpace (D.obj n)).toSchPseudofunctor)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf
      (structureSheafCommRing (ofAlgSpace (D.obj k)).toSchPseudofunctor)))] :
    let dTarget : (ofAlgSpace (D.obj n)).toSchPseudofunctor ⟶
        (ofAlgSpace (E.obj n)).toSchPseudofunctor := SpaceMap (g.app n)
    let dSource : (ofAlgSpace (D.obj k)).toSchPseudofunctor ⟶
        (ofAlgSpace (E.obj k)).toSchPseudofunctor := SpaceMap (g.app k)
    let pFace : (ofAlgSpace (D.obj k)).toSchPseudofunctor ⟶
        (ofAlgSpace (D.obj n)).toSchPseudofunctor := SpaceMap (D.map φ)
    let qFace : (ofAlgSpace (E.obj k)).toSchPseudofunctor ⟶
        (ofAlgSpace (E.obj n)).toSchPseudofunctor := SpaceMap (E.map φ)
    let hDn := algebraicSpace_isDeligneMumford (D.obj n)
    let hEn := algebraicSpace_isDeligneMumford (E.obj n)
    let hDk := algebraicSpace_isDeligneMumford (D.obj k)
    let hEk := algebraicSpace_isDeligneMumford (E.obj k)
    let rdTarget := inducedEtaleRingedToposMorphism dTarget hEn hDn
    let rdSource := inducedEtaleRingedToposMorphism dSource hEk hDk
    let rpFace := inducedEtaleRingedToposMorphism pFace hDn hDk
    let rqFace := inducedEtaleRingedToposMorphism qFace hEn hEk
    let hw : D.map φ ≫ g.app n = g.app k ≫ E.map φ := g.naturality φ
    let f₁ : (ofAlgSpace (D.obj k)).toSchPseudofunctor ⟶
        (ofAlgSpace (E.obj n)).toSchPseudofunctor := pFace.vcomp dTarget
    let f₂ : (ofAlgSpace (D.obj k)).toSchPseudofunctor ⟶
        (ofAlgSpace (E.obj n)).toSchPseudofunctor := dSource.vcomp qFace
    let e₀ : f₁ ≅ f₂ :=
      CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq
        (congrArg (fun m : D.obj k ⟶ E.obj n => m.hom) hw)
    let s₁ := etaleRingedToposCompositionIso dTarget pFace hEn hDn hDk
    let s₂ := etaleRingedToposCompositionIso qFace dSource hEn hEk hDk
    let θ := etaleRingedToposTwoCellIso hEn hDk e₀
    (Limits.PreservesFiniteLimits
        (modulePullback
          (structureSheafCommRing (ofAlgSpace (D.obj n)).toSchPseudofunctor)
          (structureSheafCommRing (ofAlgSpace (D.obj k)).toSchPseudofunctor)
          rpFace) ∧
      Limits.PreservesFiniteColimits
        (modulePullback
          (structureSheafCommRing (ofAlgSpace (D.obj n)).toSchPseudofunctor)
          (structureSheafCommRing (ofAlgSpace (D.obj k)).toSchPseudofunctor)
          rpFace)) ∧
      ∀ (δ : Sheaf.RingedToposMorphism.Iso (rdTarget.comp rpFace) (rqFace.comp rdSource)),
        (∀ A : Sheaf (etaleTopology (ofAlgSpace (E.obj n)).toSchPseudofunctor) (Type (u + 1)),
          δ.toGeometricIso.alpha.hom.app A =
            s₁.toGeometricIso.alpha.inv.app A ≫
            θ.toGeometricIso.alpha.hom.app A ≫
            s₂.toGeometricIso.alpha.hom.app A) →
        IsIso (ringedToposCotangentBaseChange.{u + 1} rdTarget rdSource rqFace rpFace δ) := by
  intro dTarget dSource pFace qFace hDn hEn hDk hEk rdTarget rdSource rpFace rqFace
    hw f₁ f₂ e₀ s₁ s₂ θ
  have hqFlat : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) qFace :=
    isRepresentableWith_flat_of_smooth hqSmooth
  have hpFlat : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) pFace :=
    isRepresentableWith_of_isPullback hcart hqFlat
  have hflatMod := representableFlat_induces_ringedToposFlat pFace hDn hDk hpFlat
  let R := structureSheafCommRing (ofAlgSpace (D.obj n)).toSchPseudofunctor
  let T := structureSheafCommRing (ofAlgSpace (D.obj k)).toSchPseudofunctor
  let α := (sheafCompose _ (forget₂ CommRingCat RingCat.{u + 1})).map rpFace.structureMap ≫
    (Functor.sheafPushforwardContinuousId RingCat.{u + 1} _).inv.app (ringCatSheaf T)
  let : (PresheafOfModules.pushforward.{u + 1} (F := 𝟭 _) α.hom).IsRightAdjoint :=
    Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
      (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 _) α.hom)
  let : (SheafOfModules.pushforward.{u + 1} (F := 𝟭 _) (J := _) (K := _) α).IsRightAdjoint :=
    (SheafOfModules.PullbackConstruction.adjunction.{u + 1}
      (F := 𝟭 _) (J := _) (K := _) α).isRightAdjoint
  have hex := (Sheaf.modulePullback_preserves_flat R T rpFace).2 hflatMod
  refine ⟨hex, fun δ hδ => ?_⟩
  exact algSpaceCotangentBaseChange_isIso_of_cartesian_flat
    (g.app n) (g.app k) (D.map φ) (E.map φ) hw hcart hqFlat δ hδ

end HodgeAtoms.Stack
