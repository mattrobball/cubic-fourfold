module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Over
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.structure_sheaf_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_functors_are_inverse
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_forward_preserves_localization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_scheme_chart_dense_subsite
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.structure_ring_sheaf_public.chartRealizationStructureRingPresheaf_isSheaf
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Small

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack
universe u
attribute [local instance] CategoryTheory.uliftCategory
/-- Restriction along the canonical slice and scheme-chart comparisons, with the
structure-sheaf isomorphism through the sheafification units. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence"]
def etaleSliceRingedTopos {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    let A := (ofAlgSpace U.V).toSchPseudofunctor
    let K := (etaleTopology X.toSchPseudofunctor).over U
    let L := schemeObjectSite A
    (AlgebraicSpaceEtaleObject A ≌ Over U) ×
      (Sheaf K (Type (u + 1)) ≌ Sheaf L (Type (u + 1))) ×
      (Σ e : Sheaf K CommRingCat.{u + 1} ≌ Sheaf L CommRingCat.{u + 1},
        e.functor.obj ((structureSheafCommRing X.toSchPseudofunctor).over U) ≅
          (presheafToSheaf L CommRingCat.{u + 1}).obj
            (chartRealizationStructureRingPresheaf A)) ×
      (Σ e : Sheaf K RingCat.{u + 1} ≌ Sheaf L RingCat.{u + 1},
        e.functor.obj ((structureSheaf X.toSchPseudofunctor).over U) ≅
          (sheafCompose L (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).obj
            ((presheafToSheaf L CommRingCat.{u + 1}).obj
              (chartRealizationStructureRingPresheaf A))) := by
  dsimp only
  let A := (ofAlgSpace U.V).toSchPseudofunctor
  let J := etaleTopology A
  let K := (etaleTopology X.toSchPseudofunctor).over U
  let L := schemeObjectSite A
  let F := sliceChartFunctor hX U
  let j := inducedFunctor (fun Q : SchemeChartEtaleObjectData A => Q.object)
  letI : F.IsDenseSubsite J K := private_decl% (sliceChartDense hX U)
  letI : j.IsDenseSubsite L J := schemeChartsDense U.V
  let E := ((Functor.IsDenseSubsite.sheafEquiv J K F (Type (u + 1))).symm).trans
    (Functor.IsDenseSubsite.sheafEquiv L J j (Type (u + 1))).symm
  let E₁ := (Functor.IsDenseSubsite.sheafEquiv J K F CommRingCat.{u + 1}).symm
  let E₂ := (Functor.IsDenseSubsite.sheafEquiv L J j CommRingCat.{u + 1}).symm
  let R₁ := (Functor.IsDenseSubsite.sheafEquiv J K F RingCat.{u + 1}).symm
  let R₂ := (Functor.IsDenseSubsite.sheafEquiv L J j RingCat.{u + 1}).symm
  let Oₐ := structureSheafCommRing A
  let Oₛ := (presheafToSheaf L CommRingCat.{u + 1}).obj (chartRealizationStructureRingPresheaf A)
  let Oκ := (structureSheafCommRing X.toSchPseudofunctor).over U
  have hc : Presheaf.IsSheaf (etaleTopology X.toSchPseudofunctor)
      (structurePresheaf X.toSchPseudofunctor) :=
    Presheaf.isSheaf_of_isSheaf_comp _ _ (forget₂ CommRingCat RingCat)
      (private_decl% (structurePresheaf_isSheaf X))
  have hs : Presheaf.IsSheaf L (chartRealizationStructureRingPresheaf A) :=
    Presheaf.isSheaf_of_isSheaf_comp _ _ (forget₂ CommRingCat RingCat)
      (chartRealizationStructureRingPresheaf_isSheaf U.V)
  have ha : Presheaf.IsSheaf J (structurePresheaf A) :=
    Presheaf.isSheaf_of_isSheaf_comp _ _ (forget₂ CommRingCat RingCat)
      (private_decl% (structurePresheaf_isSheaf (ofAlgSpace U.V)))
  let eX := isoSheafify _ hc
  let eA := isoSheafify _ ha
  let eS := isoSheafify _ hs
  have hPres :
      F.op ⋙ (Over.forget U).op ⋙ structurePresheaf X.toSchPseudofunctor =
        structurePresheaf A := rfl
  let θ₁ : E₁.functor.obj Oκ ≅ Oₐ := ObjectProperty.isoMk _
    (Functor.isoWhiskerLeft (F.op ⋙ (Over.forget U).op) eX.symm ≪≫ eqToIso hPres ≪≫ eA)
  let θ₂ : E₂.functor.obj Oₐ ≅ Oₛ := ObjectProperty.isoMk _
    (Functor.isoWhiskerLeft j.op eA.symm ≪≫ eS)
  let forgetR := forget₂ CommRingCat.{u + 1} RingCat.{u + 1}
  let cX := ((etaleTopology X.toSchPseudofunctor).overPullback RingCat.{u + 1} U).mapIso
    (structureSheafComparison X)
  let cA := structureSheafComparison (ofAlgSpace U.V)
  let θR₁ := R₁.functor.mapIso cX.symm ≪≫ (sheafCompose J forgetR).mapIso θ₁ ≪≫ cA
  let θR₂ := R₂.functor.mapIso cA.symm ≪≫ (sheafCompose L forgetR).mapIso θ₂
  let hInv := sliceSiteInverse hX U
  let siteEquivalence := CategoryTheory.Equivalence.mk F (sliceForgetFunctor hX U)
    hInv.choose.symm hInv.choose_spec.choose
  exact (siteEquivalence, E,
    ⟨E₁.trans E₂, E₂.functor.mapIso θ₁ ≪≫ θ₂⟩,
    ⟨R₁.trans R₂, R₂.functor.mapIso θR₁ ≪≫ θR₂⟩)

end HodgeAtoms.Stack
