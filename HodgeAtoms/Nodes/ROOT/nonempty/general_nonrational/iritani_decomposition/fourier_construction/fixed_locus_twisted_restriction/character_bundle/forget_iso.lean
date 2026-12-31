module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_change_group
public import HodgeAtoms.Nodes.«def».chow.torus_character_line.change_group_line.api
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.triangle.api
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.stable_range_triv_forget
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_map_forget.presentation_forget_iso.api
import HodgeAtoms.Nodes.«def».stack_layer.equivariant_unit_functor
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice_is_stack
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_projection
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.induction.change_group.api
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.mixed_torsor_canonical_map_lift
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.mixed_torsor_canonical_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_map_forget.presentation_forget_iso
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
set_option quotPrecheck false in
local notation "L" χ:max => torusCharacterLine (splitTorusOverSpecIso ℂ (ULift (Fin 1))).symm χ
set_option quotPrecheck false in

/-- Total-category identification of the classified torsors for a forgetful map with the
presentation family. -/
noncomputable def bigJFixed_characterBundleForgetIso (X : FppfSliceStack S)
    (R : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val) :
    Pseudofunctor.CoGrothendieck.map (stackActionQuotientForget T X R).left ⋙
        sliceExtensionTotalComparison (quotientSlice (T).X (Over.mk (𝟙 S))) ≅
      sliceExtensionTotalComparison (stackActionQuotientSlicePresentation T X R).1 ⋙
        (stackActionQuotientSlicePresentation T X R).2.val.functor ⋙
        Pseudofunctor.CoGrothendieck.forget
          (((torsorTotalSpace T).op ⋙ coherentEquivariantMapsFunctor T R).toPseudofunctor.comp
            (𝟭 Cat.{1, 1}).toPseudofunctor') :=
  stackActionQuotientForgetComparison X R ≪≫
    CategoryTheory.Functor.isoWhiskerLeft
      (sliceExtensionTotalComparison (stackActionQuotientSlicePresentation T X R).1)
      (stackActionQuotientSlicePresentationForgetIso T X R)

set_option backward.isDefEq.respectTransparency false in
/-- The inverse forgetful comparison maps on the base scheme to an `eqToHom`. -/
theorem bigJFixed_characterBundleForgetComparison_inv_base (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (yC : (HodgeAtoms.Nodes.«def».stack_layer.slice_extension.sliceExtension (stackActionQuotientSlicePresentation T X A).1).CoGrothendieck) :
    ∃ e, (Pseudofunctor.CoGrothendieck.forget (quotientSlice (T).X (Over.mk (𝟙 S))) ⋙
        Over.forget S).map ((stackActionQuotientForgetComparison X A).inv.app yC) =
      eqToHom e := by
  have hlift := (mixedCanonicalComparisonLifts X A yC).2
  haveI := hlift
  have hdom := IsHomLift.domain_eq
    (HodgeAtoms.Nodes.«def».stack_layer.slice_extension.totalProj
      (quotientSlice (T).X (Over.mk (𝟙 S)))) (𝟙 yC.base)
    ((stackActionQuotientForgetComparison X A).inv.app yC)
  have hcod := IsHomLift.codomain_eq
    (HodgeAtoms.Nodes.«def».stack_layer.slice_extension.totalProj
      (quotientSlice (T).X (Over.mk (𝟙 S)))) (𝟙 yC.base)
    ((stackActionQuotientForgetComparison X A).inv.app yC)
  have hfac := IsHomLift.fac
    (HodgeAtoms.Nodes.«def».stack_layer.slice_extension.totalProj
      (quotientSlice (T).X (Over.mk (𝟙 S)))) (𝟙 yC.base)
    ((stackActionQuotientForgetComparison X A).inv.app yC)
  refine ⟨hdom.trans hcod.symm, ?_⟩
  have h' := congrArg (eqToHom hdom ≫ · ≫ eqToHom hcod.symm) hfac
  simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
    Category.comp_id, Category.id_comp] using h'.symm

set_option backward.isDefEq.respectTransparency false in
/-- The inverse presentation forgetful isomorphism maps on the base scheme to an `eqToHom`. -/
theorem bigJFixed_characterBundlePresentationForgetIso_inv_base (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (x : (stackActionQuotientSlicePresentation T X A).1.CoGrothendieck) :
    ∃ e, (Pseudofunctor.CoGrothendieck.forget (quotientSlice (T).X (Over.mk (𝟙 S))) ⋙
        Over.forget S).map
        ((stackActionQuotientSlicePresentationForgetIso T X A).inv.app x) = eqToHom e :=
  ⟨_, by
    show (Over.forget S).map
        ((Pseudofunctor.CoGrothendieck.forget (quotientSlice (T).X (Over.mk (𝟙 S)))).map
          ((stackActionQuotientSlicePresentationForgetIso T X A).inv.app x)) = _
    rw [stackActionQuotientSlicePresentationForgetIso_inv_base T X A x, eqToHom_map]⟩

set_option backward.isDefEq.respectTransparency false in
/-- The forgetful total identification maps on the base scheme to an `eqToHom`. -/
theorem bigJFixed_characterBundleForgetIso_base (X : FppfSliceStack S)
    (R : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (y : (stackActionQuotient T X R).X.toSchPseudofunctor.CoGrothendieck) :
    ∃ e : (Pseudofunctor.CoGrothendieck.forget (quotientSlice (T).X (Over.mk (𝟙 S))) ⋙
        Over.forget S).obj
        ((Pseudofunctor.CoGrothendieck.map (stackActionQuotientForget T X R).left ⋙
          sliceExtensionTotalComparison (quotientSlice (T).X (Over.mk (𝟙 S)))).obj y) =
      (Pseudofunctor.CoGrothendieck.forget (quotientSlice (T).X (Over.mk (𝟙 S))) ⋙
        Over.forget S).obj
        ((sliceExtensionTotalComparison (stackActionQuotientSlicePresentation T X R).1 ⋙
          (stackActionQuotientSlicePresentation T X R).2.val.functor ⋙
          Pseudofunctor.CoGrothendieck.forget
            (((torsorTotalSpace T).op ⋙ coherentEquivariantMapsFunctor T R).toPseudofunctor.comp
              (𝟭 Cat.{1, 1}).toPseudofunctor')).obj y),
    (Pseudofunctor.CoGrothendieck.forget (quotientSlice (T).X (Over.mk (𝟙 S))) ⋙
        Over.forget S).map ((bigJFixed_characterBundleForgetIso X R).hom.app y) = eqToHom e := by
  let BG := quotientSlice (T).X (Over.mk (𝟙 S))
  let presR := stackActionQuotientSlicePresentation T X R
  let tot : BG.CoGrothendieck ⥤ Scheme :=
    Pseudofunctor.CoGrothendieck.forget BG ⋙ Over.forget S
  let t := (sliceExtensionTotalComparison presR.1).obj y
  obtain ⟨eFC, heFC⟩ := bigJFixed_characterBundleForgetComparison_inv_base X R y
  have heFC' : tot.map ((stackActionQuotientForgetComparison X R).inv.app y) = eqToHom eFC :=
    heFC
  have hhomFC : tot.map ((stackActionQuotientForgetComparison X R).hom.app y) =
      eqToHom eFC.symm := by
    have hcomp : tot.map ((stackActionQuotientForgetComparison X R).hom.app y) ≫
        tot.map ((stackActionQuotientForgetComparison X R).inv.app y) = 𝟙 _ := by
      rw [← CategoryTheory.Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id]
    rw [heFC'] at hcomp
    exact (cancel_mono (eqToHom eFC)).mp (hcomp.trans (by simp [eqToHom_trans]))
  obtain ⟨ePI, hePI⟩ := bigJFixed_characterBundlePresentationForgetIso_inv_base X R t
  have hePI' : tot.map ((stackActionQuotientSlicePresentationForgetIso T X R).inv.app t) =
      eqToHom ePI := hePI
  have hhomPI : tot.map ((stackActionQuotientSlicePresentationForgetIso T X R).hom.app t) =
      eqToHom ePI.symm := by
    have hcomp : tot.map ((stackActionQuotientSlicePresentationForgetIso T X R).hom.app t) ≫
        tot.map ((stackActionQuotientSlicePresentationForgetIso T X R).inv.app t) = 𝟙 _ := by
      rw [← CategoryTheory.Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id]
    rw [hePI'] at hcomp
    exact (cancel_mono (eqToHom ePI)).mp (hcomp.trans (by simp [eqToHom_trans]))
  have hi1app : (bigJFixed_characterBundleForgetIso X R).hom.app y =
      (stackActionQuotientForgetComparison X R).hom.app y ≫
        (stackActionQuotientSlicePresentationForgetIso T X R).hom.app t := rfl
  refine ⟨eFC.symm.trans ePI.symm, ?_⟩
  rw [hi1app, Functor.map_comp, hhomFC, hhomPI, eqToHom_trans]

end HodgeAtoms
