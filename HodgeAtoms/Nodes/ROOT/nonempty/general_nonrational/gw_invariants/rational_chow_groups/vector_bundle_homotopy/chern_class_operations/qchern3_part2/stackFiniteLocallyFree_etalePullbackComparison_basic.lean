module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_etalePullbackComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.etale_pullback_basic_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.etale_pullback_basic_section_eq_cast
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.etale_pullback_basic_section.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_etalePullbackComparison.api

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

private theorem stackFiniteLocallyFree_etalePullbackComparison_basic_aux
    {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
    (p : ((sectionPairFunctor g hX hX').obj V).obj.obj (op W))
    (A : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (B : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor)))
    (c : (Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism g hX hX')).obj A ⟶ B)
    (x x' : A.val.obj (op V)) (hx : x = x') (y : B.val.obj (op W))
    (b : ((Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism g hX hX')).obj
      A).val.obj (op W))
    (hb : b = etaleDirectImageCastEval g hX hX' V
      ((((Sheaf.modulePullbackDirectImageAdjunction
            (structureSheafCommRing X.toSchPseudofunctor)
            (structureSheafCommRing X'.toSchPseudofunctor)
            (inducedEtaleRingedToposMorphism g hX hX')).unit.app A).val.app (op V) x))
      W p)
    (hy : (show (sectionPairFunctor g hX hX').obj V ⟶
        (SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj B from
      (((Sheaf.modulePullbackDirectImageAdjunction
            (structureSheafCommRing X.toSchPseudofunctor)
            (structureSheafCommRing X'.toSchPseudofunctor)
            (inducedEtaleRingedToposMorphism g hX hX')).homEquiv A B c).val.app (op V)).hom
        x').hom.app (op W) p = y) :
    (c.val.app (op W)).hom b = y := by
  subst hb
  subst hx
  refine (etaleDirectImageCastEval_transpose_gen g hX hX' c V _ W p).trans ?_
  have hadj : (((Sheaf.moduleDirectImage
          (inducedEtaleRingedToposMorphism g hX hX')).map c).val.app (op V)).hom
        ((((Sheaf.modulePullbackDirectImageAdjunction
            (structureSheafCommRing X.toSchPseudofunctor)
            (structureSheafCommRing X'.toSchPseudofunctor)
            (inducedEtaleRingedToposMorphism g hX hX')).unit.app A).val.app (op V) x)) =
      (((Sheaf.modulePullbackDirectImageAdjunction
            (structureSheafCommRing X.toSchPseudofunctor)
            (structureSheafCommRing X'.toSchPseudofunctor)
            (inducedEtaleRingedToposMorphism g hX hX')).homEquiv A B c).val.app (op V)).hom x := by
    have h := (Sheaf.modulePullbackDirectImageAdjunction
      (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing X'.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism g hX hX')).homEquiv_unit A B c
    rw [h]
    rfl
  rw [hadj, etaleDirectImageCastEval_eq_cast]
  have hcast_apply : ∀ {α β γ : Type (u + 1)} (h : α = β) (f : β → γ) (g' : α → γ),
      HEq f g' → ∀ a : α, f (cast h a) = g' a := by
    intro α β γ h f g' hfg a
    cases h
    simp only [eq_of_heq hfg, cast_eq]
  exact (hcast_apply
    (inducedEtaleDirectImage_obj_eq g hX hX' B (op V))
    (fun η => η.hom.app (op W) p)
    (fun a => (show (sectionPairFunctor g hX hX').obj V ⟶
        (SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj B from
          a).hom.app (op W) p)
    HEq.rfl _).trans hy

/-- The étale pullback comparison sends a basic pullback section to the small
étale realization of its pulled-back compatible section. -/
@[blueprint "stackFiniteLocallyFree_etalePullbackComparison_basic"]
theorem stackFiniteLocallyFree_etalePullbackComparison_basic
    {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (F : StackFiniteLocallyFreeModule X)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (s : ModuleCat.sectionsSubmodule (etaleSectionsFunctor F.carrier V))
    (W : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
    (p : ((sectionPairFunctor g hX hX').obj V).obj.obj (op W)) :
    ((stackFiniteLocallyFree_etalePullbackComparison g hX hX' F).val.app (op W)).hom
        (stackFiniteLocallyFree_etalePullbackBasicSection g hX hX' F V s W p) =
      stackFiniteLocallyFree_toEtaleSection (stackFiniteLocallyFree_pullback g F) (op W)
        (stackFiniteLocallyFree_etalePullbackSection g hX hX' F V s W p) := by
  refine stackFiniteLocallyFree_etalePullbackComparison_basic_aux g hX hX' V W p
    ((SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
      (stackFiniteLocallyFree_toEtale F))
    ((SheafOfModules.restrictScalars (structureSheafComparison X').hom).obj
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g F)))
    (stackFiniteLocallyFree_etalePullbackComparison g hX hX' F)
    (cast (restrictScalars_etale_obj_eq hX F (op V)).symm
      (stackFiniteLocallyFree_toEtaleSection F (op V) s))
    (stackFiniteLocallyFree_toEtaleSection F (op V) s)
    ?_
    (stackFiniteLocallyFree_toEtaleSection (stackFiniteLocallyFree_pullback g F) (op W)
      (stackFiniteLocallyFree_etalePullbackSection g hX hX' F V s W p))
    (stackFiniteLocallyFree_etalePullbackBasicSection g hX hX' F V s W p)
    ?_
    ?_
  · exact cast_eq (restrictScalars_etale_obj_eq hX F (op V)).symm _
  · refine (stackFiniteLocallyFree_etalePullbackBasicSection_eq_cast g hX hX' F V s W p).trans ?_
    refine congrArg (fun t => etaleDirectImageCastEval g hX hX' V t W p) ?_
    exact congrArg (fun z => (((Sheaf.modulePullbackDirectImageAdjunction
          (structureSheafCommRing X.toSchPseudofunctor)
          (structureSheafCommRing X'.toSchPseudofunctor)
          (inducedEtaleRingedToposMorphism g hX hX')).unit.app
        ((SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
          (stackFiniteLocallyFree_toEtale F))).val.app (op V) z)) rfl
  · exact stackFiniteLocallyFree_etalePullbackComparison_transpose_apply g hX hX' F V s W p

end HodgeAtoms.Stack
