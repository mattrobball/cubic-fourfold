module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.etale_pullback_basic_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.etale_pullback_basic_section_eq_cast
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.etale_pullback_basic_section.api

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The basic pullback section of a finite locally free stack module agrees with
the étale section pullback of its corresponding small étale section. -/
theorem stackFiniteLocallyFree_etalePullbackBasicSection_eq_etaleSectionPullbackPub
    {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (N : StackFiniteLocallyFreeModule X)
    (Z₁ : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (t : ModuleCat.sectionsSubmodule (etaleSectionsFunctor N.carrier Z₁))
    (Z₂ : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
    (u : (sectionPairPresheaf g Z₁ hX hX').obj (op Z₂)) :
    stackFiniteLocallyFree_etalePullbackBasicSection g hX hX' N Z₁ t Z₂ u =
      etaleSectionPullbackPub g hX hX'
        ((SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
          (stackFiniteLocallyFree_toEtale N))
        Z₁ Z₂ u
        (show ((SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
          (stackFiniteLocallyFree_toEtale N)).val.obj (op Z₁) from
          stackFiniteLocallyFree_toEtaleSection N (op Z₁) t) := by
  have h1_aux :
      ∀ (A : SheafOfModules.{u + 1}
          (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
        (x x' : A.val.obj (op Z₁)) (_hx : x = x')
        (b : ((Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism g hX hX')).obj
          A).val.obj (op Z₂))
        (_hb : b = etaleDirectImageCastEval g hX hX' Z₁
          ((((Sheaf.modulePullbackDirectImageAdjunction
                (structureSheafCommRing X.toSchPseudofunctor)
                (structureSheafCommRing X'.toSchPseudofunctor)
                (inducedEtaleRingedToposMorphism g hX hX')).unit.app A).val.app (op Z₁) x))
          Z₂ u),
        b = etaleSectionPullbackPub g hX hX' A Z₁ Z₂ u x' := by
    intro A x x' hx b hb
    subst hb
    subst hx
    rw [etaleSectionPullback_apply]
    have hcast_eval_pub :
        ∀ {A0 : SheafOfModules.{u + 1}
            (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
          {P0 : SheafOfModules.{u + 1}
            (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor))}
          (uM : A0 ⟶ (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hX hX')).obj P0)
          (x0 : A0.val.obj (op Z₁)),
          etaleDirectImageCastEval g hX hX' Z₁ (uM.val.app (op Z₁) x0) Z₂ u =
            etaleEvalPub g hX hX' uM Z₁ Z₂ u x0 := by
      intro A0 P0 uM x0
      rw [etaleEvalPub_apply]
      refine (etaleDirectImageCastEval_eq_cast g hX hX' Z₁ (uM.val.app (op Z₁) x0) Z₂ u).trans ?_
      have hcast_apply : ∀ {α β γ : Type (u + 1)} (h : α = β) (f : β → γ) (g' : α → γ),
          HEq f g' → ∀ a : α, f (cast h a) = g' a := by
        intro α β γ h f g' hfg a
        cases h
        simp only [eq_of_heq hfg, cast_eq]
      exact hcast_apply
        (inducedEtaleDirectImage_obj_eq g hX hX' P0 (op Z₁))
        (fun η => η.hom.app (op Z₂) u)
        (fun a => (show (sectionPairFunctor g hX hX').obj Z₁ ⟶
            (SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj P0 from
              a).hom.app (op Z₂) u)
        HEq.rfl (uM.val.app (op Z₁) x0)
    exact hcast_eval_pub
      ((Sheaf.modulePullbackDirectImageAdjunction
          (structureSheafCommRing X.toSchPseudofunctor)
          (structureSheafCommRing X'.toSchPseudofunctor)
          (inducedEtaleRingedToposMorphism g hX hX')).unit.app A) x
  refine h1_aux
    ((SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
      (stackFiniteLocallyFree_toEtale N))
    (cast (restrictScalars_etale_obj_eq hX N (op Z₁)).symm
      (stackFiniteLocallyFree_toEtaleSection N (op Z₁) t))
    (stackFiniteLocallyFree_toEtaleSection N (op Z₁) t)
    (cast_eq (restrictScalars_etale_obj_eq hX N (op Z₁)).symm _)
    (stackFiniteLocallyFree_etalePullbackBasicSection g hX hX' N Z₁ t Z₂ u)
    ?_
  refine (stackFiniteLocallyFree_etalePullbackBasicSection_eq_cast g hX hX' N Z₁ t Z₂ u).trans ?_
  refine congrArg (fun v => etaleDirectImageCastEval g hX hX' Z₁ v Z₂ u) ?_
  exact congrArg (fun z => (((Sheaf.modulePullbackDirectImageAdjunction
        (structureSheafCommRing X.toSchPseudofunctor)
        (structureSheafCommRing X'.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism g hX hX')).unit.app
      ((SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
        (stackFiniteLocallyFree_toEtale N))).val.app (op Z₁) z)) rfl

end HodgeAtoms.Stack
