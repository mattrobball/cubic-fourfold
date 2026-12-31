module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_lifted_comparison_public.projectiveBundleLiftedComparison
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_induced_etale_comp_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.zariski_lifted_ringed_topos_morphism_comp_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackCompIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_zariski_base_change_comp_square
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_lifted_comparison_public.projectiveBundleLiftedComparison.api
import Mathlib.CategoryTheory.Adjunction.Mates

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Bicategory
open HodgeAtoms.SchemeEtaleZariski
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Composition law for the mates of the Zariski–étale squares: for every
invertible 2-cell `z` from the lifted Zariski morphism of a composite to the
composite of the factors and every choice of square 2-cells for the factors and
the composite, the composite of the two mates is the module-pullback composition
comparison, the inverse 2-cell comparison, the mate for the composite, and the
direct image of the induced-étale composition identification. -/
@[blueprint "projective_bundle_zariski_base_change_comp"]
theorem projectiveBundleZariskiBaseChange_comp {T₀ T₁ T₂ : Scheme.{u}}
    (f : T₀ ⟶ T₁) (g : T₁ ⟶ T₂)
    (z : Sheaf.RingedToposMorphism.Iso
      (zariskiLiftedRingedToposMorphism.{u, u + 1} (f ≫ g))
      (Sheaf.RingedToposMorphism.comp (zariskiLiftedRingedToposMorphism.{u, u + 1} g)
        (zariskiLiftedRingedToposMorphism.{u, u + 1} f)))
    (sq_f : Sheaf.RingedToposMorphism.Iso
      (Sheaf.RingedToposMorphism.comp (zariskiLiftedRingedToposMorphism.{u, u + 1} f)
        (etaleZariskiRingedToposMorphism T₀))
      (Sheaf.RingedToposMorphism.comp (etaleZariskiRingedToposMorphism T₁)
        (inducedEtaleRingedToposMorphism (schemeStackMap f)
          (schemeStack_isDeligneMumford T₁) (schemeStack_isDeligneMumford T₀))))
    (sq_g : Sheaf.RingedToposMorphism.Iso
      (Sheaf.RingedToposMorphism.comp (zariskiLiftedRingedToposMorphism.{u, u + 1} g)
        (etaleZariskiRingedToposMorphism T₁))
      (Sheaf.RingedToposMorphism.comp (etaleZariskiRingedToposMorphism T₂)
        (inducedEtaleRingedToposMorphism (schemeStackMap g)
          (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₁))))
    (sq_fg : Sheaf.RingedToposMorphism.Iso
      (Sheaf.RingedToposMorphism.comp (zariskiLiftedRingedToposMorphism.{u, u + 1} (f ≫ g))
        (etaleZariskiRingedToposMorphism T₀))
      (Sheaf.RingedToposMorphism.comp (etaleZariskiRingedToposMorphism T₂)
        (inducedEtaleRingedToposMorphism (schemeStackMap (f ≫ g))
          (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₀))))
    (E : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack T₂).toSchPseudofunctor))) :
    (Sheaf.modulePullback.{u + 1} _ _
        (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).map
        ((projectiveBundleZariskiBaseChange g sq_g).app E) ≫
      (projectiveBundleZariskiBaseChange f sq_f).app
        ((Sheaf.modulePullback.{u + 1} _ _
          (inducedEtaleRingedToposMorphism (schemeStackMap g)
            (schemeStack_isDeligneMumford T₂)
            (schemeStack_isDeligneMumford T₁))).obj E) =
    (Sheaf.modulePullbackCompIso.{u + 1}
        (zariskiLiftedRingedToposMorphism.{u, u + 1} g)
        (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).inv.app
        ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism T₂)).obj E) ≫
      (Sheaf.modulePullbackTwoIso.{u + 1} z).inv.app
        ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism T₂)).obj E) ≫
      (projectiveBundleZariskiBaseChange (f ≫ g) sq_fg).app E ≫
      (Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism T₀)).map
        ((projectiveBundleInducedEtaleCompIso f g).hom.app E) := by
  have hSq : TwoSquare.hComp (schemeCurveIndexPullbackSquare g sq_g).hom
        (schemeCurveIndexPullbackSquare f sq_f).hom =
      TwoSquare.whiskerBottom
        (TwoSquare.whiskerTop (schemeCurveIndexPullbackSquare (f ≫ g) sq_fg).hom
          ((Sheaf.modulePullbackCompIso.{u + 1}
              (zariskiLiftedRingedToposMorphism.{u, u + 1} g)
              (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).symm.hom ≫
            (Sheaf.modulePullbackTwoIso.{u + 1} z).symm.hom))
        (projectiveBundleInducedEtaleCompIso f g).hom := by
    apply NatTrans.ext
    funext M
    have hSqM := projectiveBundleZariskiBaseChange_comp_square f g z sq_f sq_g sq_fg M
    simpa [TwoSquare.hComp, TwoSquare.whiskerTop, TwoSquare.whiskerBottom] using hSqM
  have hWhisk : CategoryTheory.mateEquiv
        (Sheaf.modulePullbackDirectImageAdjunction _ _ (etaleZariskiRingedToposMorphism T₂))
        (Sheaf.modulePullbackDirectImageAdjunction _ _ (etaleZariskiRingedToposMorphism T₀))
        (TwoSquare.whiskerBottom
          (TwoSquare.whiskerTop (schemeCurveIndexPullbackSquare (f ≫ g) sq_fg).hom
            ((Sheaf.modulePullbackCompIso.{u + 1}
                (zariskiLiftedRingedToposMorphism.{u, u + 1} g)
                (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).symm.hom ≫
              (Sheaf.modulePullbackTwoIso.{u + 1} z).symm.hom))
          (projectiveBundleInducedEtaleCompIso f g).hom) =
      TwoSquare.whiskerLeft
        (TwoSquare.whiskerRight
          (CategoryTheory.mateEquiv
            (Sheaf.modulePullbackDirectImageAdjunction _ _ (etaleZariskiRingedToposMorphism T₂))
            (Sheaf.modulePullbackDirectImageAdjunction _ _ (etaleZariskiRingedToposMorphism T₀))
            (schemeCurveIndexPullbackSquare (f ≫ g) sq_fg).hom)
          ((Sheaf.modulePullbackCompIso.{u + 1}
              (zariskiLiftedRingedToposMorphism.{u, u + 1} g)
              (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).symm.hom ≫
            (Sheaf.modulePullbackTwoIso.{u + 1} z).symm.hom))
        (projectiveBundleInducedEtaleCompIso f g).hom := by
    ext X
    simp [TwoSquare.whiskerTop, TwoSquare.whiskerBottom, TwoSquare.whiskerLeft,
      TwoSquare.whiskerRight, CategoryTheory.mateEquiv]
  have hMateComp := NatTrans.congr_app
    ((CategoryTheory.mateEquiv_vcomp
        (Sheaf.modulePullbackDirectImageAdjunction _ _ (etaleZariskiRingedToposMorphism T₂))
        (Sheaf.modulePullbackDirectImageAdjunction _ _ (etaleZariskiRingedToposMorphism T₁))
        (Sheaf.modulePullbackDirectImageAdjunction _ _ (etaleZariskiRingedToposMorphism T₀))
        (schemeCurveIndexPullbackSquare g sq_g).hom
        (schemeCurveIndexPullbackSquare f sq_f).hom).symm.trans
      ((congrArg (fun θ => CategoryTheory.mateEquiv
          (Sheaf.modulePullbackDirectImageAdjunction _ _ (etaleZariskiRingedToposMorphism T₂))
          (Sheaf.modulePullbackDirectImageAdjunction _ _ (etaleZariskiRingedToposMorphism T₀)) θ) hSq).trans
        hWhisk)) E
  rw [← projectiveBundleZariskiBaseChange_eq_mate g sq_g,
    ← projectiveBundleZariskiBaseChange_eq_mate f sq_f,
    ← projectiveBundleZariskiBaseChange_eq_mate (f ≫ g) sq_fg] at hMateComp
  simp only [TwoSquare.vComp, TwoSquare.whiskerLeft, TwoSquare.whiskerRight,
    NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Functor.comp_obj,
    Iso.symm_hom, Iso.symm_inv, Category.id_comp, Category.comp_id, Category.assoc] at hMateComp
  convert hMateComp using 1

end HodgeAtoms.Stack
