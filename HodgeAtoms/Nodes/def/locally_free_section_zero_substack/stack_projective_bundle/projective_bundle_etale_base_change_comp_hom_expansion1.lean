module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.NatIso
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_lifted_comparison_public.projectiveBundleLiftedComparison
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_induced_etale_comp_iso
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_point_iso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_lifted_comparison_public.projectiveBundleLiftedComparison.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_etale_base_change_comp_aux

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Bicategory
open HodgeAtoms.SchemeEtaleZariski
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The hom of the comparison for a composite test arrow, expanded through the
functor-level composition identity, before whiskering the tail. -/
@[blueprint "projective_bundle_etale_base_change_comp_hom_expansion1"]
theorem projectiveBundleEtaleBaseChange_comp_hom_expansion1 {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (F : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor))
    {x₀ x₁ x₂ : Y.toSchPseudofunctor.CoGrothendieck} (a : x₀ ⟶ x₁) (b : x₁ ⟶ x₂) :
    (projectiveBundleEtaleBaseChange hY F (a ≫ b)).hom =
      (projectiveBundleTestEtalePullbackIso hY F (projectiveBundlePoint x₀)).hom ≫ (Sheaf.modulePullbackTwoIso.{u + 1} ((etaleRingedToposTwoCellIso hY (schemeStack_isDeligneMumford x₀.base) (projectiveBundlePointIso a)).trans (etaleRingedToposCompositionIso (projectiveBundlePoint x₁) (schemeStackMap a.base) hY (schemeStack_isDeligneMumford x₁.base) (schemeStack_isDeligneMumford x₀.base))) ≪≫ Sheaf.modulePullbackCompIso.{u + 1} (inducedEtaleRingedToposMorphism (projectiveBundlePoint x₁) hY (schemeStack_isDeligneMumford x₁.base)) (inducedEtaleRingedToposMorphism (schemeStackMap a.base) (schemeStack_isDeligneMumford x₁.base) (schemeStack_isDeligneMumford x₀.base))).hom.app ((SheafOfModules.restrictScalars (structureSheafComparison Y).hom).obj F) ≫ (Sheaf.modulePullback (structureSheafCommRing (schemeStack x₁.base).toSchPseudofunctor) (structureSheafCommRing (schemeStack x₀.base).toSchPseudofunctor) (inducedEtaleRingedToposMorphism (schemeStackMap a.base) (schemeStack_isDeligneMumford x₁.base) (schemeStack_isDeligneMumford x₀.base))).map ((Sheaf.modulePullbackTwoIso.{u + 1} ((etaleRingedToposTwoCellIso hY (schemeStack_isDeligneMumford x₁.base) (projectiveBundlePointIso b)).trans (etaleRingedToposCompositionIso (projectiveBundlePoint x₂) (schemeStackMap b.base) hY (schemeStack_isDeligneMumford x₂.base) (schemeStack_isDeligneMumford x₁.base))) ≪≫ Sheaf.modulePullbackCompIso.{u + 1} (inducedEtaleRingedToposMorphism (projectiveBundlePoint x₂) hY (schemeStack_isDeligneMumford x₂.base)) (inducedEtaleRingedToposMorphism (schemeStackMap b.base) (schemeStack_isDeligneMumford x₂.base) (schemeStack_isDeligneMumford x₁.base))).hom.app ((SheafOfModules.restrictScalars (structureSheafComparison Y).hom).obj F)) ≫
        (projectiveBundleInducedEtaleCompIso a.base b.base).inv.app ((Sheaf.modulePullback (structureSheafCommRing Y.toSchPseudofunctor) (structureSheafCommRing (schemeStack x₂.base).toSchPseudofunctor) (inducedEtaleRingedToposMorphism (projectiveBundlePoint x₂) hY (schemeStack_isDeligneMumford x₂.base))).obj ((SheafOfModules.restrictScalars (structureSheafComparison Y).hom).obj F)) ≫ (Sheaf.modulePullback (structureSheafCommRing (schemeStack x₂.base).toSchPseudofunctor) (structureSheafCommRing (schemeStack x₀.base).toSchPseudofunctor) (inducedEtaleRingedToposMorphism (schemeStackMap (a ≫ b).base) (schemeStack_isDeligneMumford x₂.base) (schemeStack_isDeligneMumford x₀.base))).map (projectiveBundleTestEtalePullbackIso hY F (projectiveBundlePoint x₂)).inv := by
  have hfun := projectiveBundleEtaleBaseChange_comp_aux hY a b
  have hΦab := projectiveBundleEtaleBaseChange_def hY F (a ≫ b)
  rw [hΦab, hfun]
  simp only [Iso.trans_hom, NatIso.trans_app, Iso.app_hom, NatTrans.comp_app,
    Functor.mapIso_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Category.comp_id, Category.id_comp, Category.assoc]

end HodgeAtoms.Stack
