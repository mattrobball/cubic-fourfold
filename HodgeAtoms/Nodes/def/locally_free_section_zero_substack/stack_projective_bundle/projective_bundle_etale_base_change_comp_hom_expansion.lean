module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.NatIso
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_lifted_comparison_public.projectiveBundleLiftedComparison
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_induced_etale_comp_iso
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_point_iso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_lifted_comparison_public.projectiveBundleLiftedComparison.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_etale_base_change_comp_aux
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_etale_base_change_comp_hom_expansion1

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Bicategory
open HodgeAtoms.SchemeEtaleZariski
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The hom form of the functor-level composition identity for the ordinary
small étale pullback comparison of a composite test arrow. -/
@[blueprint "projective_bundle_etale_base_change_comp_hom_expansion"]
theorem projectiveBundleEtaleBaseChange_comp_hom_expansion {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (F : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor))
    {x₀ x₁ x₂ : Y.toSchPseudofunctor.CoGrothendieck} (a : x₀ ⟶ x₁) (b : x₁ ⟶ x₂) :
    (projectiveBundleEtaleBaseChange hY F (a ≫ b)).hom =
      (projectiveBundleTestEtalePullbackIso hY F (projectiveBundlePoint x₀)).hom ≫ (Sheaf.modulePullbackTwoIso.{u + 1} ((etaleRingedToposTwoCellIso hY (schemeStack_isDeligneMumford x₀.base) (projectiveBundlePointIso a)).trans (etaleRingedToposCompositionIso (projectiveBundlePoint x₁) (schemeStackMap a.base) hY (schemeStack_isDeligneMumford x₁.base) (schemeStack_isDeligneMumford x₀.base))) ≪≫ Sheaf.modulePullbackCompIso.{u + 1} (inducedEtaleRingedToposMorphism (projectiveBundlePoint x₁) hY (schemeStack_isDeligneMumford x₁.base)) (inducedEtaleRingedToposMorphism (schemeStackMap a.base) (schemeStack_isDeligneMumford x₁.base) (schemeStack_isDeligneMumford x₀.base))).hom.app ((SheafOfModules.restrictScalars (structureSheafComparison Y).hom).obj F) ≫ (Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism (schemeStackMap a.base) (schemeStack_isDeligneMumford x₁.base) (schemeStack_isDeligneMumford x₀.base))).map ((Sheaf.modulePullbackTwoIso.{u + 1} ((etaleRingedToposTwoCellIso hY (schemeStack_isDeligneMumford x₁.base) (projectiveBundlePointIso b)).trans (etaleRingedToposCompositionIso (projectiveBundlePoint x₂) (schemeStackMap b.base) hY (schemeStack_isDeligneMumford x₂.base) (schemeStack_isDeligneMumford x₁.base))) ≪≫ Sheaf.modulePullbackCompIso.{u + 1} (inducedEtaleRingedToposMorphism (projectiveBundlePoint x₂) hY (schemeStack_isDeligneMumford x₂.base)) (inducedEtaleRingedToposMorphism (schemeStackMap b.base) (schemeStack_isDeligneMumford x₂.base) (schemeStack_isDeligneMumford x₁.base))).hom.app ((SheafOfModules.restrictScalars (structureSheafComparison Y).hom).obj F)) ≫
        (Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism (schemeStackMap a.base) (schemeStack_isDeligneMumford x₁.base) (schemeStack_isDeligneMumford x₀.base))).map ((Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism (schemeStackMap b.base) (schemeStack_isDeligneMumford x₂.base) (schemeStack_isDeligneMumford x₁.base))).map (projectiveBundleTestEtalePullbackIso hY F (projectiveBundlePoint x₂)).inv) ≫ (projectiveBundleInducedEtaleCompIso a.base b.base).inv.app (projectiveBundleTestEtalePullback hY F (projectiveBundlePoint x₂)) := by
  rw [projectiveBundleEtaleBaseChange_comp_hom_expansion1 hY F a b]
  simp only [Pseudofunctor.CoGrothendieck.categoryStruct_comp_base]
  rw [← (projectiveBundleInducedEtaleCompIso a.base b.base).inv.naturality
    (projectiveBundleTestEtalePullbackIso hY F (projectiveBundlePoint x₂)).inv]
  simp only [Functor.comp_map]

end HodgeAtoms.Stack
