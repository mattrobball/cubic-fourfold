module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_lifted_comparison_public.projectiveBundleLiftedComparison
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_induced_etale_comp_iso
import Mathlib.CategoryTheory.NatIso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_lifted_comparison_public.projectiveBundleLiftedComparison.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_etale_base_change_comp_hom_expansion

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Bicategory
open HodgeAtoms.SchemeEtaleZariski
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

variable {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
  (F : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor))

/-- Composition law for the ordinary small étale pullback comparisons along test
arrows: the comparison for a composite is the comparison for the first arrow, then
the pullback along the first arrow of the comparison for the second, then the
inverse of the induced-étale composition identification. -/
@[blueprint "projective_bundle_etale_base_change_comp"]
theorem projectiveBundleEtaleBaseChange_comp
    {x₀ x₁ x₂ : Y.toSchPseudofunctor.CoGrothendieck} (a : x₀ ⟶ x₁) (b : x₁ ⟶ x₂) :
    (projectiveBundleEtaleBaseChange hY F (a ≫ b)).hom =
      (projectiveBundleEtaleBaseChange hY F a).hom ≫
        (Sheaf.modulePullback.{u + 1} _ _
          (inducedEtaleRingedToposMorphism (schemeStackMap a.base)
            (schemeStack_isDeligneMumford x₁.base)
            (schemeStack_isDeligneMumford x₀.base))).map
          (projectiveBundleEtaleBaseChange hY F b).hom ≫
        (projectiveBundleInducedEtaleCompIso a.base b.base).inv.app
          (projectiveBundleTestEtalePullback hY F (projectiveBundlePoint x₂)) := by

  let IaStar := (Sheaf.modulePullback.{u + 1} _ _ (inducedEtaleRingedToposMorphism (schemeStackMap a.base) (schemeStack_isDeligneMumford x₁.base) (schemeStack_isDeligneMumford x₀.base)))
  let IbStar := (Sheaf.modulePullback.{u + 1} _ _ (inducedEtaleRingedToposMorphism (schemeStackMap b.base) (schemeStack_isDeligneMumford x₂.base) (schemeStack_isDeligneMumford x₁.base)))
  let Ma := (Sheaf.modulePullbackTwoIso.{u + 1} ((etaleRingedToposTwoCellIso hY (schemeStack_isDeligneMumford x₀.base) (projectiveBundlePointIso a)).trans (etaleRingedToposCompositionIso (projectiveBundlePoint x₁) (schemeStackMap a.base) hY (schemeStack_isDeligneMumford x₁.base) (schemeStack_isDeligneMumford x₀.base))) ≪≫ Sheaf.modulePullbackCompIso.{u + 1} (inducedEtaleRingedToposMorphism (projectiveBundlePoint x₁) hY (schemeStack_isDeligneMumford x₁.base)) (inducedEtaleRingedToposMorphism (schemeStackMap a.base) (schemeStack_isDeligneMumford x₁.base) (schemeStack_isDeligneMumford x₀.base)))
  let Mb := (Sheaf.modulePullbackTwoIso.{u + 1} ((etaleRingedToposTwoCellIso hY (schemeStack_isDeligneMumford x₁.base) (projectiveBundlePointIso b)).trans (etaleRingedToposCompositionIso (projectiveBundlePoint x₂) (schemeStackMap b.base) hY (schemeStack_isDeligneMumford x₂.base) (schemeStack_isDeligneMumford x₁.base))) ≪≫ Sheaf.modulePullbackCompIso.{u + 1} (inducedEtaleRingedToposMorphism (projectiveBundlePoint x₂) hY (schemeStack_isDeligneMumford x₂.base)) (inducedEtaleRingedToposMorphism (schemeStackMap b.base) (schemeStack_isDeligneMumford x₂.base) (schemeStack_isDeligneMumford x₁.base)))
  let Piso1 := (projectiveBundleTestEtalePullbackIso hY F (projectiveBundlePoint x₁))
  have hΦa := projectiveBundleEtaleBaseChange_def hY F a
  have hΦb := projectiveBundleEtaleBaseChange_def hY F b
  have hnat1 : IaStar.map Piso1.inv ≫ IaStar.map Piso1.hom = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id]
  rw [projectiveBundleEtaleBaseChange_comp_hom_expansion hY F a b, hΦa, hΦb]
  simp only [Iso.trans_hom, NatIso.trans_app, Iso.app_hom, NatTrans.comp_app,
    CategoryTheory.Functor.map_comp, Functor.mapIso_hom, Iso.symm_hom]
  trans (projectiveBundleTestEtalePullbackIso hY F (projectiveBundlePoint x₀)).hom ≫ (Sheaf.modulePullbackTwoIso.{u + 1} ((etaleRingedToposTwoCellIso hY (schemeStack_isDeligneMumford x₀.base) (projectiveBundlePointIso a)).trans (etaleRingedToposCompositionIso (projectiveBundlePoint x₁) (schemeStackMap a.base) hY (schemeStack_isDeligneMumford x₁.base) (schemeStack_isDeligneMumford x₀.base)))).hom.app ((SheafOfModules.restrictScalars (structureSheafComparison Y).hom).obj F) ≫ (Sheaf.modulePullbackCompIso.{u + 1} (inducedEtaleRingedToposMorphism (projectiveBundlePoint x₁) hY (schemeStack_isDeligneMumford x₁.base)) (inducedEtaleRingedToposMorphism (schemeStackMap a.base) (schemeStack_isDeligneMumford x₁.base) (schemeStack_isDeligneMumford x₀.base))).hom.app ((SheafOfModules.restrictScalars (structureSheafComparison Y).hom).obj F) ≫
      (IaStar.map Piso1.inv ≫ IaStar.map Piso1.hom) ≫
      IaStar.map ((Sheaf.modulePullbackTwoIso.{u + 1} ((etaleRingedToposTwoCellIso hY (schemeStack_isDeligneMumford x₁.base) (projectiveBundlePointIso b)).trans (etaleRingedToposCompositionIso (projectiveBundlePoint x₂) (schemeStackMap b.base) hY (schemeStack_isDeligneMumford x₂.base) (schemeStack_isDeligneMumford x₁.base)))).hom.app ((SheafOfModules.restrictScalars (structureSheafComparison Y).hom).obj F) ≫ (Sheaf.modulePullbackCompIso.{u + 1} (inducedEtaleRingedToposMorphism (projectiveBundlePoint x₂) hY (schemeStack_isDeligneMumford x₂.base)) (inducedEtaleRingedToposMorphism (schemeStackMap b.base) (schemeStack_isDeligneMumford x₂.base) (schemeStack_isDeligneMumford x₁.base))).hom.app ((SheafOfModules.restrictScalars (structureSheafComparison Y).hom).obj F)) ≫
      IaStar.map (IbStar.map (projectiveBundleTestEtalePullbackIso hY F (projectiveBundlePoint x₂)).inv) ≫ (projectiveBundleInducedEtaleCompIso a.base b.base).inv.app (projectiveBundleTestEtalePullback hY F (projectiveBundlePoint x₂))
  · rw [hnat1]
    simp
    rw [Category.id_comp]
  · simp
    rw [Category.id_comp]

end HodgeAtoms.Stack
