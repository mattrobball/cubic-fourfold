module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.Concepts.relative_dm_cotangent_change_base_map
import HodgeAtoms.Nodes.Concepts.relative_dm_cotangent_change_base_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_descent_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.etale_conormal_square.descent_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence.dmEtaleDerivedPullbackLeftUnit
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.cotangent_square_algebra

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "St" => StackInGroupoids.toSchPseudofunctor

/-- The change-of-base maps commute with derived pullback along `τ` across two different
factorizations over different bases, with the base map `j` replacing the identity on the base. -/
theorem relativeDmCotangentChangeBaseMap_baseChange_square
    {B₁ B₂ : Scheme.{0}} {X₁ X₂ C₁ C₂ : StackInGroupoids.{0}}
    (hX₁ : IsDeligneMumford X₁) (hX₂ : IsDeligneMumford X₂)
    (hC₁ : IsAlgebraicStack C₁) (hC₂ : IsAlgebraicStack C₂)
    (hB₁ : IsAlgebraicStack (schemeStack B₁)) (hB₂ : IsAlgebraicStack (schemeStack B₂))
    (f₁ : St X₁ ⟶ St (schemeStack B₁)) (f₂ : St X₂ ⟶ St (schemeStack B₂))
    (g₁ : St X₁ ⟶ St C₁) (g₂ : St X₂ ⟶ St C₂)
    (h₁ : St C₁ ⟶ St (schemeStack B₁)) (h₂ : St C₂ ⟶ St (schemeStack B₂))
    (a₁ : 𝟙 (St X₁) ≫ f₁ ≅ g₁ ≫ h₁) (a₂ : 𝟙 (St X₂) ≫ f₂ ≅ g₂ ≫ h₂)
    (τ : St X₂ ⟶ St X₁) (i : St C₂ ⟶ St C₁) (j : St (schemeStack B₂) ⟶ St (schemeStack B₁))
    (hi : i ≫ h₁ ≅ h₂ ≫ j)
    (e : τ ≫ g₁ ≅ g₂ ≫ i) (t : τ ≫ f₁ ≅ f₂ ≫ j)
    (F₁ : RelativeDmCotangentPresentation f₁) (F₂ : RelativeDmCotangentPresentation f₂)
    (G₁ : RelativeDmCotangentPresentation g₁) (G₂ : RelativeDmCotangentPresentation g₂)
    (c₁ : RelativeDmCotangentPresentationMap F₁ G₁ (𝟙 (St X₁)) h₁ a₁)
    (c₂ : RelativeDmCotangentPresentationMap F₂ G₂ (𝟙 (St X₂)) h₂ a₂) :
    (dmStackDerivedPullback τ hX₁ hX₂).map
        (relativeDmCotangentChangeBaseMap h₁ a₁ c₁ hX₁ hC₁ hB₁) ≫
        (RelativeDmCotangentDescent hX₁ hX₂ hC₁ hC₂ g₁ g₂ τ i e G₁ G₂).val =
      (RelativeDmCotangentDescent hX₁ hX₂ hB₁ hB₂ f₁ f₂ τ j t F₁ F₂).val ≫
        relativeDmCotangentChangeBaseMap h₂ a₂ c₂ hX₂ hC₂ hB₂ := by
  let uX₁ := dmDerivedPullbackIdentityIso X₁ hX₁
  let uX₂ := dmDerivedPullbackIdentityIso X₂ hX₂
  let Lτ := dmStackDerivedPullback τ hX₁ hX₂
  let L₁ := dmStackDerivedPullback (𝟙 (St X₁)) hX₁ hX₁
  let L₂ := dmStackDerivedPullback (𝟙 (St X₂)) hX₂ hX₂
  let K₁ := F₁.cotangentObject hX₁ hB₁
  let D₁ := (RelativeDmCotangentDescent hX₁ hX₁ hB₁ hC₁ f₁ g₁ (𝟙 (St X₁)) h₁ a₁ F₁ G₁).val
  let D₂ := (RelativeDmCotangentDescent hX₁ hX₂ hC₁ hC₂ g₁ g₂ τ i e G₁ G₂).val
  let D₃ := (RelativeDmCotangentDescent hX₁ hX₂ hB₁ hB₂ f₁ f₂ τ j t F₁ F₂).val
  let D₄ := (RelativeDmCotangentDescent hX₂ hX₂ hB₂ hC₂ f₂ g₂ (𝟙 (St X₂)) h₂ a₂ F₂ G₂).val
  rw [relativeDmCotangentChangeBaseMap_eq_descent h₁ a₁ c₁ hX₁ hC₁ hB₁,
    relativeDmCotangentChangeBaseMap_eq_descent h₂ a₂ c₂ hX₂ hC₂ hB₂]
  let θ₂ : (𝟙 (St X₂)) ≫ τ ≅ τ ≫ (𝟙 (St X₁)) :=
    Bicategory.leftUnitor τ ≪≫ (Bicategory.rightUnitor τ).symm
  let θ : τ ≫ 𝟙 (St X₁) ≅ 𝟙 (St X₂) ≫ τ := θ₂.symm
  let β : i ≫ h₁ ≅ h₂ ≫ j := hi
  have hθ : Bicategory.whiskerRightIso θ f₁ ≪≫
      ((Bicategory.associator (𝟙 (St X₂)) τ f₁) ≪≫ Bicategory.whiskerLeftIso (𝟙 (St X₂)) t ≪≫
        (Bicategory.associator (𝟙 (St X₂)) f₂ j).symm ≪≫
        Bicategory.whiskerRightIso a₂ j ≪≫
        Bicategory.associator g₂ h₂ j) =
      ((Bicategory.associator τ (𝟙 (St X₁)) f₁) ≪≫ Bicategory.whiskerLeftIso τ a₁ ≪≫
        (Bicategory.associator τ g₁ h₁).symm ≪≫ Bicategory.whiskerRightIso e h₁ ≪≫
        Bicategory.associator g₂ i h₁) ≪≫ Bicategory.whiskerLeftIso g₂ β :=
    iso_to_schemeStack_eq _ _
  have ht : (dmEtaleDerivedTwoMorphism hX₁ hX₂ θ₂).hom.app K₁ ≫
      (dmEtaleDerivedTwoMorphism hX₁ hX₂ θ).hom.app K₁ = 𝟙 _ := by
    have h := dmEtaleDerivedTwoMorphism_trans_app hX₁ hX₂ θ₂ θ K₁
    have hrefl : θ₂ ≪≫ θ = Iso.refl _ := Iso.self_symm_id θ₂
    rw [hrefl, dmEtaleDerivedTwoMorphism_refl_app] at h
    exact h.symm
  have hcomp_eq' :
      (dmDerivedPullbackCompIso (𝟙 (St X₁)) τ hX₁ hX₁ hX₂).hom.app K₁ ≫ Lτ.map D₁ ≫ D₂ =
        (dmEtaleDerivedTwoMorphism hX₁ hX₂ θ).hom.app K₁ ≫
          (dmDerivedPullbackCompIso τ (𝟙 (St X₂)) hX₁ hX₂ hX₂).hom.app K₁ ≫ L₂.map D₃ ≫ D₄ :=
    relativeDmCotangentDescent_comp_eq_comp hX₁ hX₁ hX₂ hX₂ hB₁ hC₁ hB₂ hC₂
      (f := f₁) (f₁ := g₁) (f₂ := f₂) (f₃ := g₂)
      (g₁ := 𝟙 (St X₁)) (h₁ := h₁) (k₁ := τ) (l₁ := i)
      (g₂ := τ) (h₂ := j) (k₂ := 𝟙 (St X₂)) (l₂ := h₂)
      (e₁ := a₁) (e₁' := e) (e₂ := t) (e₂' := a₂)
      θ β hθ F₁ G₁ F₂ G₂
  have hcomp_eq :
      (dmDerivedPullbackCompIso τ (𝟙 (St X₂)) hX₁ hX₂ hX₂).hom.app K₁ ≫ L₂.map D₃ ≫ D₄ =
        (dmEtaleDerivedTwoMorphism hX₁ hX₂ θ₂).hom.app K₁ ≫
          (dmDerivedPullbackCompIso (𝟙 (St X₁)) τ hX₁ hX₁ hX₂).hom.app K₁ ≫ Lτ.map D₁ ≫ D₂ := by
    rw [hcomp_eq']
    rw [show (dmEtaleDerivedTwoMorphism hX₁ hX₂ θ₂).hom.app K₁ ≫
        ((dmEtaleDerivedTwoMorphism hX₁ hX₂ θ).hom.app K₁ ≫
          (dmDerivedPullbackCompIso τ (𝟙 (St X₂)) hX₁ hX₂ hX₂).hom.app K₁ ≫ L₂.map D₃ ≫ D₄)
        = ((dmEtaleDerivedTwoMorphism hX₁ hX₂ θ₂).hom.app K₁ ≫
            (dmEtaleDerivedTwoMorphism hX₁ hX₂ θ).hom.app K₁) ≫
          ((dmDerivedPullbackCompIso τ (𝟙 (St X₂)) hX₁ hX₂ hX₂).hom.app K₁ ≫ (L₂.map D₃ ≫ D₄)) from by
      simp only [Category.assoc]]
    rw [ht, Category.id_comp]
  have hLU := dmEtaleDerivedPullbackLeftUnit hX₁ hX₂ τ
  have hRU := dmEtaleDerivedPullbackRightUnit hX₁ hX₂ τ
  have hθ_coh : uX₂.inv.app (Lτ.obj K₁) ≫
      (dmDerivedPullbackCompIso τ (𝟙 (St X₂)) hX₁ hX₂ hX₂).inv.app K₁ ≫
      (dmEtaleDerivedTwoMorphism hX₁ hX₂ θ₂).hom.app K₁ ≫
      (dmDerivedPullbackCompIso (𝟙 (St X₁)) τ hX₁ hX₁ hX₂).hom.app K₁ =
    Lτ.map (uX₁.inv.app K₁) := by
    have htr := dmEtaleDerivedPullbackVerticalComposition hX₁ hX₂
      (Bicategory.leftUnitor τ) (Bicategory.rightUnitor τ).symm
    have htwo : (dmEtaleDerivedTwoMorphism hX₁ hX₂ θ₂).hom.app K₁ =
        (dmEtaleDerivedTwoMorphism hX₁ hX₂ (Bicategory.leftUnitor τ)).hom.app K₁ ≫
          (dmEtaleDerivedTwoMorphism hX₁ hX₂ (Bicategory.rightUnitor τ)).inv.app K₁ := by
      have hsymm : (dmEtaleDerivedTwoMorphism hX₁ hX₂ (Bicategory.rightUnitor τ).symm).hom.app K₁ =
          (dmEtaleDerivedTwoMorphism hX₁ hX₂ (Bicategory.rightUnitor τ)).inv.app K₁ := by
        have hcomp := dmEtaleDerivedPullbackVerticalComposition hX₁ hX₂
          (Bicategory.rightUnitor τ) (Bicategory.rightUnitor τ).symm
        have hrefl : (Bicategory.rightUnitor τ) ≪≫ (Bicategory.rightUnitor τ).symm = Iso.refl _ :=
          Iso.ext (by simp)
        rw [hrefl] at hcomp
        have h1 := congrArg (fun e => e.hom.app K₁) hcomp
        simp only [Iso.trans_hom, NatTrans.comp_app, dmEtaleDerivedTwoMorphism_refl_app] at h1
        calc
          (dmEtaleDerivedTwoMorphism hX₁ hX₂ (Bicategory.rightUnitor τ).symm).hom.app K₁
            = (dmEtaleDerivedTwoMorphism hX₁ hX₂ (Bicategory.rightUnitor τ)).inv.app K₁ ≫
                ((dmEtaleDerivedTwoMorphism hX₁ hX₂ (Bicategory.rightUnitor τ)).hom.app K₁ ≫
                 (dmEtaleDerivedTwoMorphism hX₁ hX₂ (Bicategory.rightUnitor τ).symm).hom.app K₁) := by
                rw [Iso.inv_hom_id_app_assoc]
          _ = (dmEtaleDerivedTwoMorphism hX₁ hX₂ (Bicategory.rightUnitor τ)).inv.app K₁ := by
                rw [← h1, Category.comp_id]
      rw [show θ₂ = Bicategory.leftUnitor τ ≪≫ (Bicategory.rightUnitor τ).symm from rfl, htr]
      simp only [Iso.trans_hom, NatTrans.comp_app, hsymm]
    have hLapp : (dmEtaleDerivedTwoMorphism hX₁ hX₂ (Bicategory.leftUnitor τ)).hom.app K₁ =
        (dmDerivedPullbackCompIso τ (𝟙 (St X₂)) hX₁ hX₂ hX₂).hom.app K₁ ≫
          uX₂.hom.app (Lτ.obj K₁) := by
      have h := congrArg (fun e => e.hom.app K₁) hLU
      simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
        Functor.whiskerLeft_app, Functor.rightUnitor_hom_app] at h
      change _ = _ ≫ uX₂.hom.app (Lτ.obj K₁) ≫ 𝟙 _ at h
      rw [Category.comp_id] at h
      exact h
    have hRapp : (dmEtaleDerivedTwoMorphism hX₁ hX₂ (Bicategory.rightUnitor τ)).inv.app K₁ =
        Lτ.map (uX₁.inv.app K₁) ≫
          (dmDerivedPullbackCompIso (𝟙 (St X₁)) τ hX₁ hX₁ hX₂).inv.app K₁ := by
      have h := congrArg (fun e => e.inv.app K₁) hRU
      simp only [Iso.trans_inv, NatTrans.comp_app, Functor.isoWhiskerRight_inv,
        Functor.whiskerRight_app, Functor.leftUnitor_inv_app, Category.id_comp] at h
      exact h
    rw [htwo, hLapp, hRapp]
    simp only [Category.assoc, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app]
    exact Category.comp_id _
  exact cotangent_comm_algebra Lτ L₁ L₂
    (dmStackDerivedPullback ((Pseudofunctor.StrongTrans.id (St X₂)).vcomp τ) hX₁ hX₂)
    (dmStackDerivedPullback (τ.vcomp (Pseudofunctor.StrongTrans.id (St X₁))) hX₁ hX₂)
    uX₁ uX₂
    (dmDerivedPullbackCompIso τ (𝟙 (St X₂)) hX₁ hX₂ hX₂)
    (dmDerivedPullbackCompIso (𝟙 (St X₁)) τ hX₁ hX₁ hX₂)
    (dmEtaleDerivedTwoMorphism hX₁ hX₂ θ₂)
    D₁ D₄ D₃ D₂ hcomp_eq hθ_coh

end HodgeAtoms.Stack
