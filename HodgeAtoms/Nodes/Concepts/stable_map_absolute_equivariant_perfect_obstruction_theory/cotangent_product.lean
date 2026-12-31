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

/-- Compatibility of normalized identity-source cotangent maps under a
change of the source and both bases, in particular along either action face. -/
theorem relativeDmCotangentChangeBaseMap_product
    {B : Scheme.{0}} {X C X' C' B' : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (hC : IsAlgebraicStack C) (hC' : IsAlgebraicStack C')
    (hB : IsAlgebraicStack (schemeStack B)) (hB' : IsAlgebraicStack B')
    (f₁ : St X ⟶ St (schemeStack B)) (f₂ : St X' ⟶ St B')
    (g₁ : St X ⟶ St C) (g₂ : St X' ⟶ St C')
    (h : St C ⟶ St (schemeStack B)) (k : St C' ⟶ St B')
    (a₁ : 𝟙 (St X) ≫ f₁ ≅ g₁ ≫ h) (a₂ : 𝟙 (St X') ≫ f₂ ≅ g₂ ≫ k)
    (τ : St X' ⟶ St X) (i : St C' ⟶ St C) (j : St B' ⟶ St (schemeStack B))
    (β : i ≫ h ≅ k ≫ j) (e : τ ≫ g₁ ≅ g₂ ≫ i) (t : τ ≫ f₁ ≅ f₂ ≫ j)
    (F₁ : RelativeDmCotangentPresentation f₁) (F₂ : RelativeDmCotangentPresentation f₂)
    (G₁ : RelativeDmCotangentPresentation g₁) (G₂ : RelativeDmCotangentPresentation g₂) :
    (dmStackDerivedPullback τ hX hX').map
        ((dmDerivedPullbackIdentityIso X hX).inv.app (F₁.cotangentObject hX hB) ≫
        (RelativeDmCotangentDescent hX hX hB hC f₁ g₁ (𝟙 (St X)) h a₁ F₁ G₁).val) ≫
      (RelativeDmCotangentDescent hX hX' hC hC' g₁ g₂ τ i e G₁ G₂).val =
      (RelativeDmCotangentDescent hX hX' hB hB' f₁ f₂ τ j t F₁ F₂).val ≫
        (dmDerivedPullbackIdentityIso X' hX').inv.app (F₂.cotangentObject hX' hB') ≫
        (RelativeDmCotangentDescent hX' hX' hB' hC' f₂ g₂ (𝟙 (St X')) k a₂ F₂ G₂).val := by
  let uX := dmDerivedPullbackIdentityIso X hX
  let uY := dmDerivedPullbackIdentityIso X' hX'
  let Lτ := dmStackDerivedPullback τ hX hX'
  let L₁ := dmStackDerivedPullback (𝟙 (St X')) hX' hX'
  let K₁ := F₁.cotangentObject hX hB
  let D₁ := (RelativeDmCotangentDescent hX hX hB hC f₁ g₁ (𝟙 (St X)) h a₁ F₁ G₁).val
  let D₂ := (RelativeDmCotangentDescent hX hX' hC hC' g₁ g₂ τ i e G₁ G₂).val
  let D₃ := (RelativeDmCotangentDescent hX hX' hB hB' f₁ f₂ τ j t F₁ F₂).val
  let D₄ := (RelativeDmCotangentDescent hX' hX' hB' hC' f₂ g₂ (𝟙 (St X')) k a₂ F₂ G₂).val
  let θ₂ : (𝟙 (St X')) ≫ τ ≅ τ ≫ (𝟙 (St X)) :=
    Bicategory.leftUnitor τ ≪≫ (Bicategory.rightUnitor τ).symm
  let θ : τ ≫ 𝟙 (St X) ≅ 𝟙 (St X') ≫ τ := θ₂.symm
  have hθ : Bicategory.whiskerRightIso θ f₁ ≪≫
      ((Bicategory.associator (𝟙 (St X')) τ f₁) ≪≫ Bicategory.whiskerLeftIso (𝟙 (St X')) t ≪≫
        (Bicategory.associator (𝟙 (St X')) f₂ j).symm ≪≫
        Bicategory.whiskerRightIso a₂ j ≪≫
        Bicategory.associator g₂ k j) =
      ((Bicategory.associator τ (𝟙 (St X)) f₁) ≪≫ Bicategory.whiskerLeftIso τ a₁ ≪≫
        (Bicategory.associator τ g₁ h).symm ≪≫ Bicategory.whiskerRightIso e h ≪≫
        Bicategory.associator g₂ i h) ≪≫ Bicategory.whiskerLeftIso g₂ β :=
    iso_to_schemeStack_eq _ _
  have ht : (dmEtaleDerivedTwoMorphism hX hX' θ₂).hom.app K₁ ≫
      (dmEtaleDerivedTwoMorphism hX hX' θ).hom.app K₁ = 𝟙 _ := by
    have h := dmEtaleDerivedTwoMorphism_trans_app hX hX' θ₂ θ K₁
    have hrefl : θ₂ ≪≫ θ = Iso.refl _ := Iso.self_symm_id θ₂
    rw [hrefl, dmEtaleDerivedTwoMorphism_refl_app] at h
    exact h.symm
  have hcomp_eq' :
      (dmDerivedPullbackCompIso (𝟙 (St X)) τ hX hX hX').hom.app K₁ ≫ Lτ.map D₁ ≫ D₂ =
        (dmEtaleDerivedTwoMorphism hX hX' θ).hom.app K₁ ≫
          (dmDerivedPullbackCompIso τ (𝟙 (St X')) hX hX' hX').hom.app K₁ ≫ L₁.map D₃ ≫ D₄ :=
    relativeDmCotangentDescent_comp_eq_comp hX hX hX' hX' hB hC hB' hC'
      (f := f₁) (f₁ := g₁) (f₂ := f₂) (f₃ := g₂)
      (g₁ := 𝟙 (St X)) (h₁ := h) (k₁ := τ) (l₁ := i)
      (g₂ := τ) (h₂ := j) (k₂ := 𝟙 (St X')) (l₂ := k)
      (e₁ := a₁) (e₁' := e) (e₂ := t) (e₂' := a₂)
      θ β hθ F₁ G₁ F₂ G₂
  have hcomp_eq :
      (dmDerivedPullbackCompIso τ (𝟙 (St X')) hX hX' hX').hom.app K₁ ≫ L₁.map D₃ ≫ D₄ =
        (dmEtaleDerivedTwoMorphism hX hX' θ₂).hom.app K₁ ≫
          (dmDerivedPullbackCompIso (𝟙 (St X)) τ hX hX hX').hom.app K₁ ≫ Lτ.map D₁ ≫ D₂ := by
    rw [hcomp_eq']
    rw [show (dmEtaleDerivedTwoMorphism hX hX' θ₂).hom.app K₁ ≫
        ((dmEtaleDerivedTwoMorphism hX hX' θ).hom.app K₁ ≫
          (dmDerivedPullbackCompIso τ (𝟙 (St X')) hX hX' hX').hom.app K₁ ≫ L₁.map D₃ ≫ D₄)
        = ((dmEtaleDerivedTwoMorphism hX hX' θ₂).hom.app K₁ ≫
            (dmEtaleDerivedTwoMorphism hX hX' θ).hom.app K₁) ≫
          ((dmDerivedPullbackCompIso τ (𝟙 (St X')) hX hX' hX').hom.app K₁ ≫ (L₁.map D₃ ≫ D₄)) from by
      simp only [Category.assoc]]
    rw [ht, Category.id_comp]
  have hLU := dmEtaleDerivedPullbackLeftUnit hX hX' τ
  have hRU := dmEtaleDerivedPullbackRightUnit hX hX' τ
  have hθ_coh : uY.inv.app (Lτ.obj K₁) ≫
      (dmDerivedPullbackCompIso τ (𝟙 (St X')) hX hX' hX').inv.app K₁ ≫
      (dmEtaleDerivedTwoMorphism hX hX' θ₂).hom.app K₁ ≫
      (dmDerivedPullbackCompIso (𝟙 (St X)) τ hX hX hX').hom.app K₁ =
    Lτ.map (uX.inv.app K₁) := by
    have htr := dmEtaleDerivedPullbackVerticalComposition hX hX'
      (Bicategory.leftUnitor τ) (Bicategory.rightUnitor τ).symm
    have htwo : (dmEtaleDerivedTwoMorphism hX hX' θ₂).hom.app K₁ =
        (dmEtaleDerivedTwoMorphism hX hX' (Bicategory.leftUnitor τ)).hom.app K₁ ≫
          (dmEtaleDerivedTwoMorphism hX hX' (Bicategory.rightUnitor τ)).inv.app K₁ := by
      have hsymm : (dmEtaleDerivedTwoMorphism hX hX' (Bicategory.rightUnitor τ).symm).hom.app K₁ =
          (dmEtaleDerivedTwoMorphism hX hX' (Bicategory.rightUnitor τ)).inv.app K₁ := by
        have hcomp := dmEtaleDerivedPullbackVerticalComposition hX hX'
          (Bicategory.rightUnitor τ) (Bicategory.rightUnitor τ).symm
        have hrefl : (Bicategory.rightUnitor τ) ≪≫ (Bicategory.rightUnitor τ).symm = Iso.refl _ :=
          Iso.ext (by simp)
        rw [hrefl] at hcomp
        have h1 := congrArg (fun e => e.hom.app K₁) hcomp
        simp only [Iso.trans_hom, NatTrans.comp_app, dmEtaleDerivedTwoMorphism_refl_app] at h1
        calc
          (dmEtaleDerivedTwoMorphism hX hX' (Bicategory.rightUnitor τ).symm).hom.app K₁
            = (dmEtaleDerivedTwoMorphism hX hX' (Bicategory.rightUnitor τ)).inv.app K₁ ≫
                ((dmEtaleDerivedTwoMorphism hX hX' (Bicategory.rightUnitor τ)).hom.app K₁ ≫
                 (dmEtaleDerivedTwoMorphism hX hX' (Bicategory.rightUnitor τ).symm).hom.app K₁) := by
                rw [Iso.inv_hom_id_app_assoc]
          _ = (dmEtaleDerivedTwoMorphism hX hX' (Bicategory.rightUnitor τ)).inv.app K₁ := by
                rw [← h1, Category.comp_id]
      rw [show θ₂ = Bicategory.leftUnitor τ ≪≫ (Bicategory.rightUnitor τ).symm from rfl, htr]
      simp only [Iso.trans_hom, NatTrans.comp_app, hsymm]
    have hLapp : (dmEtaleDerivedTwoMorphism hX hX' (Bicategory.leftUnitor τ)).hom.app K₁ =
        (dmDerivedPullbackCompIso τ (𝟙 (St X')) hX hX' hX').hom.app K₁ ≫
          uY.hom.app (Lτ.obj K₁) := by
      have h := congrArg (fun e => e.hom.app K₁) hLU
      simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
        Functor.whiskerLeft_app, Functor.rightUnitor_hom_app] at h
      change _ = _ ≫ uY.hom.app (Lτ.obj K₁) ≫ 𝟙 _ at h
      rw [Category.comp_id] at h
      exact h
    have hRapp : (dmEtaleDerivedTwoMorphism hX hX' (Bicategory.rightUnitor τ)).inv.app K₁ =
        Lτ.map (uX.inv.app K₁) ≫
          (dmDerivedPullbackCompIso (𝟙 (St X)) τ hX hX hX').inv.app K₁ := by
      have h := congrArg (fun e => e.inv.app K₁) hRU
      simp only [Iso.trans_inv, NatTrans.comp_app, Functor.isoWhiskerRight_inv,
        Functor.whiskerRight_app, Functor.leftUnitor_inv_app, Category.id_comp] at h
      exact h
    rw [htwo, hLapp, hRapp]
    simp only [Category.assoc, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app]
    exact Category.comp_id _
  exact cotangent_comm_algebra Lτ (dmStackDerivedPullback (𝟙 (St X)) hX hX) L₁
    (dmStackDerivedPullback ((Pseudofunctor.StrongTrans.id (St X')).vcomp τ) hX hX')
    (dmStackDerivedPullback (τ.vcomp (Pseudofunctor.StrongTrans.id (St X))) hX hX')
    uX uY
    (dmDerivedPullbackCompIso τ (𝟙 (St X')) hX hX' hX')
    (dmDerivedPullbackCompIso (𝟙 (St X)) τ hX hX hX')
    (dmEtaleDerivedTwoMorphism hX hX' θ₂)
    D₁ D₄ D₃ D₂ hcomp_eq hθ_coh

end HodgeAtoms.Stack
