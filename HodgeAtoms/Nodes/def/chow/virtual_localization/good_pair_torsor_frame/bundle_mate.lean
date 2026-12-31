module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_etalePullbackComparison
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_etalePullbackComparison.api
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.slice_modification_total_naturality_public.totalModificationComponent_naturality
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_morphism_restriction_laws.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageTwoIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_two_cell_section_pair_iso
import StacksFrontier.CategoryTheory.Bicategory.CoGrothendieckInverseImageDescent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.coherence_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_to_etale_pullback_iso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtaleSection.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image.api.map_app
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map.api

import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackProjectiveBundleEtaleComparisonMate
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackProjectiveBundleNativeMate

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence.etale_ringed_topos_composition_pentagon
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u
attribute [local instance] CategoryTheory.uliftCategory
section
attribute [local irreducible] Sheaf.modulePullback Sheaf.modulePullbackDirectImageAdjunction
  stackFiniteLocallyFree_pullback stackFiniteLocallyFree_toEtale
/-- On direct images, the comparison for a modification is computed on section pairs
by whiskering their two-cells. -/
private theorem dmBundleCell_transpose {X X' : StackInGroupoids.{u}}
    (h : IsDeligneMumford X) (h' : IsDeligneMumford X')
    {g₁ g₂ : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor} (γ : g₁ ≅ g₂)
    (F : StackFiniteLocallyFreeModule X)
    (δ : (stackFiniteLocallyFree_pullback g₂ F).carrier ⟶ (stackFiniteLocallyFree_pullback g₁ F).carrier)
    (N : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor)))
    (u₁ : (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj (stackFiniteLocallyFree_toEtale F) ⟶
      (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g₁ h h')).obj N)
    (u₂ : (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj (stackFiniteLocallyFree_toEtale F) ⟶
      (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g₂ h h')).obj N)
    (hN : N = (SheafOfModules.restrictScalars (structureSheafComparison X').hom).obj
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g₁ F)))
    (hu₁ : ∀ (V : (AlgebraicSpaceEtaleObject X.toSchPseudofunctor)ᵒᵖ)
      (s : ModuleCat.sectionsSubmodule (etaleSectionsFunctor F.carrier V.unop)),
      ∃ v : ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g₁ h h')).obj N).val.obj V,
        v = ((u₁.val.app V).hom (stackFiniteLocallyFree_toEtaleSection F V s)) ∧ HEq v
        ((((Sheaf.modulePullbackDirectImageAdjunction _ _ (inducedEtaleRingedToposMorphism g₁ h h')).homEquiv _ _
          (stackFiniteLocallyFree_etalePullbackComparison g₁ h h' F)).val.app V).hom (stackFiniteLocallyFree_toEtaleSection F V s)))
    (hu₂ : ∀ (V : (AlgebraicSpaceEtaleObject X.toSchPseudofunctor)ᵒᵖ)
      (s : ModuleCat.sectionsSubmodule (etaleSectionsFunctor F.carrier V.unop)),
      ∃ v : ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g₂ h h')).obj N).val.obj V,
        v = ((u₂.val.app V).hom (stackFiniteLocallyFree_toEtaleSection F V s)) ∧ HEq v
        ((((Sheaf.modulePullbackDirectImageAdjunction _ _ (inducedEtaleRingedToposMorphism g₂ h h')).homEquiv _ _
          (stackFiniteLocallyFree_etalePullbackComparison g₂ h h' F ≫
            (SheafOfModules.restrictScalars (structureSheafComparison X').hom).map (stackFiniteLocallyFree_toEtaleMap δ))).val.app V).hom
              (stackFiniteLocallyFree_toEtaleSection F V s)))
    (hsec : ∀ (V : (AlgebraicSpaceEtaleObject X.toSchPseudofunctor)ᵒᵖ)
      (W : (AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)ᵒᵖ)
      (s : ModuleCat.sectionsSubmodule (etaleSectionsFunctor F.carrier V.unop))
      (p : ((sectionPairFunctor g₂ h h').obj V.unop).obj.obj W),
      ∃ (r : ((sectionPairFunctor g₁ h h').obj V.unop).obj.obj W)
        (t : ModuleCat.sectionsSubmodule (etaleSectionsFunctor (stackFiniteLocallyFree_pullback g₁ F).carrier W.unop)),
        r = ⟨p.1, p.2 ≪≫ Bicategory.whiskerLeftIso W.unop.v γ.symm⟩ ∧
        t = stackFiniteLocallyFree_etalePullbackSection g₁ h h' F V.unop s W.unop r ∧
        ∀ j, δ.val.app (op (etaleElemToCoGroth W.unop j))
          ((stackFiniteLocallyFree_etalePullbackSection g₂ h h' F V.unop s W.unop p).1 j) = t.1 j) :
    u₁ ≫ (Sheaf.moduleDirectImageTwoIso (etaleRingedToposTwoCellIso h h' γ)).inv.app N = u₂ := by
  apply SheafOfModules.hom_ext
  ext V z
  obtain ⟨s, hs⟩ := (stackFiniteLocallyFree_toEtaleSection_bijective F V).2 z
  subst z
  apply stackProjectiveBundle_castEval_ext g₂ h h' N V.unop
  intro W p
  obtain ⟨r, t, hr, ht, hδ⟩ := hsec V (op W) s p
  obtain ⟨v₁, hv₁, hv₁'⟩ := hu₁ V s
  obtain ⟨v₂, hv₂, hv₂'⟩ := hu₂ V s
  change etaleDirectImageCastEval g₂ h h' V.unop
    ((((Sheaf.moduleDirectImageTwoIso (etaleRingedToposTwoCellIso h h' γ)).inv.app N).val.app V).hom
      ((u₁.val.app V).hom (stackFiniteLocallyFree_toEtaleSection F V s))) W p =
    etaleDirectImageCastEval g₂ h h' V.unop
      ((u₂.val.app V).hom (stackFiniteLocallyFree_toEtaleSection F V s)) W p
  rw [← hv₁, ← hv₂]
  cases V with
  | op V =>
    have h₁ := stackProjectiveBundle_castEval_transpose_heq g₁ h h' F V W s r N v₁ hN hv₁'
    have h₂ := stackProjectiveBundle_castEval_transition_heq g₂ h h' F (stackFiniteLocallyFree_pullback g₁ F) δ V W
      (stackFiniteLocallyFree_etalePullbackComparison g₂ h h' F ≫
        (SheafOfModules.restrictScalars (structureSheafComparison X').hom).map (stackFiniteLocallyFree_toEtaleMap δ)) rfl
      p s t (stackFiniteLocallyFree_toEtaleSection F (op V) s)
      (stackFiniteLocallyFree_toEtaleSection (stackFiniteLocallyFree_pullback g₁ F) (op W) t) rfl rfl hδ N v₂ hN hv₂'
    subst r
    subst t
    have hb : etaleDirectImageCastEval g₂ h h' V
        ((((Sheaf.moduleDirectImageTwoIso (etaleRingedToposTwoCellIso h h' γ)).inv.app N).val.app (op V)).hom v₁) W p =
        etaleDirectImageCastEval g₁ h h' V v₁ W ⟨p.1, p.2 ≪≫ Bicategory.whiskerLeftIso W.v γ.symm⟩ := by
      refine (stackProjectiveBundle_castEval_raw g₂ h h' N V W _ p).trans ?_
      refine Eq.trans ?_ (stackProjectiveBundle_castEval_raw g₁ h h' N V W v₁ _).symm
      exact etaleTwoCell_beta_hom_eval h h' γ _ V _ W p
    exact eq_of_heq ((heq_of_eq hb).trans (h₁.trans h₂.symm))

end

/-- The étale bundle comparison respects a modification whenever the map of pullback
carriers is restriction along its components on the total category. -/
theorem etalePullbackComparison_of_modification {X X' : StackInGroupoids.{u}}
    (h : IsDeligneMumford X) (h' : IsDeligneMumford X')
    {g₁ g₂ : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor} (γ : g₁ ≅ g₂)
    (F : StackFiniteLocallyFreeModule X)
    (δ : (stackFiniteLocallyFree_pullback g₂ F).carrier ⟶
      (stackFiniteLocallyFree_pullback g₁ F).carrier)
    (hδ : ∀ y : X'.toSchPseudofunctor.CoGrothendieckᵒᵖ,
      δ.val.app y = F.carrier.val.map (totalModificationComponent γ y.unop).hom.op) :
    let M := (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
      (stackFiniteLocallyFree_toEtale F)
    let A := (Sheaf.modulePullbackTwoIso.{u + 1} (etaleRingedToposTwoCellIso h h' γ)).app M
    let R := SheafOfModules.restrictScalars (structureSheafComparison X').hom
    let C := stackFiniteLocallyFree_etalePullbackComparison g₂ h h' F
    A.inv ≫ stackFiniteLocallyFree_etalePullbackComparison g₁ h h' F =
      C ≫ R.map (stackFiniteLocallyFree_toEtaleMap δ) := by
  have hsec : ∀ (V : (AlgebraicSpaceEtaleObject X.toSchPseudofunctor)ᵒᵖ)
      (W : (AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)ᵒᵖ)
      (s : ModuleCat.sectionsSubmodule (etaleSectionsFunctor F.carrier V.unop))
      (p : ((sectionPairFunctor g₂ h h').obj V.unop).obj.obj W),
      let w : (ofAlgSpace W.unop.V).toSchPseudofunctor ⟶ X'.toSchPseudofunctor := W.unop.v
      let r : ((sectionPairFunctor g₁ h h').obj V.unop).obj.obj W :=
        ⟨p.1, p.2 ≪≫ Bicategory.whiskerLeftIso w γ.symm⟩
      let s₁ := stackFiniteLocallyFree_etalePullbackSection g₁ h h' F V.unop s W.unop r
      let s₂ := stackFiniteLocallyFree_etalePullbackSection g₂ h h' F V.unop s W.unop p
      ∀ j, δ.val.app (op (etaleElemToCoGroth W.unop j)) (s₂.1 j) = s₁.1 j := by
    intro V W s p w r s₁ s₂ j
    have h₁ := stackFiniteLocallyFree_etalePullbackSection_apply g₁ h h' F V.unop s W.unop r j
    have h₂ := stackFiniteLocallyFree_etalePullbackSection_apply g₂ h h' F V.unop s W.unop p j
    dsimp only [s₁, s₂]
    rw [h₂, h₁, hδ]
    let y := etaleElemToCoGroth W.unop j
    let k := (NatTrans.mapElements p.1.hom).obj j
    let σ := (totalModificationComponent γ y).hom
    let q₂ : (Pseudofunctor.CoGrothendieck.map g₂).obj y ⟶ etaleElemToCoGroth V.unop k :=
      { base := 𝟙 j.1.unop
        fiber := (p.2.inv.as.app ⟨j.1⟩).toNatTrans.app (ULift.up (Discrete.mk j.2)) ≫
          (X.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app _ }
    let q₁ : (Pseudofunctor.CoGrothendieck.map g₁).obj y ⟶ etaleElemToCoGroth V.unop k :=
      { base := 𝟙 j.1.unop
        fiber := (r.2.inv.as.app ⟨j.1⟩).toNatTrans.app (ULift.up (Discrete.mk j.2)) ≫
          (X.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app _ }
    have hq : σ ≫ q₂ = q₁ := by
      dsimp only [σ]
      rw [totalModificationComponent_hom]
      set_option backward.isDefEq.respectTransparency false in
        rw [Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.ι_map_comp_eq]
      refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
      simp only [eqToHom_refl, Category.comp_id]
      dsimp only [q₁, q₂, r, w]
      simp only [Iso.trans_inv, Bicategory.whiskerLeftIso_inv, Iso.symm_inv]
      change _ ≫ (_ ≫ _) = (_ ≫ _) ≫ _
      exact (Category.assoc _ _ _).symm
    change F.carrier.val.map σ.op (F.carrier.val.map q₂.op (s.1 k)) =
      F.carrier.val.map q₁.op (s.1 k)
    exact (F.carrier.val.map_comp_apply q₂.op σ.op (s.1 k)).symm.trans
      (congrArg (fun q : (Pseudofunctor.CoGrothendieck.map g₁).obj y ⟶
        etaleElemToCoGroth V.unop k => F.carrier.val.map q.op (s.1 k)) hq)

  dsimp only
  let M := (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj (stackFiniteLocallyFree_toEtale F)
  let R := SheafOfModules.restrictScalars (structureSheafComparison X').hom
  let C := stackFiniteLocallyFree_etalePullbackComparison g₂ h h' F
  let e := etaleRingedToposTwoCellIso h h' γ
  let P := Sheaf.modulePullbackDirectImageAdjunction _ _ (inducedEtaleRingedToposMorphism g₁ h h')
  let Q := Sheaf.modulePullbackDirectImageAdjunction _ _ (inducedEtaleRingedToposMorphism g₂ h h')
  let d := R.map (stackFiniteLocallyFree_toEtaleMap δ)
  let c := stackFiniteLocallyFree_etalePullbackComparison g₁ h h' F
  let N := (SheafOfModules.restrictScalars (structureSheafComparison X').hom).obj
    (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g₁ F))
  have hm : conjugateEquiv P Q (Sheaf.modulePullbackTwoIso e).inv =
      (Sheaf.moduleDirectImageTwoIso e).inv := by
    have he := congrArg Iso.inv (Sheaf.modulePullbackTwoIso_def e)
    rw [he, conjugateIsoEquiv_symm_apply_inv]
    exact (conjugateEquiv P Q).apply_symm_apply _
  have transport {C₀ D₀ : Type (u + 2)} [Category.{u + 1} C₀] [Category.{u + 1} D₀]
      {L₁ L₂ : C₀ ⥤ D₀} {R₁ R₂ : D₀ ⥤ C₀} (P₀ : L₁ ⊣ R₁) (Q₀ : L₂ ⊣ R₂)
      (α : L₂ ⟶ L₁) (β : R₁ ⟶ R₂) (hβ : conjugateEquiv P₀ Q₀ α = β)
      {m : C₀} {n : D₀} (c₀ : L₁.obj m ⟶ n) (d₀ : L₂.obj m ⟶ n)
      (h : P₀.homEquiv m n c₀ ≫ β.app n = Q₀.homEquiv m n d₀) : α.app m ≫ c₀ = d₀ := by
    apply (Q₀.homEquiv m n).injective
    rw [← P₀.homEquiv_conjugateEquiv Q₀ α c₀, hβ]
    exact h
  refine transport P Q (Sheaf.modulePullbackTwoIso e).inv (Sheaf.moduleDirectImageTwoIso e).inv
    hm c (C ≫ d) ?_
  apply dmBundleCell_transpose h h' γ F δ _ _ _ rfl
  · intro V s
    exact ⟨_, rfl, HEq.rfl⟩
  · intro V s
    exact ⟨_, rfl, HEq.rfl⟩
  · intro V W s p
    exact ⟨_, _, rfl, rfl, hsec V W s p⟩

end HodgeAtoms.Stack
