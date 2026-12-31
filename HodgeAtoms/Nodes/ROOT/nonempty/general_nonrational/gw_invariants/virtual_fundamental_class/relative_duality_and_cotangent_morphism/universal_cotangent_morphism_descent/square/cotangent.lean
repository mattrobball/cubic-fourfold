module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.base_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.cotangent_morphism_descent_on_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.cotangent_morphism_descent_on_square.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_affine
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_chart_map_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_chart_map_unit_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_chart_map_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_chart_map_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.api.relative_dm_cotangent_identity_descent_isIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.dm_cotangent_presentation_iso_naturality_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.api.val
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence.dmEtaleDerivedPullbackLeftUnit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison.api.dmEtaleDerivedTwoMorphism_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child5_public.totalPullbackTwoMorphismComparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child5_public.totalPullbackTwoMorphismComparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.coherence_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso.api.etaleRingedToposTwoCellIso_trans
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso.api.etaleRingedToposTwoCellIso_eqToIso_alpha
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_alpha_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.bicategory

@[expose] public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

theorem sqPaste : ∀ {X S X' S' X'' S'' : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X') (hX'' : IsDeligneMumford X'')
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S') (hS'' : IsAlgebraicStack S'')
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {f'' : X''.toSchPseudofunctor ⟶ S''.toSchPseudofunctor}
    {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {g' : X''.toSchPseudofunctor ⟶ X'.toSchPseudofunctor}
    {h' : S''.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {e : g ≫ f ≅ f' ≫ h} {e' : g' ≫ f' ≅ f'' ≫ h'}
    (A : RelativeDmCotangentPresentation f) (A' : RelativeDmCotangentPresentation f')
    (A'' : RelativeDmCotangentPresentation f'')
    [HasDerivedCategory.{1} (SheafOfModules.{1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))]
    [HasDerivedCategory.{1} (SheafOfModules.{1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor)))]
    [HasDerivedCategory.{1} (SheafOfModules.{1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X''.toSchPseudofunctor)))] ,
    (RelativeDmCotangentDescent hX hX'' hS hS'' f f'' (g' ≫ g) (h' ≫ h)
        ((Bicategory.associator g' g f) ≪≫ Bicategory.whiskerLeftIso g' e ≪≫
          (Bicategory.associator g' f' h).symm ≪≫ Bicategory.whiskerRightIso e' h ≪≫
          Bicategory.associator f'' h' h) A A'').val =
      (dmDerivedPullbackCompIso g g' hX hX' hX'').hom.app
          (A.cotangentObject hX hS) ≫
        (dmStackDerivedPullback g' hX' hX'').map
          (RelativeDmCotangentDescent hX hX' hS hS' f f' g h e A A').val ≫
        (RelativeDmCotangentDescent hX' hX'' hS' hS'' f' f'' g' h' e' A' A'').val := by
  intro X S X' S' X'' S'' hX hX' hX'' hS hS' hS'' f f' f'' g h g' h' e e' A A' A'' inst1 inst2 inst3
  obtain ⟨B1, ⟨P1⟩, Q1, hflat1, het1⟩ := relativeDmCotangentCommonRefinement A A' g h e
  obtain ⟨B2, ⟨P2⟩, Q2, hflat2, het2⟩ := relativeDmCotangentCommonRefinement B1 A'' g' h' e'
  letI : AlgebraicGeometry.Flat Q2.baseMap := hflat2
  have hQ2iso : IsIso (Q2.cotangentMap hX'' hX'' hS'' hS'') :=
    relativeDmCotangentRefinement_isIso Q2 het2 hX'' hS''
  have hRight := sqRightCompat (f' := f') (f'' := f'') (g' := g') (h' := h') (e' := e')
  have hD1 := relativeDmCotangentDescent_refinement g h e A A' hX hX' hS hS' B1 P1 Q1
  have hD2 := relativeDmCotangentDescent_refinement g' h' e' A' A'' hX' hX'' hS' hS'' B2
    ((P2.comp Q1).transport (Bicategory.rightUnitor g') (Bicategory.rightUnitor h') e' hRight) Q2
  have hUnit := (RelativeDmCotangentPresentationMap.cotangentMap_unit_comp
    hX' hX'' hS' hS'' (g := g') (h := h') (e := e')).2 Q1 P2 hRight
  have hPaste := relativeDmCotangentDescent_refinement (g' ≫ g) (h' ≫ h)
    ((Bicategory.associator g' g f) ≪≫ Bicategory.whiskerLeftIso g' e ≪≫
      (Bicategory.associator g' f' h).symm ≪≫ Bicategory.whiskerRightIso e' h ≪≫
      Bicategory.associator f'' h' h) A A'' hX hX'' hS hS'' B2 (P2.comp P1) Q2
  have hComp := RelativeDmCotangentPresentationMap.cotangentMap_comp
    hX hX' hX'' hS hS' hS'' P2 P1
  apply (cancel_mono ((dmDerivedPullbackIdentityIso X'' hX'').inv.app
      (A''.cotangentObject hX'' hS'') ≫ Q2.cotangentMap hX'' hX'' hS'' hS'')).mp
  rw [hPaste]
  simp only [Category.assoc]
  rw [hD2, hUnit]
  simp only [← Category.assoc, ← Functor.map_comp]
  simp only [Category.assoc]
  rw [hD1]
  exact hComp

theorem sqDescTransport : ∀ {X S X' S' : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {g₁ g₂ : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {h₁ h₂ : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {e₁ : g₁ ≫ f ≅ f' ≫ h₁} {e₂ : g₂ ≫ f ≅ f' ≫ h₂}
    (α : g₁ ≅ g₂) (β : h₁ ≅ h₂)
    (hcompat : Bicategory.whiskerRightIso α f ≪≫ e₂ = e₁ ≪≫ Bicategory.whiskerLeftIso f' β)
    (A : RelativeDmCotangentPresentation f) (A' : RelativeDmCotangentPresentation f')
    [HasDerivedCategory.{1} (SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))]
    [HasDerivedCategory.{1} (SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor)))],
    (dmEtaleDerivedTwoMorphism hX hX' α).hom.app (A.cotangentObject hX hS) ≫
        (RelativeDmCotangentDescent hX hX' hS hS' f f' g₂ h₂ e₂ A A').val =
      (RelativeDmCotangentDescent hX hX' hS hS' f f' g₁ h₁ e₁ A A').val := by
  intro X S X' S' hX hX' hS hS' f f' g₁ g₂ h₁ h₂ e₁ e₂ α β hcompat A A' inst1 inst2
  obtain ⟨B, ⟨P⟩, Q, hflat, het⟩ := relativeDmCotangentCommonRefinement A A' g₁ h₁ e₁
  letI : AlgebraicGeometry.Flat Q.baseMap := hflat
  haveI : IsIso (Q.cotangentMap hX' hX' hS' hS') :=
    relativeDmCotangentRefinement_isIso Q het hX' hS'
  have href₂ := relativeDmCotangentDescent_refinement g₂ h₂ e₂ A A' hX hX' hS hS' B
    (P.transport α β e₂ hcompat) Q
  have href₁ := relativeDmCotangentDescent_refinement g₁ h₁ e₁ A A' hX hX' hS hS' B P Q
  have htrans := RelativeDmCotangentPresentationMap.cotangentMap_transport
    hX hX' hS hS' P α β e₂ hcompat
  apply (cancel_mono ((dmDerivedPullbackIdentityIso X' hX').inv.app
    (A'.cotangentObject hX' hS') ≫ Q.cotangentMap hX' hX' hS' hS')).mp
  rw [Category.assoc, href₂, htrans, ← Category.assoc, Iso.hom_inv_id_app, Category.id_comp]
  exact href₁.symm

theorem sqKeyCgenLeft : ∀ {X S X' S' : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {e : g ≫ f ≅ f' ≫ h}
    (A A₂ : RelativeDmCotangentPresentation f) (A₂' : RelativeDmCotangentPresentation f')
    [HasDerivedCategory.{1} (SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))]
    [HasDerivedCategory.{1} (SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor)))],
    (dmStackDerivedPullback g hX hX').map
        ((dmDerivedPullbackIdentityIso X hX).inv.app (A.cotangentObject hX hS) ≫
          (RelativeDmCotangentDescent hX hX hS hS f f
            (𝟙 X.toSchPseudofunctor) (𝟙 S.toSchPseudofunctor)
            ((Bicategory.leftUnitor f).trans (Bicategory.rightUnitor f).symm) A A₂).val) ≫
      (RelativeDmCotangentDescent hX hX' hS hS' f f' g h e A₂ A₂').val =
    (RelativeDmCotangentDescent hX hX' hS hS' f f' g h e A A₂').val := by
  intro X S X' S' hX hX' hS hS' f f' g h e A A₂ A₂' inst1 inst2
  have hp1 := sqPaste hX hX hX' hS hS hS' (f := f) (f' := f) (f'' := f')
    (g := 𝟙 X.toSchPseudofunctor) (h := 𝟙 S.toSchPseudofunctor)
    (e := (Bicategory.leftUnitor f).trans (Bicategory.rightUnitor f).symm)
    (g' := g) (h' := h) (e' := e) A A₂ A₂'
  have ht1 := sqDescTransport hX hX' hS hS' (Bicategory.rightUnitor g)
    (Bicategory.rightUnitor h)
    (sqRightCompat (f' := f) (f'' := f') (g' := g) (h' := h) (e' := e)) A A₂'
  have hI1 : (dmStackDerivedPullback g hX hX').map
        ((dmDerivedPullbackIdentityIso X hX).inv.app (A.cotangentObject hX hS)) ≫
      (dmDerivedPullbackCompIso (𝟙 X.toSchPseudofunctor) g hX hX hX').inv.app
        (A.cotangentObject hX hS) ≫
      (dmEtaleDerivedTwoMorphism hX hX' (Bicategory.rightUnitor g)).hom.app
        (A.cotangentObject hX hS) = 𝟙 _ := by
    rw [dmEtaleDerivedPullbackRightUnit hX hX' g]
    simp [Category.assoc, ← Functor.map_comp]
  have hA : (dmStackDerivedPullback g hX hX').map
        ((RelativeDmCotangentDescent hX hX hS hS f f
          (𝟙 X.toSchPseudofunctor) (𝟙 S.toSchPseudofunctor)
          ((Bicategory.leftUnitor f).trans (Bicategory.rightUnitor f).symm) A A₂).val) ≫
      (RelativeDmCotangentDescent hX hX' hS hS' f f' g h e A₂ A₂').val =
    (dmDerivedPullbackCompIso (𝟙 X.toSchPseudofunctor) g hX hX hX').inv.app
        (A.cotangentObject hX hS) ≫
      (dmEtaleDerivedTwoMorphism hX hX' (Bicategory.rightUnitor g)).hom.app
        (A.cotangentObject hX hS) ≫
      (RelativeDmCotangentDescent hX hX' hS hS' f f' g h e A A₂').val := by
    rw [ht1, hp1]
    simp only [← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]
  calc (dmStackDerivedPullback g hX hX').map
          ((dmDerivedPullbackIdentityIso X hX).inv.app (A.cotangentObject hX hS) ≫
            (RelativeDmCotangentDescent hX hX hS hS f f
              (𝟙 X.toSchPseudofunctor) (𝟙 S.toSchPseudofunctor)
              ((Bicategory.leftUnitor f).trans (Bicategory.rightUnitor f).symm) A A₂).val) ≫
        (RelativeDmCotangentDescent hX hX' hS hS' f f' g h e A₂ A₂').val
      = (dmStackDerivedPullback g hX hX').map
          ((dmDerivedPullbackIdentityIso X hX).inv.app (A.cotangentObject hX hS)) ≫
        ((dmStackDerivedPullback g hX hX').map
          ((RelativeDmCotangentDescent hX hX hS hS f f
            (𝟙 X.toSchPseudofunctor) (𝟙 S.toSchPseudofunctor)
            ((Bicategory.leftUnitor f).trans (Bicategory.rightUnitor f).symm) A A₂).val) ≫
          (RelativeDmCotangentDescent hX hX' hS hS' f f' g h e A₂ A₂').val) := by
        rw [Functor.map_comp]; simp only [Category.assoc]
    _ = (dmStackDerivedPullback g hX hX').map
          ((dmDerivedPullbackIdentityIso X hX).inv.app (A.cotangentObject hX hS)) ≫
        ((dmDerivedPullbackCompIso (𝟙 X.toSchPseudofunctor) g hX hX hX').inv.app
          (A.cotangentObject hX hS) ≫
        (dmEtaleDerivedTwoMorphism hX hX' (Bicategory.rightUnitor g)).hom.app
          (A.cotangentObject hX hS) ≫
        (RelativeDmCotangentDescent hX hX' hS hS' f f' g h e A A₂').val) := by
        rw [hA]
    _ = (RelativeDmCotangentDescent hX hX' hS hS' f f' g h e A A₂').val := by
        simp only [← Category.assoc, hI1, Category.id_comp]

theorem sqKeyCgenRight : ∀ {X S X' S' : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {e : g ≫ f ≅ f' ≫ h}
    (A : RelativeDmCotangentPresentation f) (A' A₂' : RelativeDmCotangentPresentation f')
    [HasDerivedCategory.{1} (SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))]
    [HasDerivedCategory.{1} (SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor)))],
    (RelativeDmCotangentDescent hX hX' hS hS' f f' g h e A A').val ≫
        (dmDerivedPullbackIdentityIso X' hX').inv.app (A'.cotangentObject hX' hS') ≫
        (RelativeDmCotangentDescent hX' hX' hS' hS' f' f'
          (𝟙 X'.toSchPseudofunctor) (𝟙 S'.toSchPseudofunctor)
          ((Bicategory.leftUnitor f').trans (Bicategory.rightUnitor f').symm) A' A₂').val =
    (RelativeDmCotangentDescent hX hX' hS hS' f f' g h e A A₂').val := by
  intro X S X' S' hX hX' hS hS' f f' g h e A A' A₂' inst1 inst2
  have hp2 := sqPaste hX hX' hX' hS hS' hS' (f := f) (f' := f') (f'' := f')
    (g := g) (h := h) (e := e)
    (g' := 𝟙 X'.toSchPseudofunctor) (h' := 𝟙 S'.toSchPseudofunctor)
    (e' := (Bicategory.leftUnitor f').trans (Bicategory.rightUnitor f').symm) A A' A₂'
  have ht2 := sqDescTransport hX hX' hS hS' (Bicategory.leftUnitor g)
    (Bicategory.leftUnitor h)
    (sqLeftCompat (f₁ := f) (f₂ := f') (g := g) (h := h) (e := e)) A A₂'
  have hI2 : (dmDerivedPullbackIdentityIso X' hX').inv.app
        ((dmStackDerivedPullback g hX hX').obj (A.cotangentObject hX hS)) ≫
      (dmDerivedPullbackCompIso g (𝟙 X'.toSchPseudofunctor) hX hX' hX').inv.app
        (A.cotangentObject hX hS) ≫
      (dmEtaleDerivedTwoMorphism hX hX' (Bicategory.leftUnitor g)).hom.app
        (A.cotangentObject hX hS) = 𝟙 _ := by
    rw [dmEtaleDerivedPullbackLeftUnit hX hX' g]
    simp [Category.assoc]
  have hA : (dmStackDerivedPullback (𝟙 X'.toSchPseudofunctor) hX' hX').map
        ((RelativeDmCotangentDescent hX hX' hS hS' f f' g h e A A').val) ≫
      (RelativeDmCotangentDescent hX' hX' hS' hS' f' f'
        (𝟙 X'.toSchPseudofunctor) (𝟙 S'.toSchPseudofunctor)
        ((Bicategory.leftUnitor f').trans (Bicategory.rightUnitor f').symm) A' A₂').val =
    (dmDerivedPullbackCompIso g (𝟙 X'.toSchPseudofunctor) hX hX' hX').inv.app
        (A.cotangentObject hX hS) ≫
      (dmEtaleDerivedTwoMorphism hX hX' (Bicategory.leftUnitor g)).hom.app
        (A.cotangentObject hX hS) ≫
      (RelativeDmCotangentDescent hX hX' hS hS' f f' g h e A A₂').val := by
    rw [ht2, hp2]
    simp only [← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]
  calc (RelativeDmCotangentDescent hX hX' hS hS' f f' g h e A A').val ≫
          (dmDerivedPullbackIdentityIso X' hX').inv.app (A'.cotangentObject hX' hS') ≫
          (RelativeDmCotangentDescent hX' hX' hS' hS' f' f'
            (𝟙 X'.toSchPseudofunctor) (𝟙 S'.toSchPseudofunctor)
            ((Bicategory.leftUnitor f').trans (Bicategory.rightUnitor f').symm) A' A₂').val
      = (dmDerivedPullbackIdentityIso X' hX').inv.app
          ((dmStackDerivedPullback g hX hX').obj (A.cotangentObject hX hS)) ≫
        (dmStackDerivedPullback (𝟙 X'.toSchPseudofunctor) hX' hX').map
          ((RelativeDmCotangentDescent hX hX' hS hS' f f' g h e A A').val) ≫
        (RelativeDmCotangentDescent hX' hX' hS' hS' f' f'
          (𝟙 X'.toSchPseudofunctor) (𝟙 S'.toSchPseudofunctor)
          ((Bicategory.leftUnitor f').trans (Bicategory.rightUnitor f').symm) A' A₂').val := by
        have hnat := (dmDerivedPullbackIdentityIso X' hX').inv.naturality
          ((RelativeDmCotangentDescent hX hX' hS hS' f f' g h e A A').val)
        simp only [Functor.id_map] at hnat
        rw [← Category.assoc, hnat, Category.assoc]
        rfl
    _ = (dmDerivedPullbackIdentityIso X' hX').inv.app
          ((dmStackDerivedPullback g hX hX').obj (A.cotangentObject hX hS)) ≫
        ((dmDerivedPullbackCompIso g (𝟙 X'.toSchPseudofunctor) hX hX' hX').inv.app
          (A.cotangentObject hX hS) ≫
        (dmEtaleDerivedTwoMorphism hX hX' (Bicategory.leftUnitor g)).hom.app
          (A.cotangentObject hX hS) ≫
        (RelativeDmCotangentDescent hX hX' hS hS' f f' g h e A A₂').val) := by
        rw [hA]
    _ = (RelativeDmCotangentDescent hX hX' hS hS' f f' g h e A A₂').val := by
        simp only [← Category.assoc, hI2, Category.id_comp]

theorem sqTwoMorphismRefl : ∀ {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    (Z : DerivedCategory (DifferentialStackModules X)),
    (dmEtaleDerivedTwoMorphism hX hX (Iso.refl (𝟙 X.toSchPseudofunctor))).inv.app Z =
      𝟙 ((dmStackDerivedPullback (𝟙 X.toSchPseudofunctor) hX hX).obj Z) := by
  intro X hX Z
  obtain ⟨-, -, hVert, -⟩ := dmEtaleDerivedPullbackCoherence.choose_spec.choose_spec
  have h := hVert hX hX
    (@Iso.refl _ (Pseudofunctor.StrongTrans.homCategory
      (F := X.toSchPseudofunctor) (G := X.toSchPseudofunctor)) (𝟙 X.toSchPseudofunctor))
    (@Iso.refl _ (Pseudofunctor.StrongTrans.homCategory
      (F := X.toSchPseudofunctor) (G := X.toSchPseudofunctor)) (𝟙 X.toSchPseudofunctor))
  simp only [Iso.trans_refl] at h
  have he : dmEtaleDerivedTwoMorphism hX hX (Iso.refl (𝟙 X.toSchPseudofunctor)) = Iso.refl _ := by
    have h2 := congrArg Iso.hom h
    simp only [Iso.trans_hom] at h2
    have h4 : (dmEtaleDerivedTwoMorphism hX hX (Iso.refl (𝟙 X.toSchPseudofunctor))).inv ≫ (dmEtaleDerivedTwoMorphism hX hX (Iso.refl (𝟙 X.toSchPseudofunctor))).hom =
        (dmEtaleDerivedTwoMorphism hX hX (Iso.refl (𝟙 X.toSchPseudofunctor))).inv ≫ ((dmEtaleDerivedTwoMorphism hX hX (Iso.refl (𝟙 X.toSchPseudofunctor))).hom ≫ (dmEtaleDerivedTwoMorphism hX hX (Iso.refl (𝟙 X.toSchPseudofunctor))).hom) :=
      congrArg (fun w => (dmEtaleDerivedTwoMorphism hX hX (Iso.refl (𝟙 X.toSchPseudofunctor))).inv ≫ w) h2
    simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp, Category.comp_id] at h4
    exact Iso.ext h4.symm
  rw [he]
  simp

end HodgeAtoms.Stack
