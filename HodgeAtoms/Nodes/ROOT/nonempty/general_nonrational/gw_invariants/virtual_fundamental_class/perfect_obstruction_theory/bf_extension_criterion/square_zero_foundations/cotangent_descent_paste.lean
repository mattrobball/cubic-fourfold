module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmEtaleDerivedTwoMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.val_congr_left
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_chart_map_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_chart_map_unit_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_chart_map_transport

/-!
# Pasting of descended cotangent maps

The cotangent map of a square of stacks, defined through smooth presentations, is compatible with
composition of squares. Two ways to write a square as a composite have the same cotangent map.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option hygiene false in
set_option quotPrecheck false in
local notation "ModuleSheaves" X:max =>
  SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing
    (StackInGroupoids.toSchPseudofunctor X)))

/-- Right-unitor pasting compatibility for identity squares on the source side. -/
private theorem rightUnitor_square_compat {𝓑 : Type (u + 2)} [Bicategory 𝓑]
    {X₁ X₂ S₁ S₂ : 𝓑}
    {f' : X₁ ⟶ S₁} {f'' : X₂ ⟶ S₂} {g' : X₂ ⟶ X₁} {h' : S₂ ⟶ S₁}
    {e' : g' ≫ f' ≅ f'' ≫ h'} :
    (Bicategory.rightUnitor g') ▷ᵢ f' ≪≫ e' =
      ((Bicategory.associator g' (𝟙 X₁) f' ≪≫
        Bicategory.whiskerLeftIso g'
          ((Bicategory.leftUnitor f') ≪≫ (Bicategory.rightUnitor f').symm) ≪≫
        (Bicategory.associator g' f' (𝟙 S₁)).symm ≪≫
        Bicategory.whiskerRightIso e' (𝟙 S₁) ≪≫
        Bicategory.associator f'' h' (𝟙 S₁)) ≪≫
        Bicategory.whiskerLeftIso f'' (Bicategory.rightUnitor h')) := by
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.symm_inv,
    Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom,
    Bicategory.whiskerLeft_comp, Category.assoc]
  have htri : (Bicategory.associator g' (𝟙 X₁) f').hom ≫ g' ◁ (Bicategory.leftUnitor f').hom =
      (Bicategory.rightUnitor g').hom ▷ f' := Bicategory.triangle g' f'
  rw [reassoc_of% htri]
  apply (cancel_epi ((Bicategory.rightUnitor g').hom ▷ f')).mpr
  have hρ1 : (g' ◁ (Bicategory.rightUnitor f').inv) ≫
        (Bicategory.associator g' f' (𝟙 S₁)).inv =
      (Bicategory.rightUnitor (g' ≫ f')).inv := by
    have h1 : (Bicategory.associator g' f' (𝟙 S₁)) ≪≫
          Bicategory.whiskerLeftIso g' (Bicategory.rightUnitor f') =
        Bicategory.rightUnitor (g' ≫ f') := by
      apply Iso.ext
      simp only [Iso.trans_hom, Bicategory.whiskerLeftIso_hom]
      exact (Bicategory.rightUnitor_comp g' f').symm
    have h2 := congrArg Iso.inv h1
    simpa only [Iso.trans_inv, Iso.symm_inv, Bicategory.whiskerLeftIso_inv] using h2
  have hρ2 : (Bicategory.associator f'' h' (𝟙 S₁)).hom ≫ f'' ◁ (Bicategory.rightUnitor h').hom =
      (Bicategory.rightUnitor (f'' ≫ h')).hom :=
    (Bicategory.rightUnitor_comp f'' h').symm
  have hnat : (Bicategory.rightUnitor (g' ≫ f')).inv ≫ (e'.hom ▷ (𝟙 S₁)) =
      e'.hom ≫ (Bicategory.rightUnitor (f'' ≫ h')).inv := by
    have h := Bicategory.rightUnitor_naturality e'.hom
    apply (cancel_mono (Bicategory.rightUnitor (f'' ≫ h')).hom).mp
    calc ((Bicategory.rightUnitor (g' ≫ f')).inv ≫ (e'.hom ▷ (𝟙 S₁))) ≫
          (Bicategory.rightUnitor (f'' ≫ h')).hom =
        (Bicategory.rightUnitor (g' ≫ f')).inv ≫ ((e'.hom ▷ (𝟙 S₁)) ≫
          (Bicategory.rightUnitor (f'' ≫ h')).hom) := Category.assoc _ _ _
      _ = (Bicategory.rightUnitor (g' ≫ f')).inv ≫
          ((Bicategory.rightUnitor (g' ≫ f')).hom ≫ e'.hom) := by rw [h]
      _ = e'.hom := by
          rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
      _ = (e'.hom ≫ (Bicategory.rightUnitor (f'' ≫ h')).inv) ≫
          (Bicategory.rightUnitor (f'' ≫ h')).hom := by
          rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [reassoc_of% hρ1, reassoc_of% hnat, hρ2]
  simp only [Iso.inv_hom_id, Category.comp_id]

/-- The descended cotangent map of two composable squares is the composite of the derived pullback of
the first one and the second one. -/
theorem relativeDmCotangentDescent_comp
    {X S X' S' X'' S'' : StackInGroupoids.{u}}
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
    [HasDerivedCategory.{u + 1} (ModuleSheaves X)]
    [HasDerivedCategory.{u + 1} (ModuleSheaves X')]
    [HasDerivedCategory.{u + 1} (ModuleSheaves X'')] :
    (RelativeDmCotangentDescent hX hX'' hS hS'' f f'' (g' ≫ g) (h' ≫ h)
        ((Bicategory.associator g' g f) ≪≫ Bicategory.whiskerLeftIso g' e ≪≫
          (Bicategory.associator g' f' h).symm ≪≫ Bicategory.whiskerRightIso e' h ≪≫
          Bicategory.associator f'' h' h) A A'').val =
      (dmDerivedPullbackCompIso g g' hX hX' hX'').hom.app
          (A.cotangentObject hX hS) ≫
        (dmStackDerivedPullback g' hX' hX'').map
          (RelativeDmCotangentDescent hX hX' hS hS' f f' g h e A A').val ≫
        (RelativeDmCotangentDescent hX' hX'' hS' hS'' f' f'' g' h' e' A' A'').val := by
  obtain ⟨B1, ⟨P1⟩, Q1, hflat1, het1⟩ := relativeDmCotangentCommonRefinement A A' g h e
  obtain ⟨B2, ⟨P2⟩, Q2, hflat2, het2⟩ := relativeDmCotangentCommonRefinement B1 A'' g' h' e'
  letI : AlgebraicGeometry.Flat Q2.baseMap := hflat2
  have hQ2iso : IsIso (Q2.cotangentMap hX'' hX'' hS'' hS'') :=
    relativeDmCotangentRefinement_isIso Q2 het2 hX'' hS''
  have hRight := rightUnitor_square_compat (𝓑 := SchPseudofunctor.{u})
    (f' := f') (f'' := f'') (g' := g') (h' := h') (e' := e')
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

/-- Two factorisations of a square through intermediate squares have the same cotangent map, up to
the 2-cell between the two composites of the sources. -/
theorem relativeDmCotangentDescent_comp_eq_comp
    {X S X₁ S₁ X₂ S₂ X₃ S₃ : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hX₁ : IsDeligneMumford X₁) (hX₂ : IsDeligneMumford X₂)
    (hX₃ : IsDeligneMumford X₃) (hS : IsAlgebraicStack S) (hS₁ : IsAlgebraicStack S₁)
    (hS₂ : IsAlgebraicStack S₂) (hS₃ : IsAlgebraicStack S₃)
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {f₁ : X₁.toSchPseudofunctor ⟶ S₁.toSchPseudofunctor}
    {f₂ : X₂.toSchPseudofunctor ⟶ S₂.toSchPseudofunctor}
    {f₃ : X₃.toSchPseudofunctor ⟶ S₃.toSchPseudofunctor}
    {g₁ : X₁.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {h₁ : S₁.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {k₁ : X₃.toSchPseudofunctor ⟶ X₁.toSchPseudofunctor}
    {l₁ : S₃.toSchPseudofunctor ⟶ S₁.toSchPseudofunctor}
    {g₂ : X₂.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {h₂ : S₂.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {k₂ : X₃.toSchPseudofunctor ⟶ X₂.toSchPseudofunctor}
    {l₂ : S₃.toSchPseudofunctor ⟶ S₂.toSchPseudofunctor}
    {e₁ : g₁ ≫ f ≅ f₁ ≫ h₁} {e₁' : k₁ ≫ f₁ ≅ f₃ ≫ l₁}
    {e₂ : g₂ ≫ f ≅ f₂ ≫ h₂} {e₂' : k₂ ≫ f₂ ≅ f₃ ≫ l₂}
    (θ : k₁ ≫ g₁ ≅ k₂ ≫ g₂) (β : l₁ ≫ h₁ ≅ l₂ ≫ h₂)
    (hθ : Bicategory.whiskerRightIso θ f ≪≫
        ((Bicategory.associator k₂ g₂ f) ≪≫ Bicategory.whiskerLeftIso k₂ e₂ ≪≫
          (Bicategory.associator k₂ f₂ h₂).symm ≪≫ Bicategory.whiskerRightIso e₂' h₂ ≪≫
          Bicategory.associator f₃ l₂ h₂) =
      ((Bicategory.associator k₁ g₁ f) ≪≫ Bicategory.whiskerLeftIso k₁ e₁ ≪≫
          (Bicategory.associator k₁ f₁ h₁).symm ≪≫ Bicategory.whiskerRightIso e₁' h₁ ≪≫
          Bicategory.associator f₃ l₁ h₁) ≪≫ Bicategory.whiskerLeftIso f₃ β)
    (A : RelativeDmCotangentPresentation f) (A₁ : RelativeDmCotangentPresentation f₁)
    (A₂ : RelativeDmCotangentPresentation f₂) (A₃ : RelativeDmCotangentPresentation f₃)
    [HasDerivedCategory.{u + 1} (ModuleSheaves X)]
    [HasDerivedCategory.{u + 1} (ModuleSheaves X₁)]
    [HasDerivedCategory.{u + 1} (ModuleSheaves X₂)]
    [HasDerivedCategory.{u + 1} (ModuleSheaves X₃)] :
    (dmDerivedPullbackCompIso g₁ k₁ hX hX₁ hX₃).hom.app (A.cotangentObject hX hS) ≫
        (dmStackDerivedPullback k₁ hX₁ hX₃).map
          (RelativeDmCotangentDescent hX hX₁ hS hS₁ f f₁ g₁ h₁ e₁ A A₁).val ≫
        (RelativeDmCotangentDescent hX₁ hX₃ hS₁ hS₃ f₁ f₃ k₁ l₁ e₁' A₁ A₃).val =
      (dmEtaleDerivedTwoMorphism hX hX₃ θ).hom.app (A.cotangentObject hX hS) ≫
        (dmDerivedPullbackCompIso g₂ k₂ hX hX₂ hX₃).hom.app (A.cotangentObject hX hS) ≫
        (dmStackDerivedPullback k₂ hX₂ hX₃).map
          (RelativeDmCotangentDescent hX hX₂ hS hS₂ f f₂ g₂ h₂ e₂ A A₂).val ≫
        (RelativeDmCotangentDescent hX₂ hX₃ hS₂ hS₃ f₂ f₃ k₂ l₂ e₂' A₂ A₃).val := by
  rw [← relativeDmCotangentDescent_comp hX hX₁ hX₃ hS hS₁ hS₃ (e := e₁) (e' := e₁') A A₁ A₃,
    ← relativeDmCotangentDescent_comp hX hX₂ hX₃ hS hS₂ hS₃ (e := e₂) (e' := e₂') A A₂ A₃]
  refine (relativeDmCotangentDescent_val_congr_bottom _ _ _ A A₃ hX hX₃ hS hS₃ (β := β) rfl).trans ?_
  exact (relativeDmCotangentDescent_val_congr_left _ _ _ A A₃ hX hX₃ hS hS₃ (α := θ) hθ).symm

end HodgeAtoms.Stack
