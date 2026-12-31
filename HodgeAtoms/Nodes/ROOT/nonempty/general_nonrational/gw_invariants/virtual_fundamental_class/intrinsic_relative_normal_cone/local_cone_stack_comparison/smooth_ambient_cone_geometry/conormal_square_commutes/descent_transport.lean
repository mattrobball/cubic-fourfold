module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmEtaleDerivedTwoMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_refinement_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_presentation_map_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_chart_map_transport

public section

open CategoryTheory Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The descended cotangent comparison over isomorphic squares differs by the derived
pullback comparison of the two source maps. -/
@[blueprint "cotangent_descent_two_cell_transport"]
theorem cotangentDescentTwoCellTransport
    {X S X' S' : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {g₁ g₂ : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {h₁ h₂ : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (α : g₁ ≅ g₂) (β : h₁ ≅ h₂)
    (e₁ : g₁ ≫ f ≅ f' ≫ h₁) (e₂ : g₂ ≫ f ≅ f' ≫ h₂)
    (hcompat : Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) α f ≪≫ e₂ =
      e₁ ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) f' β)
    (A : RelativeDmCotangentPresentation f) (A' : RelativeDmCotangentPresentation f')
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor)))] :
    (RelativeDmCotangentDescent hX hX' hS hS' f f' g₂ h₂ e₂ A A').val =
      (dmEtaleDerivedTwoMorphism hX hX' α).inv.app (A.cotangentObject hX hS) ≫
        (RelativeDmCotangentDescent hX hX' hS hS' f f' g₁ h₁ e₁ A A').val := by
  obtain ⟨B, ⟨P⟩, Q, hflat, het⟩ := relativeDmCotangentCommonRefinement A A' g₁ h₁ e₁
  letI : AlgebraicGeometry.Flat Q.baseMap := hflat
  have hQ : IsIso (Q.cotangentMap hX' hX' hS' hS') :=
    relativeDmCotangentRefinement_isIso Q het hX' hS'
  have h1 := relativeDmCotangentDescent_refinement g₁ h₁ e₁ A A' hX hX' hS hS' B P Q
  have h2 := relativeDmCotangentDescent_refinement g₂ h₂ e₂ A A' hX hX' hS hS' B
    (P.transport α β e₂ hcompat) Q
  have h3 := RelativeDmCotangentPresentationMap.cotangentMap_transport hX hX' hS hS' P α β e₂
    hcompat
  apply (cancel_mono ((dmDerivedPullbackIdentityIso X' hX').inv.app
    (A'.cotangentObject hX' hS') ≫ Q.cotangentMap hX' hX' hS' hS')).mp
  rw [h2, h3, ← h1]
  simp only [Category.assoc]

end HodgeAtoms.Stack
