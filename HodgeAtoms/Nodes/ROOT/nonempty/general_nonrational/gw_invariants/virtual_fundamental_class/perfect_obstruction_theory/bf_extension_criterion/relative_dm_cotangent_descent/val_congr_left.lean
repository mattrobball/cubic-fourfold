module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_chart_map_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmEtaleDerivedTwoMorphism

public section

open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {X S X' S' : StackInGroupoids.{u}}
variable {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor} {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
variable (g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor) (h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
variable (e : g ≫ f ≅ f' ≫ h)
variable (A : RelativeDmCotangentPresentation f) (A' : RelativeDmCotangentPresentation f')
variable (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
variable (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
variable [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
  (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))]
variable [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
  (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor)))]


/-- Changing the left arrow of the square by an isomorphic arrow, compatibly
with the invertible cell, changes the descended cotangent comparison by
precomposition with the derived-pullback comparison of the 2-cell. -/
theorem relativeDmCotangentDescent_val_congr_left
    {g' : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {e' : g' ≫ f ≅ f' ≫ h} {α : g ≅ g'}
    (hcompat : Bicategory.whiskerRightIso α f ≪≫ e' = e) :
    (dmEtaleDerivedTwoMorphism hX hX' α).hom.app (A.cotangentObject hX hS) ≫
      (RelativeDmCotangentDescent hX hX' hS hS' f f' g' h e' A A').val =
    (RelativeDmCotangentDescent hX hX' hS hS' f f' g h e A A').val := by
  obtain ⟨C, ⟨P⟩, Q, hflat, het⟩ := relativeDmCotangentCommonRefinement A A' g h e
  letI : AlgebraicGeometry.Flat Q.baseMap := hflat
  letI : IsIso (Q.cotangentMap hX' hX' hS' hS') :=
    relativeDmCotangentRefinement_isIso Q het hX' hS'
  have hcompat' : Bicategory.whiskerRightIso α f ≪≫ e' =
      e ≪≫ Bicategory.whiskerLeftIso f' (Iso.refl h) := by
    rw [hcompat]
    apply Iso.ext
    simp only [Iso.trans_hom, Iso.refl_hom, Bicategory.whiskerLeftIso_hom,
      Bicategory.whiskerLeft_id, Category.comp_id]
  have href₀ := relativeDmCotangentDescent_refinement (hX := hX) (hX' := hX')
    (hS := hS) (hS' := hS') (g := g) (h := h) (e := e) (A := A) (A' := A')
    C P Q
  have href₁ := relativeDmCotangentDescent_refinement (hX := hX) (hX' := hX')
    (hS := hS) (hS' := hS') (g := g') (h := h) (e := e') (A := A) (A' := A')
    C (P.transport α (Iso.refl h) e' hcompat') Q
  have htrans₁ := RelativeDmCotangentPresentationMap.cotangentMap_transport
    hX hX' hS hS' P α (Iso.refl h) e' hcompat'
  apply (cancel_mono ((dmDerivedPullbackIdentityIso X' hX').inv.app
    (A'.cotangentObject hX' hS') ≫ Q.cotangentMap hX' hX' hS' hS')).mp
  calc ((dmEtaleDerivedTwoMorphism hX hX' α).hom.app (A.cotangentObject hX hS) ≫
        (RelativeDmCotangentDescent hX hX' hS hS' f f' g' h e' A A').val) ≫
        ((dmDerivedPullbackIdentityIso X' hX').inv.app (A'.cotangentObject hX' hS') ≫
          Q.cotangentMap hX' hX' hS' hS')
      = (dmEtaleDerivedTwoMorphism hX hX' α).hom.app (A.cotangentObject hX hS) ≫
          ((RelativeDmCotangentDescent hX hX' hS hS' f f' g' h e' A A').val ≫
            ((dmDerivedPullbackIdentityIso X' hX').inv.app (A'.cotangentObject hX' hS') ≫
              Q.cotangentMap hX' hX' hS' hS')) := Category.assoc _ _ _
    _ = (dmEtaleDerivedTwoMorphism hX hX' α).hom.app (A.cotangentObject hX hS) ≫
          ((dmEtaleDerivedTwoMorphism hX hX' α).inv.app (A.cotangentObject hX hS) ≫
            P.cotangentMap hX hX' hS hS') := by rw [href₁, htrans₁]
    _ = P.cotangentMap hX hX' hS hS' :=
        Iso.hom_inv_id_app_assoc (dmEtaleDerivedTwoMorphism hX hX' α) _ _
    _ = (RelativeDmCotangentDescent hX hX' hS hS' f f' g h e A A').val ≫
          ((dmDerivedPullbackIdentityIso X' hX').inv.app (A'.cotangentObject hX' hS') ≫
            Q.cotangentMap hX' hX' hS' hS') := href₀.symm

end HodgeAtoms.Stack
