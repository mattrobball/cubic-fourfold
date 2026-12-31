module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bfExtensionCriterionAffineLocalHomology.descent

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmDerivedPullbackIdentityIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmEtaleDerivedTwoMorphism

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_descent_paste

public section
namespace HodgeAtoms
open HodgeAtoms.Stack CategoryTheory Bicategory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
universe u

set_option backward.isDefEq.respectTransparency false in
/-- Inverse cotangent base change evaluated on a section agrees with
the cotangent square of the section, including its two retraction cells. -/
theorem bigJFixed_cotangent_section
    {X S Y T : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (hS : IsAlgebraicStack S) (hT : IsAlgebraicStack T)
    {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {q : Y.toSchPseudofunctor ⟶ T.toSchPseudofunctor}
    {g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {h : T.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {s : X.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
    {t : S.toSchPseudofunctor ⟶ T.toSchPseudofunctor}
    (e : g ≫ p ≅ q ≫ h) (v : s ≫ q ≅ p ≫ t)
    (r : s ≫ g ≅ 𝟙 X.toSchPseudofunctor) (b : t ≫ h ≅ 𝟙 S.toSchPseudofunctor)
    (coh : whiskerRightIso r p ≪≫ (leftUnitor p ≪≫ (rightUnitor p).symm) =
      (associator s g p ≪≫ whiskerLeftIso s e ≪≫ (associator s q h).symm ≪≫
        whiskerRightIso v h ≪≫ associator p t h) ≪≫ whiskerLeftIso p b)
    (A : RelativeDmCotangentPresentation p) (B : RelativeDmCotangentPresentation q)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)))]
    (hc : IsIso (RelativeDmCotangentDescent hX hY hS hT p q g h e A B).val) :
    let L := dmStackDerivedPullback s hY hX
    let u := (dmDerivedPullbackCompIso g s hX hY hX).symm ≪≫
      dmEtaleDerivedTwoMorphism hX hX r ≪≫ dmDerivedPullbackIdentityIso X hX
    L.map (inv (RelativeDmCotangentDescent hX hY hS hT p q g h e A B).val) ≫
        u.hom.app (A.cotangentObject hX hS) =
      (RelativeDmCotangentDescent hY hX hT hS q p s t v B A).val := by
  have past := relativeDmCotangent_pasting hX hY hX hS hT hS g h s t e v A B A
  have cell := relativeDmCotangentDescent_val_transport (A := A) (A' := A)
    hX hX hS hS (e₁ := associator s g p ≪≫ whiskerLeftIso s e ≪≫
      (associator s q h).symm ≪≫ whiskerRightIso v h ≪≫ associator p t h)
    (e₂ := leftUnitor p ≪≫ (rightUnitor p).symm) r b coh
  dsimp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app]
  rw [← past.1, cell, relativeDmCotangentDescent_comp hX hY hX hS hT hS A B A, Iso.hom_inv_id_app_assoc, Iso.inv_hom_id_app_assoc,
    ← Functor.map_comp_assoc, IsIso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]

end HodgeAtoms
