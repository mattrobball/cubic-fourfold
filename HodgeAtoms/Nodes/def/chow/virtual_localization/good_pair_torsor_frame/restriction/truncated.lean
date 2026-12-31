module

public import HodgeAtoms.Nodes.Concepts.dm_derived_pullback_square_of_two_cell
import HodgeAtoms.Nodes.Concepts.dm_derived_pullback_square_of_two_cell.api
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory_public.dmTruncation
import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory_public.dmTruncation.functoriality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_descent_paste

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
universe u
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "tr(" Z ")" =>
  (DerivedCategory.TStructure.t (C := DifferentialStackModules Z)).truncGE (-1)

/-- Truncated pullback to the cotangent complex along two sides of a commuting square agrees
with pullback along the other two sides via the pullback comparison. -/
theorem truncatedArrow_comp_eq_comp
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
    {E : DerivedCategory (DifferentialStackModules X)}
    (φ : E ⟶ tr(X).obj (A.cotangentObject hX hS)) :
    dmTruncatedPullback k₁ hX₁ hX₃ (dmTruncatedPullback g₁ hX hX₁ φ ≫
      tr(X₁).map (RelativeDmCotangentDescent hX hX₁ hS hS₁ f f₁ g₁ h₁ e₁ A A₁).val) ≫
      tr(X₃).map (RelativeDmCotangentDescent hX₁ hX₃ hS₁ hS₃ f₁ f₃ k₁ l₁ e₁' A₁ A₃).val =
    (dmDerivedPullbackSquareOfTwoCell g₁ k₁ g₂ k₂ θ hX hX₁ hX₂ hX₃).hom.app E ≫
      dmTruncatedPullback k₂ hX₂ hX₃ (dmTruncatedPullback g₂ hX hX₂ φ ≫
        tr(X₂).map (RelativeDmCotangentDescent hX hX₂ hS hS₂ f f₂ g₂ h₂ e₂ A A₂).val) ≫
      tr(X₃).map (RelativeDmCotangentDescent hX₂ hX₃ hS₂ hS₃ f₂ f₃ k₂ l₂ e₂' A₂ A₃).val := by
  have paste := congrArg tr(X₃).map
    (relativeDmCotangentDescent_comp_eq_comp hX hX₁ hX₂ hX₃ hS hS₁ hS₂ hS₃
      (e₁ := e₁) (e₁' := e₁') (e₂ := e₂) (e₂' := e₂') θ β hθ A A₁ A₂ A₃)
  have h₁' := dmTruncatedPullback_comp_pullback g₁ k₁ (k₁ ≫ g₁) hX hX₁ hX₃
    (dmDerivedPullbackCompIso g₁ k₁ hX hX₁ hX₃).hom φ
  have h₂' := dmTruncatedPullback_comp_pullback g₂ k₂ (k₁ ≫ g₁) hX hX₂ hX₃
    ((dmEtaleDerivedTwoMorphism hX hX₃ θ).hom ≫ (dmDerivedPullbackCompIso g₂ k₂ hX hX₂ hX₃).hom) φ
  apply (cancel_epi ((dmDerivedPullbackCompIso g₁ k₁ hX hX₁ hX₃).hom.app E)).mp
  rw [dmDerivedPullbackSquareOfTwoCell_hom_app, Category.assoc, Iso.hom_inv_id_app_assoc,
    dmTruncatedPullback_comp_map, dmTruncatedPullback_comp_map]
  simp only [CategoryTheory.Functor.map_comp] at paste
  simp only [NatTrans.comp_app, CategoryTheory.Functor.map_comp] at h₂'
  simp only [Category.assoc]
  rw [← Category.assoc, h₁', Category.assoc, paste, ← Category.assoc _ _ (dmTruncatedPullback k₂ _ _ _ ≫ _),
    ← Category.assoc _ (dmTruncatedPullback k₂ _ _ _), h₂']
  simp only [Category.assoc]

end HodgeAtoms
