module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmEtaleDerivedTwoMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.conormal_square_commutes.descent_transport

public section

open CategoryTheory Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Two pastings of descended cotangent comparisons over the same outer square agree, after
the comparisons of the composite source maps. -/
@[blueprint "cotangent_smooth_exact_pasted_descent"]
theorem pastedCotangentDescent_eq
    {X S X₁ S₁ X₂ S₂ Y T : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hX₁ : IsDeligneMumford X₁) (hX₂ : IsDeligneMumford X₂)
    (hY : IsDeligneMumford Y)
    (hS : IsAlgebraicStack S) (hS₁ : IsAlgebraicStack S₁) (hS₂ : IsAlgebraicStack S₂)
    (hT : IsAlgebraicStack T)
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {f₁ : X₁.toSchPseudofunctor ⟶ S₁.toSchPseudofunctor}
    {f₂ : X₂.toSchPseudofunctor ⟶ S₂.toSchPseudofunctor}
    {k : Y.toSchPseudofunctor ⟶ T.toSchPseudofunctor}
    (g : X₁.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (h : S₁.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (g' : X₂.toSchPseudofunctor ⟶ X₁.toSchPseudofunctor)
    (h' : S₂.toSchPseudofunctor ⟶ S₁.toSchPseudofunctor)
    (a : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (b : T.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (a' : X₂.toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    (b' : S₂.toSchPseudofunctor ⟶ T.toSchPseudofunctor)
    (e : g ≫ f ≅ f₁ ≫ h) (e' : g' ≫ f₁ ≅ f₂ ≫ h')
    (d : a ≫ f ≅ k ≫ b) (d' : a' ≫ k ≅ f₂ ≫ b')
    (α : g' ≫ g ≅ a' ≫ a) (β : h' ≫ h ≅ b' ≫ b)
    (hcompat : Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) α f ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{u}) a' a f ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) a' d ≪≫
          (Bicategory.associator (B := SchPseudofunctor.{u}) a' k b).symm ≪≫
          Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) d' b ≪≫
          Bicategory.associator (B := SchPseudofunctor.{u}) f₂ b' b) =
      (Bicategory.associator (B := SchPseudofunctor.{u}) g' g f ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) g' e ≪≫
          (Bicategory.associator (B := SchPseudofunctor.{u}) g' f₁ h).symm ≪≫
          Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) e' h ≪≫
          Bicategory.associator (B := SchPseudofunctor.{u}) f₂ h' h) ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) f₂ β)
    {m : X₂.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    (γ : m ≅ g' ≫ g) (γ' : m ≅ a' ≫ a) (hγ : γ ≪≫ α = γ')
    (A : RelativeDmCotangentPresentation f) (B : RelativeDmCotangentPresentation f₁)
    (B' : RelativeDmCotangentPresentation k) (C : RelativeDmCotangentPresentation f₂)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X₁.toSchPseudofunctor)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X₂.toSchPseudofunctor)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)))] :
    (dmEtaleDerivedTwoMorphism hX hX₂ γ).hom.app (A.cotangentObject hX hS) ≫
        (dmDerivedPullbackCompIso g g' hX hX₁ hX₂).hom.app (A.cotangentObject hX hS) ≫
        (dmStackDerivedPullback g' hX₁ hX₂).map
          (RelativeDmCotangentDescent hX hX₁ hS hS₁ f f₁ g h e A B).val ≫
        (RelativeDmCotangentDescent hX₁ hX₂ hS₁ hS₂ f₁ f₂ g' h' e' B C).val =
      (dmEtaleDerivedTwoMorphism hX hX₂ γ').hom.app (A.cotangentObject hX hS) ≫
        (dmDerivedPullbackCompIso a a' hX hY hX₂).hom.app (A.cotangentObject hX hS) ≫
        (dmStackDerivedPullback a' hY hX₂).map
          (RelativeDmCotangentDescent hX hY hS hT f k a b d A B').val ≫
        (RelativeDmCotangentDescent hY hX₂ hT hS₂ k f₂ a' b' d' B' C).val := by
  subst hγ
  have h1 := (relativeDmCotangent_pasting hX hX₁ hX₂ hS hS₁ hS₂ g h g' h' e e' A B C).2.1
  have h2 := (relativeDmCotangent_pasting hX hY hX₂ hS hT hS₂ a b a' b' d d' A B' C).2.1
  have t1 := cotangentDescentTwoCellTransport hX hX₂ hS hS₂ γ (Iso.refl (h' ≫ h))
    (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) γ f ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{u}) g' g f ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) g' e ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{u}) g' f₁ h).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) e' h ≪≫
        Bicategory.associator (B := SchPseudofunctor.{u}) f₂ h' h))
    (Bicategory.associator (B := SchPseudofunctor.{u}) g' g f ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) g' e ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{u}) g' f₁ h).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) e' h ≪≫
      Bicategory.associator (B := SchPseudofunctor.{u}) f₂ h' h)
    (by
      apply Iso.ext
      simp only [Iso.trans_hom, Bicategory.whiskerLeftIso_hom, Iso.refl_hom,
        Bicategory.whiskerLeft_id, Category.comp_id]) A C
  have t2 := cotangentDescentTwoCellTransport hX hX₂ hS hS₂ (γ ≪≫ α) β
    (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) γ f ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{u}) g' g f ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) g' e ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{u}) g' f₁ h).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) e' h ≪≫
        Bicategory.associator (B := SchPseudofunctor.{u}) f₂ h' h))
    (Bicategory.associator (B := SchPseudofunctor.{u}) a' a f ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) a' d ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{u}) a' k b).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) d' b ≪≫
      Bicategory.associator (B := SchPseudofunctor.{u}) f₂ b' b)
    (by
      have hw : Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (γ ≪≫ α) f =
          Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) γ f ≪≫
            Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) α f := by
        apply Iso.ext
        simp only [Iso.trans_hom, Bicategory.whiskerRightIso_hom,
          Bicategory.comp_whiskerRight]
      rw [hw, Iso.trans_assoc, hcompat]
      simp only [Iso.trans_assoc]) A C
  have k1 := (Iso.eq_inv_comp ((dmEtaleDerivedTwoMorphism hX hX₂ γ).app
    (A.cotangentObject hX hS))).mp t1
  have k2 := (Iso.eq_inv_comp ((dmEtaleDerivedTwoMorphism hX hX₂ (γ ≪≫ α)).app
    (A.cotangentObject hX hS))).mp t2
  refine Eq.trans ?_ (congrArg (fun z => (dmEtaleDerivedTwoMorphism hX hX₂ (γ ≪≫ α)).hom.app
    (A.cotangentObject hX hS) ≫ z) h2)
  refine Eq.trans (congrArg (fun z => (dmEtaleDerivedTwoMorphism hX hX₂ γ).hom.app
    (A.cotangentObject hX hS) ≫ z) h1).symm ?_
  exact k1.trans k2.symm

end HodgeAtoms.Stack
