module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmEtaleDerivedTwoMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.conormal_square_commutes.descent_transport

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.cotangent_smooth_exact.pasted_descent_eq
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmCotangentPresentationIso

public section

open CategoryTheory Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Two composites which agree still agree after a presentation isomorphism is inserted. -/
private theorem insert_presentation {C D : Type*} [Category C] [Category D] (F : D ⥤ C)
    {a b c d e o : C} {x y z : D} (T₁ : a ⟶ b) (c₁ : b ⟶ c) (m : c ⟶ d) (D' : d ⟶ e)
    {b' : C} (T₂ : a ⟶ b') (c₂ : b' ⟶ F.obj x) (D₄ : x ⟶ y) (D₅ : F.obj y ⟶ e)
    (h : T₁ ≫ c₁ ≫ m ≫ D' = T₂ ≫ c₂ ≫ F.map D₄ ≫ D₅) (i : z ≅ y) (π : e ⟶ o) :
    T₁ ≫ c₁ ≫ m ≫ (D' ≫ π) = T₂ ≫ c₂ ≫ F.map (D₄ ≫ i.inv) ≫ (F.map i.hom ≫ D₅ ≫ π) := by
  have h' := congrArg (fun k => k ≫ π) h
  simp only [Category.assoc] at h'
  rw [h', F.map_comp, Category.assoc, ← F.map_comp_assoc i.inv, i.inv_hom_id, F.map_id,
    Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- Two pastings of descended cotangent comparisons over the same outer square agree also after the
relative cotangent objects over the two lower corners are replaced by the ordinary cotangent
complexes. -/
@[blueprint "cotangent_smooth_exact_pasted_chart_map"]
theorem pastedChartMap_eq
    {X S X₁ S₁ X₂ S₂ Y T : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hX₁ : IsDeligneMumford X₁) (hX₂ : IsDeligneMumford X₂)
    (hY : IsDeligneMumford Y)
    (hS : IsAlgebraicStack S) (hS₁ : IsAlgebraicStack S₁) (hS₂ : IsDeligneMumford S₂)
    (hT : IsDeligneMumford T)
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
    [locX : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))]
    [locX₁ : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X₁.toSchPseudofunctor)))]
    [locX₂ : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X₂.toSchPseudofunctor)))]
    [locY : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)))] :
    (dmEtaleDerivedTwoMorphism hX hX₂ γ).hom.app (A.cotangentObject hX hS) ≫
        (dmDerivedPullbackCompIso g g' hX hX₁ hX₂).hom.app (A.cotangentObject hX hS) ≫
        (dmStackDerivedPullback g' hX₁ hX₂).map
          (RelativeDmCotangentDescent hX hX₁ hS hS₁ f f₁ g h e A B).val ≫
        ((RelativeDmCotangentDescent hX₁ hX₂ hS₁ hS₂.isAlgebraicStack f₁ f₂ g' h' e' B C).val ≫
          (dmCotangentPresentationIso hX₂ hS₂ f₂ C).inv) =
      (dmEtaleDerivedTwoMorphism hX hX₂ γ').hom.app (A.cotangentObject hX hS) ≫
        (dmDerivedPullbackCompIso a a' hX hY hX₂).hom.app (A.cotangentObject hX hS) ≫
        (dmStackDerivedPullback a' hY hX₂).map
          ((RelativeDmCotangentDescent hX hY hS hT.isAlgebraicStack f k a b d A B').val ≫
            (dmCotangentPresentationIso hY hT k B').inv) ≫
        ((dmStackDerivedPullback a' hY hX₂).map (dmCotangentPresentationIso hY hT k B').hom ≫
          (RelativeDmCotangentDescent hY hX₂ hT.isAlgebraicStack hS₂.isAlgebraicStack k f₂ a' b' d' B' C).val ≫
          (dmCotangentPresentationIso hX₂ hS₂ f₂ C).inv) := by
  have h := pastedCotangentDescent_eq hX hX₁ hX₂ hY hS hS₁ hS₂.isAlgebraicStack hT.isAlgebraicStack
    g h g' h' a b a' b' e e' d d' α β hcompat γ γ' hγ A B B' C
  exact insert_presentation (dmStackDerivedPullback a' hY hX₂) _ _ _ _ _ _ _ _ h
    (dmCotangentPresentationIso hY hT k B') (dmCotangentPresentationIso hX₂ hS₂ f₂ C).inv

end HodgeAtoms.Stack
