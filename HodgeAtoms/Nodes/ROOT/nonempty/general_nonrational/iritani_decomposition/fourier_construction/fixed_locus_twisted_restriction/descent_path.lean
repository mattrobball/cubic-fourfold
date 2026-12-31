module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_triangle_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmDerivedPullbackIdentityIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_triangle_comparison.api
public import HodgeAtoms.Nodes.Concepts.is_restricted_action_groupoid_iso.composition
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.truncated_restriction
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.trivial_truncated.pulled_back_marking
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bfExtensionCriterionAffineLocalHomology.descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.scheme_stack_two_cell

public section
open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
local notation "St" => StackInGroupoids.toSchPseudofunctor

/-- The comparison of a pullback along `τ` with the pullback along the identity followed by
`τ` is the restriction comparison of the right unit cell. -/
theorem bigJFixed_unit_comparison {X Y : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (τ : St Y ⟶ St X)
    (K : DerivedCategory (DifferentialStackModules X)) :
    (dmEtaleDerivedTriangleComparison (𝟙 (St X)) τ τ (ρ_ τ) hX hX hY).inv.app K =
      (restrictionComparison τ (𝟙 (St X)) τ (ρ_ τ) hX hX hY K).hom := by
  rw [restrictionComparison_hom, dmEtaleDerivedTriangleComparison_eq]
  simp only [dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose_spec.2.2.2.2.2.2.2,
    Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app]
  rw [HodgeAtoms.dmEtaleDerivedTwoMorphism_inv_app]

/-- A cotangent comparison over a scheme followed by a change of presentation of the target
family is the cotangent comparison to the new presentation. -/
theorem bigJFixed_descent_refine {X Y : StackInGroupoids.{0}} {S : Scheme.{0}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hS : IsAlgebraicStack (schemeStack S))
    {x : St X ⟶ St (schemeStack S)} {y : St Y ⟶ St (schemeStack S)} (τ : St Y ⟶ St X)
    (A : RelativeDmCotangentPresentation x) (C D : RelativeDmCotangentPresentation y)
    (w : τ ≫ x ≅ y ≫ 𝟙 _) (wq : 𝟙 _ ≫ y ≅ y ≫ 𝟙 _) (w' : τ ≫ x ≅ y ≫ 𝟙 _) :
    (RelativeDmCotangentDescent hX hY hS hS x y τ (𝟙 _) w A C).val ≫
      (dmDerivedPullbackIdentityIso Y hY).inv.app (C.cotangentObject hY hS) ≫
      (RelativeDmCotangentDescent hY hY hS hS y y (𝟙 _) (𝟙 _) wq C D).val =
    (RelativeDmCotangentDescent hX hY hS hS x y τ (𝟙 _) w' A D).val := by
  refine (relativeDmCotangentDescent_comp_rightId hX hY hS hS hS).trans ?_
  exact (relativeDmCotangentDescent_val_transport hX hY hS hS (Bicategory.leftUnitor τ)
    (Bicategory.leftUnitor (𝟙 _)) (Iso.ext (schemeStack_twoCell_eq _ _ _ _ _))).symm

/-- **Cotangent comparisons along a path of presentations.** Over a scheme, a change of
presentation on the source, a cotangent comparison along `τ` and a change of presentation on
the target compose to the cotangent comparison along `τ`. -/
theorem bigJFixed_descent_path {X Y : StackInGroupoids.{0}} {S : Scheme.{0}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hS : IsAlgebraicStack (schemeStack S))
    {x : St X ⟶ St (schemeStack S)} {y : St Y ⟶ St (schemeStack S)} (τ : St Y ⟶ St X)
    (A B : RelativeDmCotangentPresentation x) (C D : RelativeDmCotangentPresentation y)
    (w₀ : 𝟙 _ ≫ x ≅ x ≫ 𝟙 _) (w : τ ≫ x ≅ y ≫ 𝟙 _) (wq : 𝟙 _ ≫ y ≅ y ≫ 𝟙 _)
    (w' : τ ≫ x ≅ y ≫ 𝟙 _) :
    (dmEtaleDerivedTriangleComparison (𝟙 (St X)) τ τ (ρ_ τ) hX hX hY).inv.app
        (A.cotangentObject hX hS) ≫
      (dmStackDerivedPullback τ hX hY).map
        (RelativeDmCotangentDescent hX hX hS hS x x (𝟙 _) (𝟙 _) w₀ A B).val ≫
      (RelativeDmCotangentDescent hX hY hS hS x y τ (𝟙 _) w B C).val ≫
      (dmDerivedPullbackIdentityIso Y hY).inv.app (C.cotangentObject hY hS) ≫
      (RelativeDmCotangentDescent hY hY hS hS y y (𝟙 _) (𝟙 _) wq C D).val =
    (RelativeDmCotangentDescent hX hY hS hS x y τ (𝟙 _) w' A D).val := by
  have hA := HodgeAtoms.relativeDmCotangentDescent_restrictionComparison hX hX hY hS
    τ (𝟙 (St X)) τ (ρ_ τ) w₀ w w A B C
  rw [← bigJFixed_unit_comparison hX hY τ] at hA
  refine Eq.trans ?_ (bigJFixed_descent_refine hX hY hS τ A C D w wq w')
  rw [← hA]
  simp only [Category.assoc]

/-- **First maps along a path of presentations.** Three arrows, each compatible with the
first maps to the cotangent objects through a cotangent comparison (a change of presentation on
the source, a restriction along `τ`, a change of presentation on the target), compose to an
arrow compatible with the first maps through the cotangent comparison along `τ`. -/
theorem bigJFixed_first_path {X Y : StackInGroupoids.{0}} {S : Scheme.{0}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hS : IsAlgebraicStack (schemeStack S))
    {x : St X ⟶ St (schemeStack S)} {y : St Y ⟶ St (schemeStack S)} (τ : St Y ⟶ St X)
    (A B : RelativeDmCotangentPresentation x) (C D : RelativeDmCotangentPresentation y)
    (w₀ : 𝟙 _ ≫ x ≅ x ≫ 𝟙 _) (w : τ ≫ x ≅ y ≫ 𝟙 _) (wq : 𝟙 _ ≫ y ≅ y ≫ 𝟙 _)
    (w' : τ ≫ x ≅ y ≫ 𝟙 _)
    {T₀ T₁ : DerivedCategory (DifferentialStackModules X)}
    {T₂ T₃ : DerivedCategory (DifferentialStackModules Y)}
    (f₀ : T₀ ⟶ A.cotangentObject hX hS) (f₁ : T₁ ⟶ B.cotangentObject hX hS)
    (f₂ : T₂ ⟶ C.cotangentObject hY hS) (f₃ : T₃ ⟶ D.cotangentObject hY hS)
    (r : (dmStackDerivedPullback (𝟙 (St X)) hX hX).obj T₀ ⟶ T₁)
    (s : (dmStackDerivedPullback τ hX hY).obj T₁ ⟶ T₂)
    (z : (dmStackDerivedPullback (𝟙 (St Y)) hY hY).obj T₂ ⟶ T₃)
    (h₀ : r ≫ f₁ = (dmStackDerivedPullback (𝟙 (St X)) hX hX).map f₀ ≫
      (RelativeDmCotangentDescent hX hX hS hS x x (𝟙 _) (𝟙 _) w₀ A B).val)
    (h₁ : s ≫ f₂ = (dmStackDerivedPullback τ hX hY).map f₁ ≫
      (RelativeDmCotangentDescent hX hY hS hS x y τ (𝟙 _) w B C).val)
    (h₂ : z ≫ f₃ = (dmStackDerivedPullback (𝟙 (St Y)) hY hY).map f₂ ≫
      (RelativeDmCotangentDescent hY hY hS hS y y (𝟙 _) (𝟙 _) wq C D).val) :
    ((dmEtaleDerivedTriangleComparison (𝟙 (St X)) τ τ (ρ_ τ) hX hX hY).inv.app T₀ ≫
      (dmStackDerivedPullback τ hX hY).map r ≫ s ≫
      (dmDerivedPullbackIdentityIso Y hY).inv.app T₂ ≫ z) ≫ f₃ =
    (dmStackDerivedPullback τ hX hY).map f₀ ≫
      (RelativeDmCotangentDescent hX hY hS hS x y τ (𝟙 _) w' A D).val := by
  have n₁ : (dmDerivedPullbackIdentityIso Y hY).inv.app T₂ ≫
      (dmStackDerivedPullback (𝟙 (St Y)) hY hY).map f₂ =
      f₂ ≫ (dmDerivedPullbackIdentityIso Y hY).inv.app (C.cotangentObject hY hS) :=
    ((dmDerivedPullbackIdentityIso Y hY).inv.naturality f₂).symm
  have n₂ : (dmEtaleDerivedTriangleComparison (𝟙 (St X)) τ τ (ρ_ τ) hX hX hY).inv.app T₀ ≫
      (dmStackDerivedPullback τ hX hY).map ((dmStackDerivedPullback (𝟙 (St X)) hX hX).map f₀) =
      (dmStackDerivedPullback τ hX hY).map f₀ ≫
        (dmEtaleDerivedTriangleComparison (𝟙 (St X)) τ τ (ρ_ τ) hX hX hY).inv.app
          (A.cotangentObject hX hS) :=
    ((dmEtaleDerivedTriangleComparison (𝟙 (St X)) τ τ (ρ_ τ) hX hX hY).inv.naturality f₀).symm
  rw [← bigJFixed_descent_path hX hY hS τ A B C D w₀ w wq w']
  simp only [Category.assoc]
  rw [h₂, reassoc_of% n₁, reassoc_of% h₁, ← Functor.map_comp_assoc, h₀, Functor.map_comp_assoc,
    reassoc_of% n₂]

end HodgeAtoms.Stack
