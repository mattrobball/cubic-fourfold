module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmDerivedPullbackIdentityIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_triangle_comparison
public import HodgeAtoms.Nodes.Concepts.relative_dm_cotangent_change_base_map
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
import HodgeAtoms.Nodes.Concepts.relative_dm_cotangent_change_base_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_descent_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bfExtensionCriterionAffineLocalHomology.descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.scheme_stack_two_cell

public section
open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
local notation "St" => StackInGroupoids.toSchPseudofunctor

/-- The pullback along `τ` of the unit comparison for the identity pullback is the comparison
of the right unit cell of `τ` followed by the composition comparison. -/
theorem bigJFixed_unit_pullback {X Y : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (τ : St Y ⟶ St X)
    (K : DerivedCategory (DifferentialStackModules X)) :
    (dmStackDerivedPullback τ hX hY).map ((dmDerivedPullbackIdentityIso X hX).inv.app K) =
      (dmEtaleDerivedTwoMorphism hX hY (ρ_ τ)).inv.app K ≫
        (dmDerivedPullbackCompIso (𝟙 (St X)) τ hX hX hY).hom.app K := by
  have hu : (dmEtaleDerivedTwoMorphism hX hY (ρ_ τ)).hom.app K =
      (dmDerivedPullbackCompIso (𝟙 (St X)) τ hX hX hY).hom.app K ≫
        (dmStackDerivedPullback τ hX hY).map ((dmDerivedPullbackIdentityIso X hX).hom.app K) := by
    erw [dmEtaleDerivedPullbackRightUnit hX hY τ]
    simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
      Functor.whiskerRight_app, Functor.leftUnitor_hom_app]
    erw [Category.comp_id]
  rw [← cancel_epi ((dmEtaleDerivedTwoMorphism hX hY (ρ_ τ)).hom.app K),
    Iso.hom_inv_id_app_assoc, hu, Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_app]
  erw [CategoryTheory.Functor.map_id, Category.comp_id]

/-- **Change of base commutes with restriction.** For a map `τ` of Deligne-Mumford stacks
over a stack `E` over a scheme, the pullback of the change-of-base map of the source followed
by the cotangent comparison over `E` is the cotangent comparison over the scheme followed by
the change-of-base map of the target. -/
theorem bigJFixed_change_base_descent {X Y E : StackInGroupoids.{0}} {S : Scheme.{0}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hE : IsAlgebraicStack E)
    (hS : IsAlgebraicStack (schemeStack S))
    {x : St X ⟶ St (schemeStack S)} {f : St X ⟶ St E}
    {y : St Y ⟶ St (schemeStack S)} {q : St Y ⟶ St E}
    (h : St E ⟶ St (schemeStack S)) (τ : St Y ⟶ St X)
    {A' : RelativeDmCotangentPresentation x} {A : RelativeDmCotangentPresentation f}
    {D' : RelativeDmCotangentPresentation y} {D : RelativeDmCotangentPresentation q}
    {eU : 𝟙 (St X) ≫ x ≅ f ≫ h} {eZ : 𝟙 (St Y) ≫ y ≅ q ≫ h}
    (PU : RelativeDmCotangentPresentationMap A' A (𝟙 (St X)) h eU)
    (PZ : RelativeDmCotangentPresentationMap D' D (𝟙 (St Y)) h eZ)
    (c : τ ≫ f ≅ q ≫ 𝟙 _) (w : τ ≫ x ≅ y ≫ 𝟙 _) :
    (dmStackDerivedPullback τ hX hY).map (relativeDmCotangentChangeBaseMap h eU PU hX hE hS) ≫
      (RelativeDmCotangentDescent hX hY hE hE f q τ (𝟙 _) c A D).val =
    (RelativeDmCotangentDescent hX hY hS hS x y τ (𝟙 _) w A' D').val ≫
      relativeDmCotangentChangeBaseMap h eZ PZ hY hE hS := by
  rw [relativeDmCotangentChangeBaseMap_eq_descent, relativeDmCotangentChangeBaseMap_eq_descent]
  let e₂ : τ ≫ x ≅ q ≫ h := w ≪≫ ρ_ y ≪≫ (λ_ y).symm ≪≫ eZ
  have hR := (relativeDmCotangentDescent_comp_rightId hX hY hS hS hE (e := w) (e' := eZ)
    (A := A') (B := D') (C := D)).trans
    (relativeDmCotangentDescent_val_transport hX hY hS hE (e₂ := e₂) (Bicategory.leftUnitor τ)
      (Bicategory.rightUnitor h) (Iso.ext (schemeStack_twoCell_eq _ _ _ _ _))).symm
  have hL := (relativeDmCotangentDescent_comp hX hX hY hS hE hE (e := eU) (e' := c) A' A D).symm
  have hLT := (congrArg (fun m => (dmEtaleDerivedTwoMorphism hX hY (ρ_ τ)).inv.app
      (A'.cotangentObject hX hS) ≫ m) hL).trans
    (relativeDmCotangentDescent_val_transport hX hY hS hE (e₂ := e₂) (Bicategory.rightUnitor τ)
      (Bicategory.leftUnitor h) (Iso.ext (schemeStack_twoCell_eq _ _ _ _ _))).symm
  rw [Functor.map_comp, Category.assoc, bigJFixed_unit_pullback hX hY τ, Category.assoc]
  exact hLT.trans hR.symm

end HodgeAtoms.Stack
