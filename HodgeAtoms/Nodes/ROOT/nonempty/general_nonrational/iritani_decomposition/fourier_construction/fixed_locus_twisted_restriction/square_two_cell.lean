module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_presentation_map_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmEtaleDerivedTwoMorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_presentation_map_transport.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison.api.dmEtaleDerivedTwoMorphism_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_square_map_public.ringedToposDerivedPullbackSquareIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence.total_pullback_composition_left_naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePoint.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_chart_map_transport_augmentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_square_map_public.ringedToposDerivedPullbackSquareIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence.total_pullback_composition_left_naturality

public section

set_option autoImplicit false

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory Bicategory TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Sheaf
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

attribute [local instance] _root_.Child1

universe u

/-- **The square comparison under a change of the top map.** For a square of ringed topos
maps commuting up to an isomorphism `e`, and an isomorphism `a` from its top map `η₁` to a
second map `η₂`, the comparison of derived pullbacks around the square of `η₂`, with `e`
followed by the whiskering `c` of `a`, is the comparison around the square of `η₁`
preceded by the pullback of the inverse of the comparison of `a`. -/
theorem bigJFixed_square_two_cell
    {C C' D D' : Type (u + 1)}
    [SmallCategory C] [SmallCategory C'] [SmallCategory D] [SmallCategory D']
    {J : GrothendieckTopology C} {J' : GrothendieckTopology C'}
    {K : GrothendieckTopology D} {K' : GrothendieckTopology D'}
    {R : Sheaf J CommRingCat.{u + 1}} {R' : Sheaf J' CommRingCat.{u + 1}}
    {B : Sheaf K CommRingCat.{u + 1}} {B' : Sheaf K' CommRingCat.{u + 1}}
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf R))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf R'))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf B))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf B'))]
    (ε : RingedToposMorphism R B) (ε' : RingedToposMorphism R' B')
    (η₁ η₂ : RingedToposMorphism R R') (p : RingedToposMorphism B B')
    [(modulePullback R R' η₁).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback R R' η₁).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    [(modulePullback R R' η₂).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback R R' η₂).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    (e : RingedToposMorphism.Iso (ε.comp p) (η₁.comp ε'))
    (a : RingedToposMorphism.Iso η₁ η₂)
    (c : RingedToposMorphism.Iso (η₁.comp ε') (η₂.comp ε'))
    (hc : c.toGeometricIso.alpha =
      Functor.isoWhiskerRight a.toGeometricIso.alpha ε'.geometric.L)
    (M : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf R))) :
    (ringedToposDerivedPullbackSquareIso ε ε' η₂ p (e.trans c)).hom.app M =
      (ringedToposTotalLeftPullback.{u + 1} R' B' ε').map
          ((totalPullbackTwoMorphismComparison.{u + 1} a).inv.app M) ≫
        (ringedToposDerivedPullbackSquareIso ε ε' η₁ p e).hom.app M := by
  have hε' := ringedToposTotalLeftPullback_coherence.{u + 1}.2.1 ε'
  have hη₁ε' := ringedToposTotalLeftPullback_coherence.{u + 1}.2.1 (η₁.comp ε')
  have hη₂ε' := ringedToposTotalLeftPullback_coherence.{u + 1}.2.1 (η₂.comp ε')
  let _ := hε'.choose
  let _ := hε'.choose_spec
  let _ := hη₁ε'.choose
  let _ := hη₁ε'.choose_spec
  let _ := hη₂ε'.choose
  let _ := hη₂ε'.choose_spec
  have hLN := totalPullbackCompositionComparison_left_naturality ε' (e := a) (e' := c) hc
  have key : (totalPullbackCompositionComparison.{u + 1} η₂ ε').symm ≪≫
      (totalPullbackTwoMorphismComparison.{u + 1} c).symm ≪≫
      totalPullbackCompositionComparison.{u + 1} η₁ ε' =
    (Functor.isoWhiskerRight (totalPullbackTwoMorphismComparison.{u + 1} a)
      (ringedToposTotalLeftPullback.{u + 1} _ _ ε')).symm := by
    have h3 := congrArg (fun i => (totalPullbackCompositionComparison.{u + 1} η₁ ε').symm ≪≫ i) hLN
    simp at h3
    have h4 := congrArg Iso.symm h3
    simp [Iso.trans_assoc] at h4
    exact h4
  have happ := congrArg (fun i => i.hom.app M) key
  rw [ringedToposDerivedPullbackSquareIso_trans]
  simp only [ringedToposDerivedPullbackSquareIso, Iso.trans_hom, NatTrans.comp_app]
  simp at happ
  refine Eq.trans (congrArg (· ≫ _) happ) ?_
  rfl

end HodgeAtoms.Stack
