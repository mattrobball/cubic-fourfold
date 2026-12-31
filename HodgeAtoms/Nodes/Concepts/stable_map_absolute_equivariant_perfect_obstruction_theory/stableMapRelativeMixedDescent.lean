module
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_torsor_comparison.torsor_atlas_trivialize
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory
public import HodgeAtoms.Nodes.Concepts.is_natural_stable_map_obstruction_theory
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action_public.torusStableMapPostcompositionAction_2
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_slice
public import TauCeti.AlgebraicGeometry.Stack.TwoFiberProduct
public import HodgeAtoms.Nodes.Concepts.equivariant_perfect_obstruction_theory_public.E
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action_public.TorusStableMapPostcompositionAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.stable_map_intrinsic_relative_normal_cone_from_pieces.stable_map_universal_square_mono_slice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot
public import HodgeAtoms.Nodes.Concepts.is_stable_map_absolute_obstruction_arrow
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.natural.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.stableMapRelativeEquivariantInputs
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.stableMapMixedProjectionTest

import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.local_inputs
public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open scoped MonoidalCategory MonObj
attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- After scalar restriction the relative action descent can be chosen so that the equivariant projection to the relative complex descends to the corresponding projection for maps to every associated target. -/
theorem stableMapRelativeMixedDescent
    (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over (Spec (CommRingCat.of ℂ)))) (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
    (r : ℕ) (ρ : TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r)) ⟶ T)
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    let S := Spec (CommRingCat.of ℂ)
    let T' := TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))
    letI : Smooth T'.X.hom := splitTorus_smooth (k := ℂ) r
    let hT' : IsSplitTorusOver T' := ⟨ULift (Fin r), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
    letI : ModObj T'.X Y.over := CategoryTheory.Mod.scalarRestriction ρ.hom.hom Y.over
    stableMapRelativeEquivariantInputs Y T' hT' n β
      (torusStableMapPostcompositionAction Y T' hT' n β)
      (schemeStack_isDeligneMumford S).isAlgebraicStack
      (stableMapMixedProjectionTest Y T hT r ρ n β) := by
  intro S T' hT'
  letI : Smooth T'.X.hom := splitTorus_smooth (k := ℂ) r
  letI : ModObj T'.X Y.over := CategoryTheory.Mod.scalarRestriction ρ.hom.hom Y.over
  exact stableMapRelativeEquivariantInputs_mono Y T' hT' n β
    (torusStableMapPostcompositionAction Y T' hT' n β)
    (schemeStack_isDeligneMumford S).isAlgebraicStack
    (stableMapLocalProjectionTest Y T hT r ρ n β)
    (stableMapMixedProjectionTest Y T hT r ρ n β)
    (mixedProjection_of_local Y T hT r ρ n β)
    (stableMapRelativeLocalInputs Y T hT r ρ n β)

end HodgeAtoms
