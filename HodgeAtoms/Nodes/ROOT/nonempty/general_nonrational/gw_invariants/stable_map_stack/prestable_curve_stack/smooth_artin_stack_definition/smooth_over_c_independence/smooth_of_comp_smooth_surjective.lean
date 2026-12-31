module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.smooth_over_c_independence.smooth_of_comp_smooth_surjective.locally_finite_presentation_cancellation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.smooth_over_c_independence.smooth_of_comp_smooth_surjective.pointwise_smooth_cancellation

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace HodgeAtoms.SmoothArtin

/-- Smoothness descends along a smooth surjective morphism of schemes. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.smooth_over_c_independence.smooth_of_comp_smooth_surjective"]
theorem smooth_of_comp_smooth_surjective
    {W U V : Scheme.{u}} (e : W ⟶ U) (f : U ⟶ V)
    (he : Smooth e) (hsurj : Surjective e) (hcomp : Smooth (e ≫ f)) : Smooth f := by
  have hlfp : LocallyOfFinitePresentation f :=
    locally_finite_presentation_cancellation e f inferInstance hsurj inferInstance inferInstance
  rw [← Scheme.Hom.smoothLocus_eq_top_iff, eq_top_iff]
  intro y _
  obtain ⟨x, rfl⟩ := hsurj.surj y
  exact pointwise_smooth_cancellation e f he hcomp hlfp x

end HodgeAtoms.SmoothArtin
