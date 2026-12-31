module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.RingTheory.Kaehler.Basic

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

/-- For `f` locally of finite type, the Kähler differentials of the stalk map of `f`
at `y` form a finitely generated module over the stalk at `y`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.smooth_over_c_independence.smooth_of_comp_smooth_surjective.pointwise_smooth_cancellation.stalk_kaehler_finite"]
theorem stalk_kaehler_finite {U V : Scheme.{u}} (f : U ⟶ V) [LocallyOfFiniteType f]
    (y : U) :
    letI := (f.stalkMap y).hom.toAlgebra
    Module.Finite (U.presheaf.stalk y) Ω[U.presheaf.stalk y⁄V.presheaf.stalk (f y)] := by
  let := (f.stalkMap y).hom.toAlgebra
  have : Algebra.EssFiniteType (V.presheaf.stalk (f y)) (U.presheaf.stalk y) :=
    LocallyOfFiniteType.stalkMap f y
  infer_instance
