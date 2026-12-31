module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack

namespace HodgeAtoms

universe u

/-- Unfolding equation for the morphism of scheme stacks induced by a scheme morphism. -/
theorem schemeStackMap_def {V' V : Scheme.{u}} (φ : V' ⟶ V) :
    schemeStackMap φ =
      CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map φ) := by
  rfl

end HodgeAtoms
