module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack

namespace HodgeAtoms

universe u

/-- Composing two scheme stack maps of group schemes induces the map of any specified composite. -/
theorem schemeStackMap_comp_grp_eq {S : Scheme.{u}} {G H T : Grp (Over S)}
    (f : G ⟶ H) (g : H ⟶ T) (h : G ⟶ T) (e : f ≫ g = h) :
    (schemeStackMap f.hom.hom.left).vcomp (schemeStackMap g.hom.hom.left) =
      schemeStackMap h.hom.hom.left := by
  subst h
  exact (schemeStackMap_comp_eq f.hom.hom.left g.hom.hom.left).symm

end HodgeAtoms
