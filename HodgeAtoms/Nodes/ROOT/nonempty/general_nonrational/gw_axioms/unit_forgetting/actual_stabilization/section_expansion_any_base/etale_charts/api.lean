module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.etale_charts
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.etale_charts

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The standard section is induced by evaluation at the two coordinates. -/
theorem nodeAlgebraSectionSpec_eq (A : Type u) [CommRing A] (a b : A) :
    nodeAlgebraSectionSpec A a b = Spec.map (CommRingCat.ofHom
      (TauCeti.NodeAlgebra.lift (a * b) a b (by simp)).toRingHom) := by
  rfl

end HodgeAtoms.Stack
