module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.CategoryTheory.Sites.Descent.DescentData
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.etale_invertible_sheaf_effective_descent.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.etale_invertible_sheaf_effective_descent.invertible_sheaf_pseudofunctor

public section

universe u

open CategoryTheory

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.etale_invertible_sheaf_effective_descent.child2.affine_open

/-- The pseudofunctor of invertible sheaves is a prestack for the étale topology. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.etale_invertible_sheaf_effective_descent.child2.affine_open.etale_prestack"]
theorem invertibleSheafPseudofunctor_isPrestack_etale :
    invertibleSheafPseudofunctor.{u}.IsPrestack AlgebraicGeometry.Scheme.etaleTopology := by
  refine Pseudofunctor.IsPrestack.of_isPrestackFor
    (F := invertibleSheafPseudofunctor.{u}) (J := AlgebraicGeometry.Scheme.etaleTopology) ?_
  intro S R hR
  obtain ⟨I, Y, g, hEq⟩ := R.exists_eq_ofArrows
  rw [hEq] at hR
  have hPre : invertibleSheafPseudofunctor.{u}.IsPrestackFor
      (Presieve.ofArrows Y g) := etale_invertible_sheaf_isPrestackFor g hR
  rw [hEq]
  exact (Pseudofunctor.IsPrestackFor_generate_iff
    (F := invertibleSheafPseudofunctor.{u}) (Presieve.ofArrows Y g)).2 hPre

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.etale_invertible_sheaf_effective_descent.child2.affine_open
