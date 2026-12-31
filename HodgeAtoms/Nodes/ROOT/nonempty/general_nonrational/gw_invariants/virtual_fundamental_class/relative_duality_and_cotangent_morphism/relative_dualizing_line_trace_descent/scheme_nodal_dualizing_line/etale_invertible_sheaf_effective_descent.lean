module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.CategoryTheory.Sites.Descent.DescentData
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.etale_invertible_sheaf_effective_descent.invertible_sheaf_pseudofunctor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.etale_invertible_sheaf_effective_descent.child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.etale_invertible_sheaf_effective_descent.child2

public section

universe u v

open CategoryTheory

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.etale_invertible_sheaf_effective_descent

/-- Effective descent for the existing category of invertible sheaves along an étale cover.

The stack condition asserts that every descent datum for the family is realized by an
invertible sheaf on the base (essential surjectivity), and that the realization is unique
up to a unique isomorphism compatible with its pullback identifications (full faithfulness).
Thus the statement includes both existence and uniqueness for every such datum. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.etale_invertible_sheaf_effective_descent"]
theorem effectiveDescent
    {X : AlgebraicGeometry.Scheme.{u}} {ι : Type v}
    {U : ι → AlgebraicGeometry.Scheme.{u}} (f : ∀ i, U i ⟶ X)
    (hf : Sieve.ofArrows U f ∈ AlgebraicGeometry.Scheme.etaleTopology X) :
    invertibleSheafPseudofunctor.{u}.IsStackFor (Presieve.ofArrows U f) := by
  rw [Pseudofunctor.isStackFor_ofArrows_iff]
  have hPre : invertibleSheafPseudofunctor.{u}.IsPrestackFor (Presieve.ofArrows U f) :=
    etale_invertible_sheaf_isPrestackFor f hf
  have hFF : (invertibleSheafPseudofunctor.{u}.toDescentData f).FullyFaithful :=
    ((Pseudofunctor.isPrestackFor_ofArrows_iff (F := invertibleSheafPseudofunctor.{u})
      (f := f)).mp hPre).some
  have : (invertibleSheafPseudofunctor.{u}.toDescentData f).Full := hFF.full
  have : (invertibleSheafPseudofunctor.{u}.toDescentData f).Faithful := hFF.faithful
  have : (invertibleSheafPseudofunctor.{u}.toDescentData f).EssSurj :=
    etale_invertible_sheaf_toDescentData_essSurj f hf
  exact { }

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.etale_invertible_sheaf_effective_descent
