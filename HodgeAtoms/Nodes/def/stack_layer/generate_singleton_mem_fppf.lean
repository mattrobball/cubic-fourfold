module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Sites.Fpqc

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A flat, locally finitely presented, surjective morphism of schemes generates an fppf
covering sieve. -/
@[blueprint "_private.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.local_cone_closed_substack_chart_data.cone_action.0.HodgeAtoms.Stack.generate_singleton_mem_fppf"]
theorem generate_singleton_mem_fppf {W T : Scheme.{u}} (e : W ⟶ T)
    [Flat e] [LocallyOfFinitePresentation e] [Surjective e] :
    Sieve.generate (Presieve.singleton e) ∈ Scheme.fppfTopology T :=
  Precoverage.generate_mem_toGrothendieck (Scheme.Hom.singleton_mem_fppfPrecoverage e)

end HodgeAtoms.Stack
