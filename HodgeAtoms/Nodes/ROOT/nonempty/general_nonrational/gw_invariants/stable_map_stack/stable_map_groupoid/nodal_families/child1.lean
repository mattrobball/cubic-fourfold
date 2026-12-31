module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.AlgebraicGeometry.Curves.Node.Reduced

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry Limits

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.nodal_families

noncomputable section

/-- The geometric fibre of a prestable family over a field is reduced. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.nodal_families.child1"]
theorem prestableFamily_geometricFiber_isReduced {X S : Scheme.{0}} (π : X ⟶ S)
    [TauCeti.AlgebraicGeometry.PrestableFamily π]
    (K : Type 0) [Field K]
    (s : Scheme.Spec.obj (op (CommRingCat.of K)) ⟶ S) :
    AlgebraicGeometry.IsReduced (pullback π s) := by
  have hgeom : AlgebraicGeometry.GeometricallyReduced π :=
    TauCeti.AlgebraicGeometry.AtWorstNodalOfRelativeDimensionOne.geometricallyReduced
      (inferInstance : TauCeti.AlgebraicGeometry.PrestableFamily π).atWorstNodalOfRelativeDimensionOne
  exact AlgebraicGeometry.pullback_of_geometrically hgeom.geometrically_isReduced K s

end

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.nodal_families
