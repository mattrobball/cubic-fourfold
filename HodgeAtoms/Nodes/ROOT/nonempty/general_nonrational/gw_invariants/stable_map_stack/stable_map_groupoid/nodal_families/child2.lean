module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.Prestable

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry Limits

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.nodal_families

noncomputable section

/-- Every irreducible component of the geometric fibre of a prestable family over a field
has dimension one. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.nodal_families.child2"]
theorem prestableFamily_geometricFiber_pureDimension {X S : Scheme.{0}} (π : X ⟶ S)
    [TauCeti.AlgebraicGeometry.PrestableFamily π]
    (K : Type 0) [Field K]
    (s : Scheme.Spec.obj (op (CommRingCat.of K)) ⟶ S) :
    TauCeti.IsPureDimensional 1 (pullback π s : Scheme.{0}) := by
  have hpure : TauCeti.AlgebraicGeometry.PureRelativeDimension 1 (pullback.snd π s) :=
    TauCeti.AlgebraicGeometry.PureRelativeDimension.of_syntomicOfRelativeDimension _
  exact ((TauCeti.AlgebraicGeometry.pureRelativeDimension_iff_of_field (K := K) (d := 1)
    (pullback.snd π s)).mp hpure).2

end

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.nodal_families
