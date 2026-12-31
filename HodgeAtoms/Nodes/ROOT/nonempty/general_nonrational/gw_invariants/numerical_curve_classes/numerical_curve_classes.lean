module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing_public.oneCyclePairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle_public.imageCycle

@[expose] public section

universe u

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

open AlgebraicGeometry CategoryTheory
open cycle_group_and_degree_pairing.one_cycle_pairing
open cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

/-- The numerical class of the algebraic image cycle of a map from a Noetherian source curve,
formed in the quotient by cycles pairing to zero with every invertible sheaf. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes"]
noncomputable def numericalCurveClassOfMap {k : Type u} [Field k] {Y : Scheme.{u}}
    (p : Y ⟶ Spec (.of k)) [IsProper p] {C : Scheme.{u}} [IsNoetherian C] (f : C ⟶ Y) :=
  QuotientAddGroup.mk'
    (⨅ L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y,
      (oneCyclePairing p L).ker)
    (stable_map_image_cycle.imageCycle f)

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
