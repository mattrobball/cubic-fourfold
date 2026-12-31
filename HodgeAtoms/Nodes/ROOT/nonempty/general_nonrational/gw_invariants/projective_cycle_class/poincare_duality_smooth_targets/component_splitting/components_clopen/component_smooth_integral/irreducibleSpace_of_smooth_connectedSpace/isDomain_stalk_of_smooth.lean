module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Algebra.Local.Regular
public import Hironaka.Scheme.Smooth.AdaptedCoordinates

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

/-- The local ring at any point of a scheme smooth over a field is a domain. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.irreducibleSpace_of_smooth_connectedSpace.isDomain_stalk_of_smooth"]
theorem isDomain_stalk_of_smooth {K : Type u} [Field K] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of K)) [Smooth f] (x : X) :
    IsDomain (X.presheaf.stalk x) := by
  have : IsRegularLocalRing (X.presheaf.stalk x) :=
    AlgebraicGeometry.isRegularLocalRing_stalk f x
  exact IsLocalRing.isDomain_of_isRegularLocalRing (X.presheaf.stalk x)
