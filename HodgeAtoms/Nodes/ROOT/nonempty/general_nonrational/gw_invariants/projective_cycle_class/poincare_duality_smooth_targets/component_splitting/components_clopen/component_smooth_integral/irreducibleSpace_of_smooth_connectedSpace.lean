module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.IrreducibleOfConnectedDomainStalk
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.irreducibleSpace_of_smooth_connectedSpace.isDomain_stalk_of_smooth

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

/-- A connected scheme smooth over a field is irreducible. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.irreducibleSpace_of_smooth_connectedSpace"]
theorem irreducibleSpace_of_smooth_connectedSpace {K : Type u} [Field K] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of K)) [Smooth f] [ConnectedSpace X] : IrreducibleSpace X := by
  have hSpec : IsLocallyNoetherian (Spec (CommRingCat.of K)) := inferInstance
  have hPresentation : LocallyOfFinitePresentation f := inferInstance
  have hFiniteType : LocallyOfFiniteType f :=
    (@LocallyOfFinitePresentation.iff_locallyOfFiniteType X (Spec (CommRingCat.of K)) f hSpec).mp
      hPresentation
  have hNoetherian : IsLocallyNoetherian X :=
    @LocallyOfFiniteType.isLocallyNoetherian X (Spec (CommRingCat.of K)) f hFiniteType hSpec
  exact @TauCeti.AlgebraicGeometry.irreducibleSpace_of_connected_of_isDomain_stalk X hNoetherian
    inferInstance (fun x => isDomain_stalk_of_smooth (K := K) f x)
