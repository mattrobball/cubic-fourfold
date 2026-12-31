module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.Topology.NoetherianSpace

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace HodgeAtoms

/-- An immersion into a Noetherian topological space is quasi-compact: the
preimage of any subset is homeomorphic to a subset of a Noetherian space. -/
@[blueprint "immersion_quasi_compact_of_noetherian_target"]
theorem quasiCompact_of_isImmersion_of_noetherianSpace
    {W V : Scheme.{u}} (f : W ⟶ V) [IsImmersion f] [NoetherianSpace V] :
    QuasiCompact f := by
  constructor
  intro U _ _
  have hemb : Topology.IsEmbedding (f : W → V) := f.isEmbedding
  rw [hemb.isCompact_iff, Set.image_preimage_eq_inter_range]
  exact NoetherianSpace.isCompact _

end HodgeAtoms
