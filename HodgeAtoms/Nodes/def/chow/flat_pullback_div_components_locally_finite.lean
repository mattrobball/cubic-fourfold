module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.Cycle.Support
import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Support
public import Mathlib.AlgebraicGeometry.Properties
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.scheme_prerequisites.generic_component_cycle_public.genericPoints_locallyFinite
public section

open AlgebraicGeometry

universe u

namespace HodgeAtoms.Chow

/-- The closed supports of the reduced components indexed by generic points form a locally finite
family on a locally Noetherian scheme. -/
@[blueprint "flat_pullback_div_components_locally_finite"]
theorem locallyFinite_cycleComponentι_genericPoints (X : Scheme.{u}) [IsLocallyNoetherian X] :
    LocallyFinite fun η : {x : X // x ∈ genericPoints X} =>
      Set.range (cycleComponentι X η.1) := by
  intro z
  obtain ⟨t, ht, hfin⟩ :=
    SchemeFundamentalCyclePreparation.genericPoints_locallyFinite X z
  obtain ⟨O, hOt, hO, hzO⟩ := mem_nhds_iff.mp ht
  refine ⟨O, hO.mem_nhds hzO, ?_⟩
  have key : ∀ η : {x : X // x ∈ genericPoints X},
      (Set.range (cycleComponentι X η.1) ∩ O).Nonempty → η.1 ∈ O := by
    rintro η ⟨y, hyRange, hyO⟩
    have hyClos : y ∈ closure ({η.1} : Set X) := by
      rw [← range_cycleComponentι]
      exact hyRange
    obtain ⟨w, hwO, hwEq⟩ := (mem_closure_iff.mp hyClos) O hO hyO
    rw [Set.mem_singleton_iff] at hwEq
    exact hwEq ▸ hwO
  exact (hfin.preimage Subtype.val_injective.injOn).subset fun η hη =>
    ⟨hOt (key η hη), η.2⟩

end HodgeAtoms.Chow
