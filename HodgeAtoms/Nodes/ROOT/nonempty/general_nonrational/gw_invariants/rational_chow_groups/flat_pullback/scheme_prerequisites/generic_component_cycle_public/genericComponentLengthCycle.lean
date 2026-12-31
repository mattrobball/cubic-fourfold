module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.HopkinsLevitzki
public import TauCeti.Topology.Sober
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.scheme_prerequisites.generic_component_cycle_public.genericPoints_locallyFinite
@[expose] public section
open AlgebraicGeometry
namespace SchemeFundamentalCyclePreparation
/-- The generic-component local-length cycle in Mathlib's native carrier, with coefficients from
the actual structure-sheaf stalks. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.generic_component_length_cycle"] noncomputable def genericComponentLengthCycle (T : Scheme) [IsLocallyNoetherian T] : AlgebraicCycle T ℤ := by
  classical
  let multiplicity (x : genericPoints T) : ℕ := (Module.length (T.presheaf.stalk x.1) (T.presheaf.stalk x.1)).toNat
  let coefficient (x : T) : ℤ := if hx : x ∈ genericPoints T then (multiplicity ⟨x, hx⟩ : ℤ) else 0
  exact
    { toFun := coefficient
      supportWithinDomain' := by simp
      supportLocallyFiniteWithinDomain' := by
        intro z _
        obtain ⟨t, ht, hfin⟩ := genericPoints_locallyFinite T z
        refine ⟨t, ht, hfin.subset ?_⟩
        rintro x ⟨hxt, hx⟩
        refine ⟨hxt, ?_⟩
        by_contra h
        exact hx (by simp [coefficient, h]) }
end SchemeFundamentalCyclePreparation
