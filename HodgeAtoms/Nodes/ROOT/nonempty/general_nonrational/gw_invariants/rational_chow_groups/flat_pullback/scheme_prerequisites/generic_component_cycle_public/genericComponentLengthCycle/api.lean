module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.scheme_prerequisites.generic_component_cycle_public.genericComponentLengthCycle
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.scheme_prerequisites.generic_component_cycle_public.genericComponentLengthCycle

public section

open AlgebraicGeometry

namespace SchemeFundamentalCyclePreparation

/-- The generic component cycle has the actual stalk length at a generic point. -/
theorem genericComponentLengthCycle_apply (T : Scheme) [IsLocallyNoetherian T]
    (x : T) (hx : x ∈ genericPoints T) :
    genericComponentLengthCycle T x =
      ((Module.length (T.presheaf.stalk x) (T.presheaf.stalk x)).toNat : ℤ) := by
  classical
  show (if _ : x ∈ genericPoints T then
      ((Module.length (T.presheaf.stalk x) (T.presheaf.stalk x)).toNat : ℤ) else 0) = _
  exact dite_eq_left hx

/-- Outside generic points of components the generic component cycle vanishes. -/
theorem genericComponentLengthCycle_eq_zero_of_not_mem_genericPoints
    (T : Scheme) [IsLocallyNoetherian T] (x : T) (hx : x ∉ genericPoints T) :
    genericComponentLengthCycle T x = 0 := by
  classical
  show (if _ : x ∈ genericPoints T then
      ((Module.length (T.presheaf.stalk x) (T.presheaf.stalk x)).toNat : ℤ) else 0) = 0
  exact dif_neg hx

end SchemeFundamentalCyclePreparation
