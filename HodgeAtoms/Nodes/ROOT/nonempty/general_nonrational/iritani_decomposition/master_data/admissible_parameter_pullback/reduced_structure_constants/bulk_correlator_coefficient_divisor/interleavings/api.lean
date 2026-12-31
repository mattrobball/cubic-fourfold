module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.reduced_structure_constants.bulk_correlator_coefficient_divisor.interleavings
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.reduced_structure_constants.bulk_correlator_coefficient_divisor.interleavings
public import Mathlib.Data.Fintype.Card

public section

open scoped Classical

namespace HodgeAtoms

/-- The `i`-th entry of `restrictTupleAt` is the tuple entry at the `i`-th position of the
filtered set of positions outside `S`. -/
theorem restrictTupleAt_apply {J : Type*} [Fintype J] [LinearOrder J]
    (S : Finset J) {m m' : ℕ} (ℓ : Fin m → J)
    (hcard : (Finset.univ.filter (fun a : Fin m => ℓ a ∉ S)).card = m')
    (i : Fin m') :
    restrictTupleAt S ℓ hcard i =
      ℓ ((Finset.univ.filter (fun a : Fin m => ℓ a ∉ S)).orderEmbOfFin hcard i) := by
  rfl

end HodgeAtoms
