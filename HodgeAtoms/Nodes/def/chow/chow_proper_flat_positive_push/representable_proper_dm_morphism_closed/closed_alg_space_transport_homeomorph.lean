module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.Homeomorph.Defs

public section

namespace HodgeAtoms

universe uM uN uP uQ

/-- Closedness of a map transports along homeomorphisms of its source and target. -/
@[blueprint "closed_alg_space_transport_homeomorph"]
theorem isClosedMap_of_homeomorph_transport
    {M : Type uM} {N : Type uN} {P : Type uP} {Q : Type uQ}
    [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P] [TopologicalSpace Q]
    (e : M ≃ₜ P) (d : N ≃ₜ Q) (φ : P → Q)
    (h : IsClosedMap (d.symm ∘ φ ∘ e)) : IsClosedMap φ := by
  have htransport : IsClosedMap (d ∘ (d.symm ∘ φ ∘ e) ∘ e.symm) := by
    exact d.isClosedMap.comp (h.comp e.symm.isClosedMap)
  simpa only [Function.comp_def, Homeomorph.apply_symm_apply] using htransport

end HodgeAtoms
