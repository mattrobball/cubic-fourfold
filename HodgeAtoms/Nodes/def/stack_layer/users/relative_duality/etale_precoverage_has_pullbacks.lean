module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.source_site_pullbacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- Every étale covering presieve on the small étale site of X has pairwise pullbacks: the pullback
of two arrows of an étale covering exists in the small étale site. -/
@[blueprint "etale_precoverage_has_pullbacks"]
theorem etalePrecoverage_hasPullbacks (X : SchPseudofunctor.{u}) :
    (etalePrecoverage X).HasPullbacks := by
  have := etaleSite_hasPullbacks X
  exact ⟨fun _ _ => inferInstance⟩

end HodgeAtoms.Stack
