module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_precoverage_stable_base_change.etale_part
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_precoverage_stable_base_change.points_part
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- The étale precoverage on the small étale site of X is stable under base change: the pullback
of an étale jointly surjective family is again étale and jointly surjective. -/
@[blueprint "etale_precoverage_stable_base_change"]
theorem etalePrecoverage_stableBaseChange (X : SchPseudofunctor.{u}) :
    (etalePrecoverage X).IsStableUnderBaseChange := by
  refine ⟨?_⟩
  intro ι S Ys f hR Y g P p₁ p₂ hpb
  let hcover := hR
  dsimp [etalePrecoverage, chartEtalePrecoverage] at hR ⊢
  rcases hR with ⟨_, _⟩
  constructor
  · exact etalePrecoverage_stableBaseChange_etalePart X f hcover g p₁ p₂ hpb
  · exact etalePrecoverage_stableBaseChange_pointsPart X f hcover g p₁ p₂ hpb

end HodgeAtoms.Stack
