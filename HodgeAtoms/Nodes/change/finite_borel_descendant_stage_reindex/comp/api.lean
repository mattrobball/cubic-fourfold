module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.finite_borel_descendant_stage_reindex
import all HodgeAtoms.Nodes.change.finite_borel_descendant_stage_reindex

public noncomputable section

namespace HodgeAtoms

/-- Reindexing a stage twice is reindexing by the composite map. -/
theorem FiniteBorelDescendantStage.reindex_reindex {C C' C'' : Type*} {n a b : ℕ}
    {Y B : TopCat} (D : FiniteBorelDescendantStage C n a b Y B)
    (f : C' → C) (g : C'' → C') :
    (D.reindex f).reindex g = D.reindex (fun x => f (g x)) := by
  rfl

end HodgeAtoms
