module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.finite_borel_descendant_stage

public noncomputable section

namespace HodgeAtoms

/-- Restrict the class-indexed cones, cotangent operators and proper
evaluations along a function, over the very same oriented finite Borel base. -/
@[blueprint "finite_borel_descendant_stage_reindex"]
def FiniteBorelDescendantStage.reindex {C C' : Type*} {n a b : ℕ} {Y B : TopCat}
    (D : FiniteBorelDescendantStage C n a b Y B) (f : C' → C) :
    FiniteBorelDescendantStage C' n a b Y B where
  hausdorff := D.hausdorff
  charts := D.charts
  compact := D.compact
  orientation := D.orientation
  P := D.P
  integral := D.integral
  noetherian := D.noetherian
  projective := D.projective
  finiteType := D.finiteType
  p := D.p
  pr := D.pr
  M c := D.M (f c)
  hM c := D.hM (f c)
  E c := D.E (f c)
  hE c := D.hE (f c)
  bundle c := D.bundle (f c)
  flat c := D.flat (f c)
  rank c := D.rank (f c)
  pureDim c := D.pureDim (f c)
  v c := D.v (f c)
  homotopy c := D.homotopy (f c)
  cone c := D.cone (f c)
  psi c := D.psi (f c)
  hP := D.hP
  ev c := D.ev (f c)
  proper c := D.proper (f c)

end HodgeAtoms
