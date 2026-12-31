module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Circle
public import TauCeti.Geometry.Hodge.Realification
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.circle_action_public.rationalRealFormEquiv
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.circle_action_public.rationalRealFormEquiv
@[expose] public section
open scoped DirectSum TensorProduct
open TauCeti TauCeti.Hodge
universe u
namespace HodgeAtoms.CircleAction
variable {W : Type u} [AddCommGroup W] [Module ℂ W]
variable {ω : Conjugation W}


namespace Bigrading





end Bigrading





variable {H : Type u} [AddCommGroup H] [Module ℚ H]


/-- The circle action intertwines the real form inclusion with the weight action:
`ι (h z x) = w z (ι x)`. -/
@[blueprint "ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.circle_action.circle_action_apply"]
theorem circle_action_apply
    (D : Bigrading (ℂ ⊗[ℚ] H)
      (latticeConjugation (isBaseChange_ratTensorMap ℂ H))) (z : Circle)
    (x : ℝ ⊗[ℚ] H) :
    (rationalRealFormEquiv H (circle_action D z x) : ℂ ⊗[ℚ] H) =
      D.complexWeightAction z (rationalRealFormEquiv H x : ℂ ⊗[ℚ] H) := by
  simp [circle_action]
  rfl



end HodgeAtoms.CircleAction
