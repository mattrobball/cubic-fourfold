module

public import HodgeAtoms.Nodes.«def».chow.trivial_action_mixed_stage_projection
import all HodgeAtoms.Nodes.«def».chow.trivial_action_mixed_stage_projection

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] (r : ℕ)

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

/-- The underlying strong transformation of the mixed-stage projection for the trivial
action is the composite of the projection of the mixed space to the action quotient with
the projection of the action quotient to `F`. -/
theorem trivialActionMixedProjection_left (F : FppfSliceStack (Spec (CommRingCat.of k))) {v d : ℤ}
    {desc : _} (hdesc : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) F F
      (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val) (𝟙 _) desc)
    (a : EdidinGrahamStablePair (K := k) r v d) :
    (trivialActionMixedProjection r F hdesc a).left =
      (a.toQuotient (stackActionQuotientForget Tgrp F
        (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val))).left ≫
      (trivialActionQuotientProjection Tgrp F desc hdesc).left :=
  Over.comp_left _ _

end HodgeAtoms.Stack
