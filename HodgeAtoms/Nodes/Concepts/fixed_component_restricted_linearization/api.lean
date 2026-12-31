module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.fixed_component_restricted_linearization
import all HodgeAtoms.Nodes.Concepts.fixed_component_restricted_linearization

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

namespace EquivariantFixedComponentData

variable {k : Type} [Field k] {r : ℕ} {D : EquivariantFixedComponentData k r}

set_option quotPrecheck false in
/-- The split torus of rank `r` whose characters index the weights. -/
local notation "WTor" => splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))

/-- The descent is restricted exactly when its isomorphism is the pullback through
the projection and action squares. -/
theorem ActionSquares.isRestrictedDescent_iff (Q : D.ActionSquares) (descent : D.RestrictedDescent) :
    Q.IsRestrictedDescent descent ↔
    descent.descentIso =
      fixedObstructionDescentIso D.fixedInclusion.left Q.onProduct D.ambientProjection
      D.action.smul D.fixedProjection D.fixedAction.smul Q.projections Q.fixing
      D.space.isDM.1 D.fixedStack_isDM.1 (groupSchemeActionProduct_isDeligneMumford D.torus.val D.space.toStackOver D.space.isDM.1) (groupSchemeActionProduct_isDeligneMumford WTor D.fixedStack D.fixedStack_isDM.1)
      D.theory.E D.theory.sourceDescent.descentIso :=
  Iff.rfl

end EquivariantFixedComponentData

end HodgeAtoms
