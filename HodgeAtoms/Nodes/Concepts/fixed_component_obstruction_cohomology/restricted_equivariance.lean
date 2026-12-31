module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.fixed_component_restricted_linearization
import HodgeAtoms.Nodes.Concepts.fixed_component_restricted_linearization.api
import HodgeAtoms.Nodes.Concepts.fixed_component_obstruction_cohomology.restricted_naturality
import HodgeAtoms.Nodes.Concepts.fixed_component_obstruction_cohomology.ambient_equivariance

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms.EquivariantFixedComponentData

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

variable {k : Type} [Field k] {r : ℕ} (D : EquivariantFixedComponentData k r)

set_option quotPrecheck false in
local notation "WTor" => splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))
set_option quotPrecheck false in
local notation "Base" => (⟨schemeStack (Spec (CommRingCat.of k)),
  𝟙 (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor⟩ :
    StackOver (Spec (CommRingCat.of k)))

/-- The pulled-back obstruction morphism intertwines the restricted descent with
the restriction of the cotangent linearization, for any product presentation. -/
theorem fixedUnderlyingPullback_equivariant (R : D.RestrictedLinearization)
    (B : RelativeDmCotangentPresentation D.structureMap.onProduct) :
    let hTX := groupSchemeActionProduct_isDeligneMumford D.torus.val D.space.toStackOver D.space.isDM.1
    let hTF := groupSchemeActionProduct_isDeligneMumford WTor D.fixedStack D.fixedStack_isDM.1
    let hS := schemeStack_isDeligneMumford (Spec (CommRingCat.of k))
    let hTS := groupSchemeActionProduct_isDeligneMumford D.torus.val Base hS
    let o := dmCotangentTorusLinearization D.structureMap D.space.isDM.1 hS.isAlgebraicStack
      hTX hTS.isAlgebraicStack D.theory.underlying.presentation B D.flat
    let φ := (dmStackDerivedPullback D.fixedInclusion.left D.space.isDM.1 D.fixedStack_isDM.1).map
      D.theory.underlying.morphism
    (dmStackDerivedPullback D.fixedProjection D.fixedStack_isDM.1 hTF).map φ ≫
        (fixedObstructionDescentIso D.fixedInclusion.left R.squares.onProduct D.ambientProjection
          D.action.smul D.fixedProjection D.fixedAction.smul R.squares.projections R.squares.fixing
          D.space.isDM.1 D.fixedStack_isDM.1 hTX hTF _ o).hom =
      R.descent.descentIso.hom ≫ (dmStackDerivedPullback D.fixedAction.smul D.fixedStack_isDM.1 hTF).map φ := by
  intro hTX hTF hS hTS o φ
  rw [(R.squares.isRestrictedDescent_iff R.descent).mp R.isRestrictedDescent]
  have eqv := D.ambientObstruction_equivariant B
  have comparison := fixedObstructionDescentIso_natural
    (F := D.fixedStack.X) (X := D.space.toStackOver.X)
    (TF := (groupSchemeActionProduct (WTor).X D.fixedStack).X)
    (TX := (groupSchemeActionProduct D.torus.val.X D.space.toStackOver).X)
    (E := D.theory.E) (L := D.theory.underlying.presentation.cotangentObject
      D.space.isDM.1 hS.isAlgebraicStack)
    D.fixedInclusion.left R.squares.onProduct
    D.ambientProjection D.action.smul D.fixedProjection D.fixedAction.smul R.squares.projections
    R.squares.fixing D.space.isDM.1 D.fixedStack_isDM.1 hTX hTF D.theory.underlying.morphism
    D.theory.sourceDescent.descentIso o eqv
  exact comparison

end HodgeAtoms.EquivariantFixedComponentData
