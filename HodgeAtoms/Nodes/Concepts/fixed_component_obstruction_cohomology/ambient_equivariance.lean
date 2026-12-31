module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.fixed_component_restricted_linearization
import HodgeAtoms.Nodes.Concepts.dm_cotangent_action_descent.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom.api

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms.EquivariantFixedComponentData

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

variable {k : Type} [Field k] {r : ℕ} (D : EquivariantFixedComponentData k r)

set_option quotPrecheck false in
local notation "Base" => (⟨schemeStack (Spec (CommRingCat.of k)),
  𝟙 (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor⟩ :
    StackOver (Spec (CommRingCat.of k)))

/-- The full obstruction arrow commutes with the cotangent linearization from
the action and projection squares for every product presentation. -/
theorem ambientObstruction_equivariant
    (B : RelativeDmCotangentPresentation D.structureMap.onProduct) :
    let hTX := groupSchemeActionProduct_isDeligneMumford D.torus.val D.space.toStackOver D.space.isDM.1
    let hS := schemeStack_isDeligneMumford (Spec (CommRingCat.of k))
    let hTS := groupSchemeActionProduct_isDeligneMumford D.torus.val Base hS
    let o := dmCotangentTorusLinearization D.structureMap D.space.isDM.1 hS.isAlgebraicStack
      hTX hTS.isAlgebraicStack D.theory.underlying.presentation B D.flat
    (dmStackDerivedPullback D.ambientProjection D.space.isDM.1 hTX).map
        D.theory.underlying.morphism ≫ o.hom =
      D.theory.sourceDescent.descentIso.hom ≫
        (dmStackDerivedPullback D.action.smul D.space.isDM.1 hTX).map D.theory.underlying.morphism := by
  intro hTX hS hTS o
  have eqv := (isEquivariantDerivedHom_iff D.space.isDM.1 D.action D.theory.sourceDescent
    _ D.theory.underlying.morphism).mp (D.theory.equivariant B)
  rw [dmCotangentActionDescent_descentIso] at eqv
  exact eqv

end HodgeAtoms.EquivariantFixedComponentData
