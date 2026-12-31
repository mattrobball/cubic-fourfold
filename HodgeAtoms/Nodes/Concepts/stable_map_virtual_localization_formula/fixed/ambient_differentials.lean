module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.fixed_component_restricted_linearization
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.fixed.degree_zero_compat
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory
import HodgeAtoms.Nodes.Concepts.dm_cotangent_action_square_isos
import HodgeAtoms.Nodes.Concepts.dm_cotangent_torus_linearization_laws.linearization_triangle
import HodgeAtoms.Nodes.Concepts.fixed_component_obstruction_cohomology.ambient_equivariance
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas

/-!
# The obstruction theory and the action on differentials

The descent isomorphism of the obstruction complex of `X` corresponds, through the map to the
differentials of `X`, to the comparison of the two pullbacks of the differentials with the relative
differentials of the action product.
-/

public section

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

/-- The obstruction theory followed by the map to the differentials of `X` is compatible with the
descent isomorphism of the obstruction complex. -/
theorem differentialsDescend :
    DifferentialsDescend D.space.isDM.1
      (groupSchemeActionProduct_isDeligneMumford D.torus.val D.space.toStackOver D.space.isDM.1)
      (groupSchemeActionProduct_isDeligneMumford D.torus.val Base
        (schemeStack_isDeligneMumford (Spec (CommRingCat.of k))))
      D.ambientProjection D.action.smul D.space.toStackOver.toBase D.structureMap.onProduct
      (D.theory.underlying.morphism ≫ dmCotangentToDifferentials (X := D.space.toStackOver)
        D.space.isDM.1 D.theory.underlying.presentation)
      D.theory.sourceDescent.descentIso := by
  let hTX := groupSchemeActionProduct_isDeligneMumford D.torus.val D.space.toStackOver D.space.isDM.1
  let hS := schemeStack_isDeligneMumford (Spec (CommRingCat.of k))
  let hTS := groupSchemeActionProduct_isDeligneMumford D.torus.val Base hS
  let B : RelativeDmCotangentPresentation D.structureMap.onProduct :=
    RelativeDmCotangentPresentation.ofSmoothAtlas hTX hTS.isAlgebraicStack
      hTS.isAlgebraicStack.nonempty_smoothAtlas.some
  obtain ⟨hp, ha⟩ := dmCotangentActionSquareIsos D.structureMap D.space.isDM.1 hS.isAlgebraicStack
    hTX hTS.isAlgebraicStack D.theory.underlying.presentation B D.flat
  exact DifferentialsDescend.of_cotangent D.space.toStackOver D.space.isDM.1 hTX hTS
    D.structureMap.onProduct _ _ _ _ _ _ D.theory.underlying.presentation B hp ha _
    (dmCotangentTorusLinearization_hom_comp D.structureMap D.space.isDM.1 hS.isAlgebraicStack hTX
      hTS.isAlgebraicStack D.theory.underlying.presentation B D.flat) _ _
    (D.ambientObstruction_equivariant B)

end HodgeAtoms.EquivariantFixedComponentData
