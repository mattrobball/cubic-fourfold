module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.fixed_component_restricted_linearization
import HodgeAtoms.Nodes.Concepts.equivariant_fixed_component_data_public.coordinateIsogeny.api
import HodgeAtoms.Nodes.Concepts.classical_fixed_cotangent_obstruction_map.trivial_descent.api
import HodgeAtoms.Nodes.Concepts.classical_fixed_cotangent_obstruction_map.linearization_squares
import HodgeAtoms.Nodes.Concepts.classical_fixed_cotangent_obstruction_map.cotangent_equivariant
import HodgeAtoms.Nodes.Concepts.dm_cotangent_torus_linearization_laws.linearization_triangle
import HodgeAtoms.Nodes.Concepts.dm_cotangent_action_square_isos
import HodgeAtoms.Nodes.Concepts.fixed_component_obstruction_cohomology.restricted_equivariance
import HodgeAtoms.Nodes.Concepts.fixed_component_obstruction_cohomology.invariant_composite
import HodgeAtoms.Nodes.Concepts.fixed_component_obstruction_cohomology.invariant_aut
import HodgeAtoms.Nodes.Concepts.fixed_component_obstruction_cohomology.cotangent_restriction
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.api
public import HodgeAtoms.Nodes.Concepts.fixed_component_obstruction_cohomology.projector_absorb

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

local infixr:80 " ⋆ᵥ " => Pseudofunctor.StrongTrans.vcomp

/-- The composite of restricted obstruction and cotangent comparison is
invariant under the descent automorphism on the action product. -/
theorem fixedFullComposite_descent_invariant (R : D.RestrictedLinearization)
    (cell : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := D.fixedStack.X.toSchPseudofunctor) (G := (Base).X.toSchPseudofunctor))
      (D.fixedInclusion.left ⋆ᵥ D.space.toStackOver.toBase) (D.fixedStack.toBase ⋆ᵥ (Base).toBase)) :
    let hS := schemeStack_isDeligneMumford (Spec (CommRingCat.of k))
    let δ := (RelativeDmCotangentDescent D.space.isDM.1 D.fixedStack_isDM.1
      hS.isAlgebraicStack hS.isAlgebraicStack D.space.toStackOver.toBase D.fixedStack.toBase
      D.fixedInclusion.left (Base).toBase cell D.theory.underlying.presentation D.cotangent).val
    let c := (dmStackDerivedPullback D.fixedInclusion.left D.space.isDM.1 D.fixedStack_isDM.1).map
      D.theory.underlying.morphism ≫ δ
    (trivialActionDescentAut r D.inclusion.stack D.fixedStack_isDM.1 D.restrictedComplex R.descent).hom ≫
      (trivialActionDescentPullback r D.inclusion.stack D.fixedStack_isDM.1).map c =
      (trivialActionDescentPullback r D.inclusion.stack D.fixedStack_isDM.1).map c := by
  intro hS δ c
  let hTX := groupSchemeActionProduct_isDeligneMumford D.torus.val D.space.toStackOver D.space.isDM.1
  let hTF := groupSchemeActionProduct_isDeligneMumford WTor D.fixedStack D.fixedStack_isDM.1
  let hTS := groupSchemeActionProduct_isDeligneMumford D.torus.val Base hS
  let hWS := groupSchemeActionProduct_isDeligneMumford WTor Base hS
  let CX : RelativeDmCotangentPresentation D.structureMap.onProduct :=
    RelativeDmCotangentPresentation.ofSmoothAtlas hTX hTS.isAlgebraicStack
      hTS.isAlgebraicStack.nonempty_smoothAtlas.some
  let n := trivialCotangentEquivariantMorphism r D.inclusion.stack
  let CF := trivialCotangentProductPresentation r D.inclusion.stack D.fixedStack_isDM.1
  have fh := splitTorusOver_flat (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))
  have eh := trivialSchemeStackGroupAction_smul_eq_proj (G := (WTor).X)
  have ha := trivialDmStackGroupAction_smul_eq_proj WTor D.inclusion.stack
  have hφ := D.fixedUnderlyingPullback_equivariant R CX
  have hv := dmCotangentTorusLinearization_trivial (X := D.fixedStack) (Y := Base)
    n D.fixedStack_isDM.1 hS.isAlgebraicStack hTF hWS.isAlgebraicStack D.cotangent CF fh ha eh
  rw [trivialActionDescentAut_def]
  apply invariant_composite_of_trivial_linearization D.fixedStack_isDM.1 hTF
    D.fixedAction.smul D.fixedProjection ha
    ((dmStackDerivedPullback D.fixedInclusion.left D.space.isDM.1
      D.fixedStack_isDM.1).map D.theory.underlying.morphism) δ
    R.descent.descentIso
    (fixedObstructionDescentIso D.fixedInclusion.left R.squares.onProduct
      D.ambientProjection D.action.smul D.fixedProjection D.fixedAction.smul
      R.squares.projections R.squares.fixing D.space.isDM.1 D.fixedStack_isDM.1 hTX hTF _
      (dmCotangentTorusLinearization D.structureMap D.space.isDM.1 hS.isAlgebraicStack hTX
        hTS.isAlgebraicStack D.theory.underlying.presentation CX D.flat))
    (dmCotangentTorusLinearization n D.fixedStack_isDM.1 hS.isAlgebraicStack hTF
      hWS.isAlgebraicStack D.cotangent CF fh)
  · convert hφ using 1
  · convert D.fixedCotangentRestriction R cell CX using 1
  · convert hv using 1

end HodgeAtoms.EquivariantFixedComponentData
