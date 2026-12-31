module
public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_closed.scheme_stack_hom_representation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_closed.base_change_points_two_fibre_product_homeomorph
import HodgeAtoms.Nodes.«def».chow.stack_points.representative.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.points_map_continuous


@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Step of `properDMStack_hom_isProper_closed`: if a stack `X` over `B` is universally closed
over `B` (in the base-changed point form of `dmFiniteTypeProperStacks`), then for every scheme `T`
and every morphism `s : h_T ⟶ h_B`, the map on stack points induced by the second projection
`X ×_{h_B} h_T ⟶ h_T` is closed. -/
@[blueprint "universally_closed_stack_base_change_points_closed"]
theorem universallyClosedStack_twoFibreProductSnd_isClosedMap {B : Scheme.{u}} {X : StackOver B}
    (hX : dmFiniteTypeProperStacks.IsUniversallyClosedStack X) (T : Scheme.{u})
    (s : StackInGroupoids.Hom (schemeStack T) (schemeStack B)) :
    @IsClosedMap _ _ (dmFiniteTypeProperStacks.pointsTopology _)
      (dmFiniteTypeProperStacks.pointsTopology _)
      (Classical.choose (points_map_continuous (X := twoFibreProductStack X.toBase s)
        (Y := schemeStack T) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} X.toBase s))) := by
  dsimp [dmFiniteTypeProperStacks] at hX
  obtain ⟨f, hs, _⟩ := schemeStackHom_representation s
  subst s
  letI : TopologicalSpace (dmFiniteTypeProperStacks.baseChangePoints X (Over.mk f)) :=
    dmFiniteTypeProperStacks.baseChangePointsTopology X (Over.mk f)
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points
      (ofAlgSpace (AlgSpace.ofScheme.obj T))) :=
    dmFiniteTypeProperStacks.pointsTopology (ofAlgSpace (AlgSpace.ofScheme.obj T))
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points
      (twoFibreProductStack X.toBase (HodgeAtoms.schemeStackMap f))) :=
    dmFiniteTypeProperStacks.pointsTopology
      (twoFibreProductStack X.toBase (HodgeAtoms.schemeStackMap f))
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points (schemeStack T)) :=
    dmFiniteTypeProperStacks.pointsTopology (schemeStack T)
  have hClosed := hX (Over.mk f)
  obtain ⟨e, _, hcomm⟩ := baseChangePoints_homeomorph_twoFibreProduct X T f
  let j := Classical.choose (points_space_agreement_homeomorph (AlgSpace.ofScheme.obj T))
  let jT := (isHomeomorph_stackPointsOfScheme_id T).homeomorph
  have hClosed' : IsClosedMap (j ∘ dmFiniteTypeProperStacks.baseChangePointsProjection
      X (Over.mk f)) := j.isClosedMap.comp hClosed
  have hClosed'' : IsClosedMap
      ((j ∘ dmFiniteTypeProperStacks.baseChangePointsProjection X (Over.mk f)) ∘ e.symm) :=
    hClosed'.comp e.symm.isClosedMap
  let pointMap := Classical.choose (points_map_continuous
      (X := twoFibreProductStack X.toBase (HodgeAtoms.schemeStackMap f))
      (Y := schemeStack T)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} X.toBase (HodgeAtoms.schemeStackMap f)))
  have hmap : pointMap =
      (j ∘ dmFiniteTypeProperStacks.baseChangePointsProjection X (Over.mk f)) ∘ e.symm := by
    funext z
    have h := congrFun hcomm (e.symm z)
    change jT.symm (pointMap (e (e.symm z))) =
      jT.symm (j (dmFiniteTypeProperStacks.baseChangePointsProjection X (Over.mk f)
        (e.symm z))) at h
    rw [e.apply_symm_apply] at h
    exact jT.symm.injective h
  change IsClosedMap pointMap
  rw [hmap]
  exact hClosed''

end HodgeAtoms.Stack
