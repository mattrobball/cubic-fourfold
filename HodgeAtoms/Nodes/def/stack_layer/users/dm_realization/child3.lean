module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_atlas_points_open
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks

/-!
# The map of a smooth atlas on points is open

New-layer restatement (all schemes of a universe `u`, no base) of the old `smoothAtlas_pointOfScheme_isOpenMap` (stated there
over schemes over `Spec ℂ` at universe 0).
-/

@[expose] public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- For a stack in groupoids `X` on all schemes and a smooth atlas `A : h_U ⟶ X`, the map
`|U| → |X|`, `s ↦ pointOfScheme X U A s`, is open for the Zariski topology on `U` and the topology of
points of `X` (Stacks, Tag 04XE). -/
@[blueprint "def.stack_layer.users.dm_realization.child3"]
theorem smoothAtlas_pointOfScheme_isOpenMap (X : StackInGroupoids.{u})
    (A : SmoothAtlas X.toSchPseudofunctor) :
    @IsOpenMap A.U (dmFiniteTypeProperStacks.points X) inferInstance
      (dmFiniteTypeProperStacks.pointsTopology X)
      (fun s => dmFiniteTypeProperStacks.pointOfScheme X A.U A.map s) := by
  apply etaleAtlas_isOpenMap A.map
  refine ⟨A.isSmooth.1, A.isSmooth.2.1, ?_⟩
  intro T q
  obtain ⟨R, hR⟩ := A.isSmooth.2.2 T q
  refine ⟨R, ?_⟩
  obtain ⟨π, hπ⟩ :=
    (holdsViaSome_iff_exists (P := @Smooth) (q := R.toBase)).mp hR
  apply (holdsViaSome_iff_exists
    (P := fun {V W : Scheme} (f : V ⟶ W) => Flat f ∧ LocallyOfFinitePresentation f)
    (q := R.toBase)).mpr
  refine ⟨π, ?_⟩
  letI : Smooth (yoneda.preimage (π.a ≫ R.toBase)) := hπ
  exact ⟨inferInstance, inferInstance⟩

end HodgeAtoms.Stack
