module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks

/-!
# The map of a smooth atlas to the point space is continuous
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- For a stack in groupoids `X` and a smooth atlas `A : h_U ⟶ X`, the map
`U → dmFiniteTypeProperStacks.points X`, `s ↦ dmFiniteTypeProperStacks.pointOfScheme X A.U A.map s`,
is continuous for the Zariski topology on `U` and `dmFiniteTypeProperStacks.pointsTopology X`. -/
@[blueprint "def.stack_layer.users.dm_realization.child2"]
theorem smoothAtlas_pointOfScheme_continuous (X : StackInGroupoids.{u})
    (A : SmoothAtlas X.toSchPseudofunctor) :
    @Continuous A.U (dmFiniteTypeProperStacks.points X) inferInstance
      (dmFiniteTypeProperStacks.pointsTopology X)
      (fun s => dmFiniteTypeProperStacks.pointOfScheme X A.U A.map s) :=
  continuous_iSup_rng (i := A.U) (continuous_iSup_rng (i := A.map) continuous_coinduced_rng)

end HodgeAtoms.Stack
