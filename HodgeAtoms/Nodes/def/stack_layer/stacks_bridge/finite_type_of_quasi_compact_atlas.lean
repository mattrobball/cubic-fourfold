module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack.StacksBridge

universe u

/-- For a locally finite type algebraic stack, any smooth atlas quasi-compact over the base
witnesses finite type. -/
@[blueprint "finite_type_of_quasi_compact_atlas"]
theorem isFiniteType_of_quasiCompact_atlas
    {S : Scheme.{u}} (𝒳 : StackOver S) (h𝒳 : IsAlgebraicStack 𝒳.X)
    (hlft : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack 𝒳)
    (A : SmoothAtlas 𝒳.X.toSchPseudofunctor) (hqc : QuasiCompact (𝒳.atlasStr A)) :
    dmFiniteTypeProperStacks.IsFiniteTypeStack 𝒳 := by
  refine ⟨h𝒳, A, hqc, ?_⟩
  exact (finite_type_atlas_criterion 𝒳 h𝒳).1.mpr hlft A

end HodgeAtoms.Stack.StacksBridge
