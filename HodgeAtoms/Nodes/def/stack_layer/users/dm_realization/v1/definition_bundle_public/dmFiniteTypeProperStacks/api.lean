module

public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import all HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.is_finite_type

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The bundle tests separatedness on relative isomorphism presheaves of objects
with a common structure map to the given base. -/
theorem dmFiniteTypeProperStacks_isSeparated_iff {B : Scheme.{u}} (𝒳 : StackOver B) :
    dmFiniteTypeProperStacks.IsSeparatedStack 𝒳 ↔
      IsAlgebraicStack 𝒳.X ∧ ∀ (T : Scheme.{u})
        (a b : StackInGroupoids.Hom (schemeStack T) 𝒳.X),
        𝒳.str ((a.app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) =
          𝒳.str ((b.app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) →
        ∀ R : SpaceRep a b, IsProperHom R.isomToBase := by
  exact Iff.rfl

/-- Local finite type in the definition bundle is tested by some smooth atlas over the base. -/
theorem dmFiniteTypeProperStacks_isLocallyOfFiniteTypeStack_iff {B : Scheme.{u}}
    (X : StackOver B) :
    dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack X ↔
      IsAlgebraicStack X.X ∧ ∃ A : SmoothAtlas X.X.toSchPseudofunctor,
        LocallyOfFiniteType (X.atlasStr A) := by
  rfl

/-- A finite-type stack in the definition bundle has a quasi-compact, locally finite type
smooth atlas over the base. -/
theorem dmFiniteTypeProperStacks_isFiniteTypeStack_iff {B : Scheme.{u}} (X : StackOver B) :
    dmFiniteTypeProperStacks.IsFiniteTypeStack X ↔
      IsAlgebraicStack X.X ∧ ∃ A : SmoothAtlas X.X.toSchPseudofunctor,
        QuasiCompact (X.atlasStr A) ∧ LocallyOfFiniteType (X.atlasStr A) :=
  StackOver.IsFiniteType.iff_hasFiniteTypeAtlas X

end HodgeAtoms.Stack
