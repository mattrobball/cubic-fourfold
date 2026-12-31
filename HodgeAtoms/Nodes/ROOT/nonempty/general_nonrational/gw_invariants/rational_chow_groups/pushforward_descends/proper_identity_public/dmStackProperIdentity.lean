module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_identity

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms.Stack

universe u u₁ v₁ v w

section CategoricalPullbackProjections

open CategoryTheory.Limits CategoricalPullback

variable {A B C : Type*} [Category A] [Category B] [Category C]


end CategoricalPullbackProjections


section Representation

open CategoryTheory.Limits CategoricalPullback TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans










end Representation

/-- The identity of a separated finite-type Deligne–Mumford stack over a scheme is proper. -/
@[blueprint "dm_stack_proper_identity"]
theorem dmStackProperIdentity {B : Scheme.{u}} (X : StackOver B)
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X) :
    IsProperMorphismDMStacks hX hX (𝟙 X.toOver) := by
  have hhomeo := fun (T : Scheme.{u})
      (t : TauCeti.AlgebraicGeometry.StackInGroupoids.Hom (schemeStack T) X.X) =>
    isHomeomorph_choose_snd_id X.X t
  refine ⟨?qc, ?lft, ?diag, ?closed⟩
  case qc =>
    intro T t V _ hV
    let tA := dmFiniteTypeProperStacks.pointsTopology
      (twoFibreProductStack (X := X.X) (Y := X.X) (Pseudofunctor.StrongTrans.id _) t)
    let tB := dmFiniteTypeProperStacks.pointsTopology (schemeStack T)
    exact (IsHomeomorph.homeomorph _ (hhomeo T t)).isCompact_preimage.2 hV
  case lft =>
    intro T t A
    exact locallyOfFiniteType_atlas_snd_id t A
  case diag =>
    exact exists_proper_diagonal_id X.X.toSchPseudofunctor X.X.isGroupoid
  case closed =>
    intro T t
    let tA := dmFiniteTypeProperStacks.pointsTopology
      (twoFibreProductStack (X := X.X) (Y := X.X) (Pseudofunctor.StrongTrans.id _) t)
    let tB := dmFiniteTypeProperStacks.pointsTopology (schemeStack T)
    exact (IsHomeomorph.homeomorph _ (hhomeo T t)).isClosedMap

end HodgeAtoms.Stack
