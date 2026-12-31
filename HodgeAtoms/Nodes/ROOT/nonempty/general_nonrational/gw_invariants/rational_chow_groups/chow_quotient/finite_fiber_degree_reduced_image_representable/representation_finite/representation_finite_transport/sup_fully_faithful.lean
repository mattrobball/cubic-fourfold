module

public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over

/-!
# The inclusion of a closed substack has fully faithful components

Every component of the inclusion of a closed substack `V` of a stack `X` over a scheme `B` is
fully faithful: in each fibre it is the inclusion of the full subcategory of objects satisfying
the defining object property of `V`.
-/

public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Limits CategoricalPullback
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The components of the inclusion of a closed substack are fully faithful. -/
def closedSubstack_inclusionOver_fullyFaithful {B : Scheme.{u}} (X : StackOver B)
    (V : ClosedSubstack X.X) : ∀ b : Scheme.{u}ᵒᵖ,
    ((show V.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
      (V.inclusionOver X).left).app ⟨b⟩).toFunctor.FullyFaithful := by
  intro b
  letI := V.isClosedUnderMapObj
  letI := CategoryTheory.uliftCategory (C := X.X.toSchPseudofunctor.obj ⟨b⟩)
  letI : CategoryTheory.ObjectProperty (X.X.toSchPseudofunctor.obj ⟨b⟩) := V.objects.prop ⟨b⟩
  have hι : (V.objects.ι.app ⟨b⟩).toFunctor =
      (show CategoryTheory.ObjectProperty (X.X.toSchPseudofunctor.obj ⟨b⟩) from
        V.objects.prop ⟨b⟩).ι := rfl
  have hι2 : ((show V.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
      (V.inclusionOver X).left).app ⟨b⟩).toFunctor = (V.objects.ι.app ⟨b⟩).toFunctor := rfl
  letI : (V.objects.ι.app ⟨b⟩).toFunctor.Full := by
    rw [hι]
    exact inferInstanceAs ((show CategoryTheory.ObjectProperty
      (X.X.toSchPseudofunctor.obj ⟨b⟩) from V.objects.prop ⟨b⟩).ι.Full)
  letI : (V.objects.ι.app ⟨b⟩).toFunctor.Faithful := by
    rw [hι]
    exact inferInstanceAs ((show CategoryTheory.ObjectProperty
      (X.X.toSchPseudofunctor.obj ⟨b⟩) from V.objects.prop ⟨b⟩).ι.Faithful)
  letI : ((show V.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
      (V.inclusionOver X).left).app ⟨b⟩).toFunctor.Full :=
    hι2 ▸ (inferInstance : (V.objects.ι.app ⟨b⟩).toFunctor.Full)
  letI : ((show V.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
      (V.inclusionOver X).left).app ⟨b⟩).toFunctor.Faithful :=
    hι2 ▸ (inferInstance : (V.objects.ι.app ⟨b⟩).toFunctor.Faithful)
  exact Functor.FullyFaithful.ofFullyFaithful _

end HodgeAtoms.Stack
