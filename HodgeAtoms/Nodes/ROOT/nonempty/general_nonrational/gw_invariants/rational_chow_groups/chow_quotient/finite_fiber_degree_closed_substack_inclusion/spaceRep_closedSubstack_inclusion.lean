module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_fiber_degree_reduced_image_representable.representation_finite.representation_finite_transport.sup_fully_faithful
import HodgeAtoms.Nodes.Stack.transport
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.factor_proper_separated.cancel_ff.spaceRep_cancel_of_fullyFaithful

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Limits CategoricalPullback
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Representations of the field fibre transport across the closed-substack inclusion with
compatible projections to the field scheme. -/
@[blueprint "stack_finite_fiber_degree_closed_substack_inclusion.spaceRep"]
theorem spaceRep_closedSubstack_inclusion {B : Scheme.{u}}
    {X : StackOver B} (V : ClosedSubstack X.X)
    {S : StackOver B}
    (q : StackOver.Hom S (ClosedSubstack.toStackOver X V))
    {F : Type u} [Field F]
    (rV : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) V.toStack) :
    (∀ R : SpaceRep q.left rV,
      ∃ (R' : SpaceRep (q.left.vcomp (V.inclusionOver X).left)
          (rV.vcomp (V.inclusionOver X).left))
          (e : R'.space ≅ R.space),
        e.inv ≫ R'.toBase = R.toBase) ∧
    (∀ R' : SpaceRep (q.left.vcomp (V.inclusionOver X).left)
          (rV.vcomp (V.inclusionOver X).left),
      ∃ (R : SpaceRep q.left rV) (e : R.space ≅ R'.space),
        e.inv ≫ R.toBase = R'.toBase) := by
  let ι : V.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor :=
    (V.inclusionOver X).left
  let hff : ∀ b : Scheme.{u}ᵒᵖ, (ι.app ⟨b⟩).toFunctor.FullyFaithful := fun b =>
    HodgeAtoms.Stack.closedSubstack_inclusionOver_fullyFaithful X V b
  constructor
  · intro R
    let R' := spaceRep_transport (Iso.refl _) (Iso.refl _) hff R
    have hspace : R'.space = R.space := rfl
    cases hspace
    let e : R'.space ≅ R.space := Iso.refl R.space
    have hbase' : e.inv ≫ R'.toBase = R.toBase := by
      dsimp [e, R', spaceRep_transport]
      rfl
    exact ⟨R', e, hbase'⟩
  · intro R'
    let P : BaseHomProperty.{u} := fun {A T'} p =>
      ∃ e : A ≅ R'.space, HEq (e.inv ≫ p) R'.toBase
    obtain ⟨R, hbase⟩ :=
      spaceRep_cancel_of_fullyFaithful (P := P) q.left ι
        (fun T => ⟨(hff (op T)).full, (hff (op T)).faithful⟩)
        (Spec (CommRingCat.of F)) rV R' (by
          refine ⟨Iso.refl R'.space, ?_⟩
          have h : (Iso.refl R'.space).inv ≫ R'.toBase = R'.toBase := Category.id_comp _
          exact heq_of_eq h)
    obtain ⟨e, he⟩ := hbase
    exact ⟨R, e, eq_of_heq he⟩

end HodgeAtoms.Stack
