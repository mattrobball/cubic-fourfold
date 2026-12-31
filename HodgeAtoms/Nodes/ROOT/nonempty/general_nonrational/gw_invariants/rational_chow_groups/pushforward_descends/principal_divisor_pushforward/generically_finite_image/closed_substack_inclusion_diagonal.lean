module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».stack_layer.proper_stack_hom
import HodgeAtoms.Nodes.def.stack_layer.users.chow_quotient.closed_inclusion_proper
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm

@[expose] public section

open CategoryTheory Bicategory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry

open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Step of `closedSubstack_inclusionOver_isProper`: separatedness of the closed substack
inclusion. The inclusion `P.ι` of the full sub-pseudofunctor is fully faithful, so its relative
diagonal is an equivalence on every fibre and hence proper. -/
@[blueprint "generically_finite_image.closed_substack_inclusion_diagonal"]
theorem closedSubstack_inclusionOver_diagonal {B : Scheme.{u}} {X : StackOver B}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (Z : ClosedSubstack X.X)
    (hZ : IsDeligneMumford (Z.toStackOver X).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (Z.toStackOver X) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (Z.toStackOver X)) :
    ∃ (δ : (Z.toStackOver X).X.toSchPseudofunctor ⟶
          TauCeti.Stack.twoFiberProduct.{u + 1, u} (Z.inclusionOver X).left (Z.inclusionOver X).left)
        (eA : δ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (Z.inclusionOver X).left (Z.inclusionOver X).left ≅
          𝟙 (Z.toStackOver X).X.toSchPseudofunctor)
        (eB : δ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (Z.inclusionOver X).left (Z.inclusionOver X).left ≅
          𝟙 (Z.toStackOver X).X.toSchPseudofunctor),
      eA.hom ▷ (Z.inclusionOver X).left =
        (α_ δ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (Z.inclusionOver X).left (Z.inclusionOver X).left)
          (Z.inclusionOver X).left).hom ≫
          δ ◁ (twoFibreProductComm.{u, u + 1} (Z.inclusionOver X).left (Z.inclusionOver X).left).hom ≫
            (α_ δ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (Z.inclusionOver X).left (Z.inclusionOver X).left)
              (Z.inclusionOver X).left).inv ≫ eB.hom ▷ (Z.inclusionOver X).left ∧
      IsProperStack δ := by
  let P : X.X.toSchPseudofunctor.ObjectProperty := Z.objects
  let _ : P.IsClosedUnderMapObj := Z.isClosedUnderMapObj
  let ι : StackInGroupoids.Hom (Z.toStackOver X).X X.X := P.ι
  have hff : ∀ b : Scheme.{u}ᵒᵖ, (ι.app ⟨b⟩).toFunctor.FullyFaithful := fun b =>
    CategoryTheory.ObjectProperty.fullyFaithfulι (P.prop ⟨b⟩)
  exact closedInclusion_relativeDiag_proper ι hff

end HodgeAtoms.Stack
