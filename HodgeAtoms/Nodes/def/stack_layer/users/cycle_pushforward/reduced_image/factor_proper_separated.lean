module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.sep_helpers
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.factor_proper_separated.ff_diagonal
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.factor_proper_separated.iso_transport
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.factor_proper_separated.cancel_ff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Step of `isProperMorphismDMStacks_of_closedSubstacks`: separatedness of `factor : W ⟶ V`
(a relative diagonal `W ⟶ W ×_V W` that is proper), from separatedness of `p : X ⟶ Y` (the
diagonal of `W` over `V` is a base change of that of `X` over `Y`). -/
@[blueprint "reduced_image.factor_proper_separated"]
theorem isProperMorphismDMStacks_of_closedSubstacks_separated {B : Scheme.{u}} {X Y : StackOver B}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (p : StackOver.Hom X Y) (hp : IsProperMorphismDMStacks hX hY p)
    (W : ClosedSubstack X.X) (V : ClosedSubstack Y.X)
    (hW : IsDeligneMumford (W.toStackOver X).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (W.toStackOver X) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (W.toStackOver X))
    (hV : IsDeligneMumford (V.toStackOver Y).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (V.toStackOver Y) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (V.toStackOver Y))
    (factor : StackOver.Hom (W.toStackOver X) (V.toStackOver Y))
    (e : Nonempty (((show W.toStack.toSchPseudofunctor ⟶ V.toStack.toSchPseudofunctor from
          factor.left) ≫
          (show V.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
            (V.inclusionOver Y).left)) ≅
        (show W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
          (W.inclusionOver X).left) ≫
          (show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from p.left))) :
    (∃ (δ : (W.toStackOver X).X.toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} factor.left factor.left)
        (eA : δ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} factor.left factor.left ≅
          𝟙 (W.toStackOver X).X.toSchPseudofunctor)
        (eB : δ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} factor.left factor.left ≅
          𝟙 (W.toStackOver X).X.toSchPseudofunctor),
        eA.hom ▷ factor.left = (α_ δ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} factor.left factor.left)
            factor.left).hom ≫
          δ ◁ (twoFibreProductComm.{u, u + 1} factor.left factor.left).hom ≫
            (α_ δ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} factor.left factor.left) factor.left).inv ≫
            eB.hom ▷ factor.left ∧
        IsProperStack δ) := by
  have hW_sep := properDiagonal_of_fullyFaithful (W.inclusionOver X).left (fun T =>
    let PW := W.objects
    ⟨(ObjectProperty.fullyFaithfulι (PW.prop ⟨op T⟩)).full,
      (ObjectProperty.fullyFaithfulι (PW.prop ⟨op T⟩)).faithful⟩)
  have hg := dmStackProperComposition_sep (W.inclusionOver X).left p.left hW_sep hp.2.2.1
  have hfi := properDiagonal_of_iso e.some hg
  exact properDiagonal_of_comp_fullyFaithful factor.left (V.inclusionOver Y).left (fun T =>
    let PV := V.objects
    ⟨(ObjectProperty.fullyFaithfulι (PV.prop ⟨op T⟩)).full,
      (ObjectProperty.fullyFaithfulι (PV.prop ⟨op T⟩)).faithful⟩) hfi

end HodgeAtoms.Stack
