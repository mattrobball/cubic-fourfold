module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.proper_stack_hom
import HodgeAtoms.Nodes.def.stack_layer.users.chow_quotient.closed_inclusion_proper
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A morphism of stacks in groupoids `i : A ⟶ Z` whose functor on every fibre is fully faithful
(for instance the inclusion of a closed substack) is separated: it has a relative diagonal
`A ⟶ A ×_Z A` (with invertible 2-morphisms to the identity on each projection, compatible with
the comparison 2-morphism) that is proper. -/
@[blueprint "reduced_image.factor_proper_separated.ff_diagonal"]
theorem properDiagonal_of_fullyFaithful {A Z : StackInGroupoids.{u}}
    (i : StackInGroupoids.Hom A Z)
    (hi : ∀ T : Scheme.{u}, (i.app (.mk (op T))).toFunctor.Full ∧
      (i.app (.mk (op T))).toFunctor.Faithful) :
    ∃ (δ : A.toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} i i)
      (eA : δ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} i i ≅ 𝟙 A.toSchPseudofunctor)
      (eB : δ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} i i ≅ 𝟙 A.toSchPseudofunctor),
      eA.hom ▷ i = (α_ δ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} i i) i).hom ≫
        δ ◁ (twoFibreProductComm.{u, u + 1} i i).hom ≫
          (α_ δ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} i i) i).inv ≫ eB.hom ▷ i ∧
      IsProperStack δ :=
  closedInclusion_relativeDiag_proper i fun b => by
    have h := hi (Opposite.unop b)
    haveI : (i.app ⟨b⟩).toFunctor.Full := h.1
    haveI : (i.app ⟨b⟩).toFunctor.Faithful := h.2
    exact Functor.FullyFaithful.ofFullyFaithful _

end HodgeAtoms.Stack
