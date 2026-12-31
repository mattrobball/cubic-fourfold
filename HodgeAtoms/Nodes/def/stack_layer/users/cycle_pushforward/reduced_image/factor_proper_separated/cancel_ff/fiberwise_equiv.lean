module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.factor_proper_separated.cancel_ff.fiberwise_postcomposition
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.factor_proper_separated.cancel_ff.fiberwise_postcomposition_equivalence
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Equivalence
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Limits
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Fully faithful postcomposition gives an equivalence of the two 2-fibre-product
pseudofunctors that preserves the coordinate in the test scheme. -/
@[blueprint "reduced_image.factor_proper_separated.cancel_ff.fiberwise_equiv"]
theorem twoFibreProduct_cancel_fullyFaithful_equiv
    {F G H : SchPseudofunctor.{u}} (δ : F ⟶ G) (g : G ⟶ H)
    (hg : ∀ T : Scheme.{u}, (g.app (.mk (op T))).toFunctor.Full ∧
      (g.app (.mk (op T))).toFunctor.Faithful)
    (T : Scheme.{u}) (t : (schemeStack T).toSchPseudofunctor.StrongTrans G) :
    ∃ e : Bicategory.Equivalence (TauCeti.Stack.twoFiberProduct.{u + 1, u} δ t) (TauCeti.Stack.twoFiberProduct.{u + 1, u} (δ ≫ g) (t ≫ g)),
      ∀ (b : Scheme.{u}ᵒᵖ) (x : (TauCeti.Stack.twoFiberProduct.{u + 1, u} (δ ≫ g) (t ≫ g)).obj ⟨b⟩),
        ((e.inv.app ⟨b⟩).toFunctor.obj x).snd = x.snd := by
  obtain ⟨η, hη⟩ := twoFibreProduct_postcomposition_strongTrans δ g T t
  have hfiber := twoFibreProduct_cancel_fullyFaithful_postcomposition_fiber_equivalence_data
    δ g hg T t η hη
  choose inv unit counit hdata using hfiber
  let e := Pseudofunctor.StrongTrans.equivalenceMk η inv unit counit (fun b => (hdata b).1)
  refine ⟨e, ?_⟩
  intro b x
  simpa only [e, Pseudofunctor.StrongTrans.equivalenceMk_inv_app] using (hdata ⟨b⟩).2 x

end HodgeAtoms.Stack
