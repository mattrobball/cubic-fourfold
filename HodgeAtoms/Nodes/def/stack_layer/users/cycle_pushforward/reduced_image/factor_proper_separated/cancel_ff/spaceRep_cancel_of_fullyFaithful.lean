module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.factor_proper_separated.cancel_ff.fiberwise_equiv
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.factor_proper_separated.cancel_ff.spaceRep_transport
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public import HodgeAtoms.Nodes.«def».stack_layer.base_hom_property
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A representation of the composite on one test scheme descends across a fibrewise
fully faithful postcomposition, without changing its base morphism. -/
@[blueprint "reduced_image.factor_proper_separated.cancel_ff.spaceRep_cancel_of_fullyFaithful"]
theorem spaceRep_cancel_of_fullyFaithful
    {P : BaseHomProperty.{u}}
    {F G H : TauCeti.AlgebraicGeometry.SchPseudofunctor.{u}} (δ : F ⟶ G) (g : G ⟶ H)
    (hg : ∀ T : Scheme.{u}, (g.app (.mk (op T))).toFunctor.Full ∧
      (g.app (.mk (op T))).toFunctor.Faithful)
    (T : Scheme.{u}) (t : (schemeStack T).toSchPseudofunctor.StrongTrans G)
    (R : SpaceRep (δ ≫ g) (t ≫ g)) (hP : P R.toBase) :
    ∃ R' : SpaceRep δ t, P R'.toBase := by
  obtain ⟨e, hSnd⟩ :=
    @twoFibreProduct_cancel_fullyFaithful_equiv F G H δ g hg T t
  exact spaceRep_transport_of_bicategory_equiv δ g t e hSnd R hP

end HodgeAtoms.Stack
