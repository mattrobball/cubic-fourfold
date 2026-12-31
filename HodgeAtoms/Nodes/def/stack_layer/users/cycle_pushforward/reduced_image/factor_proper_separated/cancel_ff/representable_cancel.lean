module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.factor_proper_separated.cancel_ff.spaceRep_cancel_of_fullyFaithful
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.factor_proper_separated.cancel_ff.spaceRep_base_property_of_eq

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Limits
open CategoryTheory.Limits.CategoricalPullback
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Cancellation of a fibrewise fully faithful morphism for representability: if
`δ : F ⟶ G` and `g : G ⟶ H` are strong transformations of pseudofunctors on schemes, `G` has
groupoid fibres, the functor of `g` on every fibre is fully faithful, and `δ ≫ g` is
representable by algebraic spaces with property `P`, then so is `δ` (for `t : h_T ⟶ G` the
2-fibre product `F ×_G h_T` is equivalent to `F ×_H h_T` along `t ≫ g`, over `h_T`). -/
@[blueprint "reduced_image.factor_proper_separated.cancel_ff.representable_cancel"]
theorem isRepresentableWith_of_comp_fullyFaithful {P : BaseHomProperty.{u}}
    {F G H : SchPseudofunctor.{u}} (δ : F ⟶ G) (g : G ⟶ H) (hG : IsGroupoidValued G)
    (hg : ∀ T : Scheme.{u}, (g.app (.mk (op T))).toFunctor.Full ∧
      (g.app (.mk (op T))).toFunctor.Faithful)
    (h : IsRepresentableWith P (δ ≫ g)) : IsRepresentableWith P δ := by
  apply isRepresentableWith_of_fiberwise_cancel δ g hG h
  intro T t R hP
  exact spaceRep_cancel_of_fullyFaithful δ g hg T t R hP

end HodgeAtoms.Stack
