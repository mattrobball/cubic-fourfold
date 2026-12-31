module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Suppose that, for every scheme T and every test map t from the scheme stack of T to G, whenever R
is an algebraic-space representation of the composite transformation δ ≫ g after base change along
t ≫ g and P holds for its projection to the base, there is an algebraic-space representation R' of
δ after base change along t whose projection to the base has P. Then P-representability of δ ≫ g and
groupoid-valuedness of G imply P-representability of δ.
-/
@[blueprint "reduced_image.factor_proper_separated.cancel_ff.fiberwise_cancel_wrapper"]
theorem isRepresentableWith_of_fiberwise_cancel
    {P : BaseHomProperty.{u}} {F G H : TauCeti.AlgebraicGeometry.SchPseudofunctor.{u}}
    (δ : F ⟶ G) (g : G ⟶ H) (hG : IsGroupoidValued G)
    (h : IsRepresentableWith P (δ ≫ g))
    (hCancel : ∀ (T : Scheme.{u})
      (t : (schemeStack T).toSchPseudofunctor.StrongTrans G)
      (R : SpaceRep (δ ≫ g) (t ≫ g)), P R.toBase → ∃ R' : SpaceRep δ t, P R'.toBase) :
    IsRepresentableWith P δ := by
  refine ⟨h.1, hG, ?_⟩
  intro T t
  obtain ⟨R, hP⟩ := h.2.2 T (t ≫ g)
  exact hCancel T t R hP

end HodgeAtoms.Stack
