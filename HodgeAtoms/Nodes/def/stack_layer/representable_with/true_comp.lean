module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.is_proper_stack_comp_uc.composite_representation_of_representable

/-!
# Composition of morphisms representable by algebraic spaces

For pseudofunctors on the category of all schemes of universe `u`, representability by algebraic
spaces with the always-true property is preserved by composition of strong transformations. This
is the always-true case of Stacks Project Tag 0301.
-/

public noncomputable section

open CategoryTheory Bicategory Limits Opposite TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- For pseudofunctors on schemes of universe `u`, the composite of two strong transformations
that are representable by algebraic spaces with the always-true property is again representable
by algebraic spaces with the always-true property. -/
@[blueprint "def.stack_layer.representable_with.true_comp"]
theorem IsRepresentableWith.true_comp {F G H : SchPseudofunctor.{u}}
    (f : F.StrongTrans G) (g : G.StrongTrans H)
    (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (hg : IsRepresentableWith (fun _ _ _ => True) g) :
    IsRepresentableWith (fun _ _ _ => True) (Pseudofunctor.StrongTrans.vcomp f g) := by
  refine ⟨hf.1, hg.2.1, fun T t => ?_⟩
  obtain ⟨R, -⟩ := hg.2.2 T t
  obtain ⟨Q⟩ := compositeRepresentation_of_representable f g hf T t R
  exact ⟨Q, trivial⟩

end HodgeAtoms.Stack
