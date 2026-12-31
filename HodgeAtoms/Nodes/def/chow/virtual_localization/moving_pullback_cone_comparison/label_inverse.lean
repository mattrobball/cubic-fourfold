module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.quotient_labelled_inertia
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialCoherentAction
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.quotient_label_laws
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.quotient_label_mul

/-! # The inverse of a label automorphism -/

public section

open CategoryTheory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe r u v w z

set_option backward.isDefEq.respectTransparency false

/-- The inverse of the automorphism of a label is the automorphism of the inverse label. -/
theorem trivialActionLabelIso_inv {C : Type u} [Category.{v} C] (P : Cᵒᵖ ⥤ GrpCat.{r})
    (F Z : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z})
    (q : (trivialCoherentAction P F).action ⟶
      (Grothendieck.forget (deloopedPresheaf P)).toPseudofunctor.comp Z)
    (U : C) (g : P.obj (op U)) (x : F.obj ⟨op U⟩) :
    (trivialActionLabelIso P F Z q U g x).inv = (trivialActionLabelIso P F Z q U g⁻¹ x).hom := by
  apply Iso.inv_ext
  rw [← trivialActionLabelIso_mul, mul_inv_cancel, trivialActionLabelIso_one]

end HodgeAtoms.Stack
