module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

variable {F G H K : SchPseudofunctor.{u}} (α : F ⟶ H) (β : G ⟶ H)
  (a : K ⟶ F) (b : K ⟶ G) (e : a ≫ α ≅ b ≫ β)

/-- The map to a 2-fibre product with components `a` and `b` has first projection equal to `a`. -/
@[blueprint "two_fibre_product_lift_fst"]
theorem twoFiberProductLift_fst :
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} α β a b e ≫
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} α β = a := by
  refine cat_strongTrans_ext (fun V => rfl) fun f x => heq_of_eq ?_
  change 𝟙 _ ≫ (a.naturality f).hom.toNatTrans.app x ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ = _
  simp

/-- The map to a 2-fibre product with components `a` and `b` has second projection equal to `b`. -/
@[blueprint "two_fibre_product_lift_snd"]
theorem twoFiberProductLift_snd :
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} α β a b e ≫
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} α β = b := by
  refine cat_strongTrans_ext (fun V => rfl) fun f x => heq_of_eq ?_
  change 𝟙 _ ≫ (b.naturality f).hom.toNatTrans.app x ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ = _
  simp

/-- Composition with the identity on the left does not change a transformation of pseudofunctors
with values in categories. -/
@[blueprint "strong_trans_id_comp_eq"]
theorem strongTrans_id_comp_eq : 𝟙 K ≫ a = a := by
  refine cat_strongTrans_ext (fun V => rfl) fun f x => heq_of_eq ?_
  change 𝟙 _ ≫ (a.app _).toFunctor.map (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ ≫
    (a.naturality f).hom.toNatTrans.app x ≫ 𝟙 _ = _
  simp

/-- Two invertible modifications with equal sources and equal targets agree when their components
at every object do. -/
@[blueprint "modification_iso_heq_of_components"]
theorem modificationIso_heq {a a' b b' : F ⟶ G} (ha : a = a') (hb : b = b')
    (e : a ≅ b) (e' : a' ≅ b')
    (h : ∀ V x, HEq ((e.hom.as.app V).toNatTrans.app x) ((e'.hom.as.app V).toNatTrans.app x)) :
    HEq e e' := by
  subst ha hb
  refine heq_of_eq (Iso.ext ?_)
  ext V x
  exact eq_of_heq (h V x)

end HodgeAtoms.Stack
