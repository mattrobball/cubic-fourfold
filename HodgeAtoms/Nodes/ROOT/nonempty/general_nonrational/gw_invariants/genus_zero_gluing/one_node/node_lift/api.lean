module
public import HodgeAtoms.Nodes.def.chow.refined_gysin_flat_helpers.lift_with_cells
public import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.stack_two_fibre_products.lift
public import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
import all HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
import all HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.stack_two_fibre_products.lift_app_squareComparison
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.def.chow.virtual_localization.equivariant_conormal_differential.base_change.api

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

variable {A B C D : StackInGroupoids.{0}}
  {p : B.toSchPseudofunctor ⟶ D.toSchPseudofunctor}
  {q : C.toSchPseudofunctor ⟶ D.toSchPseudofunctor}
  {a : A.toSchPseudofunctor ⟶ B.toSchPseudofunctor}
  {b : A.toSchPseudofunctor ⟶ C.toSchPseudofunctor}
  {c : a ≫ p ≅ b ≫ q}

theorem nodeProductCell (p : B.toSchPseudofunctor ⟶ D.toSchPseudofunctor)
    (q : C.toSchPseudofunctor ⟶ D.toSchPseudofunctor) :
    IsTwoCartesianWithCell (F := B) (X := D) (F' := twoFibreProductStack p q) (X' := C)
      p q (TauCeti.Stack.twoFiberProduct.fst.{1,0} p q) (TauCeti.Stack.twoFiberProduct.snd.{1,0} p q) (twoFibreProductComm p q) := by
  obtain ⟨_,ha,hf,hs,hc,_⟩ := stackTwoFibreProductCartesianCell p q
  exact IsTwoCartesianWithCell.of_square (stackTwoFibreProductCartesianSquare p q) ha
    (heq_of_eq hf) (heq_of_eq hs) (heq_of_eq hc)

theorem nodeLiftEquiv
    (h : IsTwoCartesianWithCell (F := B) (X := D) (F' := A) (X' := C) p q a b c) :
    StackInGroupoids.Hom.IsFiberwiseEquiv (X := A) (Y := twoFibreProductStack p q)
      (twoFibreProductLift.{0,1} p q a b c) := by
  apply (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mpr
  intro S
  obtain ⟨⟨_, _, _, P, k, l, u, hu⟩, hP, hk, hl, hc⟩ := h.exists_square
  change P = A.toSchPseudofunctor at hP
  subst P
  change HEq k a at hk
  change HEq l b at hl
  cases eq_of_heq hk
  cases eq_of_heq hl
  change HEq u c at hc
  cases eq_of_heq hc
  rw [twoFibreProductLift_app_eq_squareComparison]
  exact hu (op S)

theorem nodeLiftIso
    (v : A.toSchPseudofunctor ⟶ (twoFibreProductStack p q).toSchPseudofunctor)
    (α : v ≫ (TauCeti.Stack.twoFiberProduct.fst.{1,0} p q) ≅ a) (β : v ≫ (TauCeti.Stack.twoFiberProduct.snd.{1,0} p q) ≅ b)
    (h : ∀ V x, (p.app V).toFunctor.map (cellAt α.hom V x) ≫ cellAt c.hom V x =
      cellAt (twoFibreProductComm p q).hom V ((v.app V).toFunctor.obj x) ≫
        (q.app V).toFunctor.map (cellAt β.hom V x)) :
    Nonempty (v ≅ twoFibreProductLift.{0,1} p q a b c) := by
  let i := twoFibreProductLift_fstIso.{0,1} p q a b c
  let j := twoFibreProductLift_sndIso.{0,1} p q a b c
  suffices ∀ V x, (p.app V).toFunctor.map (cellAt (α ≪≫ i.symm).hom V x) ≫
      cellAt (twoFibreProductComm p q).hom V
        (((twoFibreProductLift.{0,1} p q a b c).app V).toFunctor.obj x) =
      cellAt (twoFibreProductComm p q).hom V ((v.app V).toFunctor.obj x) ≫
        (q.app V).toFunctor.map (cellAt (β ≪≫ j.symm).hom V x) by
    obtain ⟨e,-⟩ := exists_two_cell_of_withCell (nodeProductCell p q)
      (α ≪≫ i.symm).hom (β ≪≫ j.symm).hom this
    exact ⟨e⟩
  intro V x
  change (p.app V).toFunctor.map (cellAt α.hom V x ≫ 𝟙 _) ≫ cellAt c.hom V x =
    _ ≫ (q.app V).toFunctor.map (cellAt β.hom V x ≫ 𝟙 _)
  rw [Category.comp_id, Category.comp_id]
  exact h V x

end HodgeAtoms.Stack
