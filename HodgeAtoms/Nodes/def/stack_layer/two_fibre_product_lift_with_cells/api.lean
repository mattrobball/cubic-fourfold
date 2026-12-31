module

public import HodgeAtoms.Nodes.«def».stack_layer.two_fibre_product_lift_with_cells
import all HodgeAtoms.Nodes.«def».stack_layer.two_fibre_product_lift_with_cells
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Bicategory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {B : Scheme.{u}} {W X Y Z : StackOver B}
  (p : StackOver.Hom X Z) (r : StackOver.Hom Y Z)
  (f : StackOver.Hom W X) (g : StackOver.Hom W Y)
  (θ : @Iso (W.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor)
    (Pseudofunctor.StrongTrans.homCategory (F := W.X.toSchPseudofunctor)
      (G := Z.X.toSchPseudofunctor))
    (Pseudofunctor.StrongTrans.vcomp f.left p.left)
    (Pseudofunctor.StrongTrans.vcomp g.left r.left))

/-- The strong transformation underlying the lift is the canonical lift of the cone. -/
theorem StackOver.twoFibreProductLiftWithCells_left :
    (StackOver.twoFibreProductLiftWithCells p r f g θ).1.left =
      twoFibreProductLift.{u, u + 1} p.left r.left f.left g.left θ := by
  rfl

/-- The two projection cells of the lift are compatible with `θ` and the commutation
modification of the 2-fibre product. -/
theorem StackOver.twoFibreProductLiftWithCells_comm :
    let pL : X.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor := p.left
    let rL : Y.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor := r.left
    let fL : W.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor := f.left
    let gL : W.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor := g.left
    let L : W.X.toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} pL rL :=
      (StackOver.twoFibreProductLiftWithCells p r f g θ).1.left
    let e₁ : L ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pL rL ≅ fL :=
      (StackOver.twoFibreProductLiftWithCells p r f g θ).2.1
    let e₂ : L ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} pL rL ≅ gL :=
      (StackOver.twoFibreProductLiftWithCells p r f g θ).2.2
    let θL : fL ≫ pL ≅ gL ≫ rL := θ
    e₁.hom ▷ pL ≫ θL.hom =
      (α_ L (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pL rL) pL).hom ≫
        L ◁ (twoFibreProductComm.{u, u + 1} pL rL).hom ≫
        (α_ L (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} pL rL) rL).inv ≫
        e₂.hom ▷ rL :=
  twoFibreProductLift_comm.{u, u + 1} p.left r.left f.left g.left θ

end HodgeAtoms.Stack
