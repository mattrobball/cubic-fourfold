module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack

public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

variable {D C L W Q : StackInGroupoids.{u}}

/-- The curves `L ⟶ D` pulled back to `Q`, mapped to the curves pulled back to `W`, for a map `Q ⟶ W`
over `D`. -/
abbrev pulledCurveBaseMap (πL : StackInGroupoids.Hom L D) {p : StackInGroupoids.Hom W D}
    {q : StackInGroupoids.Hom Q D} (g : StackInGroupoids.Hom Q W) (e : Cell(Q, D; g.vcomp p, q)) :
    StackInGroupoids.Hom (twoFibreProductStack q πL) (twoFibreProductStack p πL) :=
  twoFibreProductLift.{u, u + 1} p πL
    (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q πL ≫ g)
    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q πL)
    (Bicategory.associator (B := SchPseudofunctor.{u}) _ g p ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) _ e ≪≫ twoFibreProductComm q πL)

/-- A piece `l : L ⟶ C` of the curves `C ⟶ D`, pulled back to `Q`. -/
abbrev pulledCurvePiece (q : StackInGroupoids.Hom Q D) {π : StackInGroupoids.Hom C D}
    {πL : StackInGroupoids.Hom L D} (l : StackInGroupoids.Hom L C)
    (c : Cell(L, D; πL, l.vcomp π)) :
    StackInGroupoids.Hom (twoFibreProductStack q πL) (twoFibreProductStack q π) :=
  twoFibreProductLift.{u, u + 1} q π
    (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q πL)
    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q πL ≫ l)
    (twoFibreProductComm q πL ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) _ c ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{u}) _ l π).symm)

/-- A section `s` of the curves `L ⟶ D`, pulled back to `W`. -/
abbrev pulledCurveSection (p : StackInGroupoids.Hom W D) {πL : StackInGroupoids.Hom L D}
    (s : StackInGroupoids.Hom D L)
    (c : Cell(D, D; Pseudofunctor.StrongTrans.id D.toSchPseudofunctor, s.vcomp πL)) :
    StackInGroupoids.Hom W (twoFibreProductStack p πL) :=
  twoFibreProductLift.{u, u + 1} p πL (Pseudofunctor.StrongTrans.id W.toSchPseudofunctor) (p ≫ s)
    (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) p ≪≫
      (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) p).symm ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) p c ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{u}) p s πL).symm)

/-- The pulled-back curves lie over `g`. -/
abbrev pulledCurveBaseMap_over (πL : StackInGroupoids.Hom L D) {p : StackInGroupoids.Hom W D}
    {q : StackInGroupoids.Hom Q D} (g : StackInGroupoids.Hom Q W) (e : Cell(Q, D; g.vcomp p, q)) :
    Cell(twoFibreProductStack q πL, W;
      (pulledCurveBaseMap πL g e).vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p πL),
      Pseudofunctor.StrongTrans.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q πL) g) :=
  twoFibreProductLift_fstIso.{u, u + 1} p πL _ _ _

/-- The pulled-back piece lies over `Q`. -/
abbrev pulledCurvePiece_over (q : StackInGroupoids.Hom Q D) {π : StackInGroupoids.Hom C D}
    {πL : StackInGroupoids.Hom L D} (l : StackInGroupoids.Hom L C)
    (c : Cell(L, D; πL, l.vcomp π)) :
    Cell(twoFibreProductStack q πL, Q; TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q πL,
      (pulledCurvePiece q l c).vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q π)) :=
  (twoFibreProductLift_fstIso.{u, u + 1} q π _ _ _).symm

/-- The pulled-back section is a section. -/
abbrev pulledCurveSection_over (p : StackInGroupoids.Hom W D) {πL : StackInGroupoids.Hom L D}
    (s : StackInGroupoids.Hom D L)
    (c : Cell(D, D; Pseudofunctor.StrongTrans.id D.toSchPseudofunctor, s.vcomp πL)) :
    Cell(W, W; Pseudofunctor.StrongTrans.id W.toSchPseudofunctor,
      (pulledCurveSection p s c).vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p πL)) :=
  (twoFibreProductLift_fstIso.{u, u + 1} p πL _ _ _).symm

end HodgeAtoms.Stack
