module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_maps
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

private theorem inv_comp_comp {C : Type*} [Category C] {a b c d e f k l m : C} (i : a ≅ b)
    (j : m ≅ l) {t₁ : b ⟶ c} {t₂ : c ⟶ d} {t₃ : d ⟶ m} {r₁ : a ⟶ e} {r₂ : e ⟶ f} {r₃ : f ⟶ k}
    {r₄ : k ⟶ l} (h : i.hom ≫ t₁ ≫ t₂ ≫ t₃ ≫ j.hom = r₁ ≫ r₂ ≫ r₃ ≫ r₄) :
    i.inv ≫ r₁ ≫ r₂ ≫ r₃ ≫ r₄ ≫ j.inv = t₁ ≫ t₂ ≫ t₃ := by
  have h' := congrArg (fun x => i.inv ≫ x ≫ j.inv) h
  simpa using h'.symm

/-- The pulled-back section is, on the curves over the base, the section it comes from, and this is
compatible with the two structure maps. -/
theorem pulledCurveSection_marking {D L W : StackInGroupoids.{u}} (p : StackInGroupoids.Hom W D)
    {πL : StackInGroupoids.Hom L D} (s : StackInGroupoids.Hom D L)
    (c : Cell(D, D; Pseudofunctor.StrongTrans.id D.toSchPseudofunctor, s.vcomp πL)) :
    let σ := pulledCurveSection p s c
    ∃ a : Cell(W, L; σ.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p πL), p.vcomp s),
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (pulledCurveSection_over p s c) p ≪≫
          Bicategory.associator (B := SchPseudofunctor.{u}) σ _ p ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) σ (twoFibreProductComm p πL) ≪≫
          (Bicategory.associator (B := SchPseudofunctor.{u}) σ _ πL).symm ≪≫
          Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) a πL ≪≫
          Bicategory.associator (B := SchPseudofunctor.{u}) p s πL =
        Bicategory.leftUnitor (B := SchPseudofunctor.{u}) p ≪≫
          (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) p).symm ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) p c := by
  refine ⟨twoFibreProductLift_sndIso.{u, u + 1} p πL _ _ _, Iso.ext ?_⟩
  have h := twoFibreProductLift_comm.{u, u + 1} p πL
    (Pseudofunctor.StrongTrans.id W.toSchPseudofunctor) (p ≫ s)
    (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) p ≪≫
      (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) p).symm ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) p c ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{u}) p s πL).symm)
  exact inv_comp_comp (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
    (twoFibreProductLift_fstIso.{u, u + 1} p πL _ _ _) p)
    (Bicategory.associator (B := SchPseudofunctor.{u}) p s πL).symm h

end HodgeAtoms.Stack
