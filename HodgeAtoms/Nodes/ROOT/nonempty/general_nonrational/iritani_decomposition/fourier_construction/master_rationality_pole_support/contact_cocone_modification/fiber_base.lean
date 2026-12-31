module

public import HodgeAtoms.Nodes.«def».stack_layer.torsor_quotient_cocone_descent_map.helpers
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.TorsorCoconeDescent

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- At a label, a morphism of equivariant maps lies over the transport
identifying the two presentations of that label. -/
theorem contact_cocone_fiber_base {S : Scheme.{u}} {H : Grp (Over S)}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u,u+1}}
    {B : CoherentGroupPresheafAction (yonedaGrp.obj H) F}
    {v w : StackActionQuotientTotal H B} (g : v ⟶ w)
    (l : SchemeActionLabels H ((torsorTotalSpace H).obj v.base)) :
    let r := (schemeActionLabelsMap H ((torsorTotalSpace H).map g.base)).obj l
    ((Functor.Fiber.fiberInclusion.map g.fiber).app l).base =
      eqToHom ((Functor.congr_obj v.fiber.property l).trans
        (Functor.congr_obj w.fiber.property r).symm) := by
  let Q := (torsorTotalSpace H).obj v.base
  let p := (Functor.whiskeringRight (SchemeActionLabels H Q) _ _).obj
    (Pseudofunctor.Grothendieck.forget B.action)
  let N := Functor.Fiber.fiberInclusion.map g.fiber
  let b := Grothendieck.forget (schemeActionPoints H Q.X ⋙ discreteCat.{u,u})
  have hN : p.IsHomLift (𝟙 b) N := g.fiber.2
  have hfac := IsHomLift.fac' p (𝟙 b) N
  have happ := congrArg (fun τ => τ.app l) hfac
  rw [NatTrans.comp_app, NatTrans.comp_app, NatTrans.id_app, eqToHom_app, eqToHom_app,
    Category.id_comp, eqToHom_trans] at happ
  exact happ

end HodgeAtoms.Stack
