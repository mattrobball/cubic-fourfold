module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.CoherentEquivariantMaps

public noncomputable section

open CategoryTheory Opposite
open scoped Bicategory

namespace HodgeAtoms.Stack

open AlgebraicGeometry
open scoped MonObj Pseudofunctor.StrongTrans

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The component of a morphism of equivariant maps lies over the identity label. -/
theorem coherentMaps_app_base {S : Scheme.{u}} (G : Grp (Over S))
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F) (Q : Mod (Over S) G.X)
    (V W : CoherentEquivariantMaps G A Q) (t : V ⟶ W) (o : SchemeActionLabels G Q) :
    (t.val.app o).base = eqToHom ((Functor.congr_obj V.property o).trans
      (Functor.congr_obj W.property o).symm) := by
  let K := (Functor.whiskeringRight (SchemeActionLabels G Q) _ _).obj
    (Pseudofunctor.Grothendieck.forget A.action)
  let b := Grothendieck.forget (schemeActionPoints G Q.X ⋙ discreteCat.{u,u})
  have ht : K.IsHomLift (𝟙 b) t.val := t.property
  have h := congrArg (fun α => NatTrans.app α o) (IsHomLift.fac' K (𝟙 b) t.val)
  simp only [NatTrans.comp_app, NatTrans.id_app, Category.id_comp,
    CategoryTheory.eqToHom_app, eqToHom_trans] at h
  exact h

end HodgeAtoms.Stack
