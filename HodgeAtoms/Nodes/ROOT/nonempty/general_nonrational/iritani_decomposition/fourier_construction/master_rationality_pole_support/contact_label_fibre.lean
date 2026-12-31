module

public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

theorem contact_label_fibre {S : Scheme.{0}} {H : Grp (Over S)}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}}
    (B : CoherentGroupPresheafAction (yonedaGrp.obj H) F)
    (P : Mod (Over S) H.X) (v : CoherentEquivariantMaps H B P)
    (U : Over S) (s : U ⟶ P.X) :
    let b := (yonedaGrp.obj H).singleObjSection.toFunctor.obj (op U)
    let l : SchemeActionLabels H P := ⟨b,⟨⟨s⟩⟩⟩
    ∀ x : B.action.obj ⟨b⟩, HEq x (coherentEquivariantMap_at H B P U s v) →
      (⟨b,x⟩ : B.action.Grothendieck) = v.val.obj l := by
  intro b l x hx
  have hc : ∀ {C D : Cat.{0,1}} (h : C = D) (z : C),
      HEq ((eqToHom h).toFunctor.obj z) z := by
    intro C D h z
    subst D
    rfl
  exact Pseudofunctor.Grothendieck.ext (Functor.congr_obj v.property l).symm
    (hx.trans (hc _ _))

end HodgeAtoms.Stack
