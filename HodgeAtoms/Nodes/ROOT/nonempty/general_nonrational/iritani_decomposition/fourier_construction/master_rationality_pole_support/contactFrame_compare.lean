module

public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_map_square
public import HodgeAtoms.Nodes.Concepts.action_quotient_underlying_test_marking

public section
open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension HodgeAtoms.Stack

namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false

theorem contactFrame_underlying {S U : Scheme.{0}} {A B : Over S}
    (a : A.left ≅ U) (b : B.left ≅ U) (k : A ⟶ B)
    {ha : A.left = U} {hb : B.left = U} {hk : A = B}
    (ea : a.hom = eqToHom ha) (eb : b.hom = eqToHom hb) (ek : k = eqToHom hk) :
    a.inv ≫ k.left = b.inv := by
  subst B
  subst k
  have h : a.hom = b.hom := ea.trans eb.symm
  have he : a = b := Iso.ext h
  subst b
  change a.inv ≫ 𝟙 _ = _
  exact Category.comp_id _

theorem contactFrame_compare {S : Scheme.{0}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X Y : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (D : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val)
    (x : (stackActionQuotient G X A).X.toSchPseudofunctor.CoGrothendieck)
    (y : (stackActionQuotient G Y D).X.toSchPseudofunctor.CoGrothendieck)
    (h : x.base = y.base) :
    let P := stackActionQuotientSlicePresentation G X A
    let P' := stackActionQuotientSlicePresentation G Y D
    let W := sliceExtensionTotalComparison P.1 ⋙ P.2.val.functor
    let W' := sliceExtensionTotalComparison P'.1 ⋙ P'.2.val.functor
    let χ := (actionQuotientUnderlyingTestMarking G X A).val
    let χ' := (actionQuotientUnderlyingTestMarking G Y D).val
    ∀ (k : (W'.obj y).base.base ⟶ (W.obj x).base.base),
      (∃ h, k = eqToHom h) →
      eqToHom h ≫ χ'.inv.app y ≫ k.left = χ.inv.app x := by
  intro P P' W W' χ χ' k hk
  obtain ⟨hk,ek⟩ := hk
  let a : (W'.obj y).base.base.left ≅ x.base := χ'.app y ≪≫ eqToIso h.symm
  have ha : a.hom = eqToHom (((congrArg Over.left
      (Functor.congr_obj P'.2.property ((sliceExtensionTotalComparison P'.1).obj y))).trans
        y.fiber.2).trans h.symm) :=
    (congrArg (· ≫ eqToHom h.symm)
      ((actionQuotientUnderlyingTestMarking G Y D).property y)).trans (eqToHom_trans _ _)
  rw [← Category.assoc]
  exact contactFrame_underlying a (χ.app x) k ha
    ((actionQuotientUnderlyingTestMarking G X A).property x) ek

end HodgeAtoms
