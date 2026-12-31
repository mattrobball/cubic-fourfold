module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.concreteCoconeLift
import all HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.concreteCoconeLift
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.unitCartesianReverse
import all HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.unitCartesianReverse

public section
open CategoryTheory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u
set_option backward.isDefEq.respectTransparency false

/-- Inverting fibre arrows lifts a chart on a Grothendieck category
to the opposite chart on the total category, uniquely up to isomorphism. -/
theorem coGrothendieckReverse_chart {C D : Type*} [Category* C] [Category* D]
    (P : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (hP : ∀ U : Cᵒᵖ, IsGroupoid (P.obj ⟨U⟩))
    (H : D ⥤ P.Grothendieck) :
    ∃ J : Dᵒᵖ ⥤ P.CoGrothendieck,
      J.rightOp ⋙ coGrothendieckReverseFunctor P hP = H ∧
      ∀ T : Dᵒᵖ ⥤ P.CoGrothendieck,
        (T.rightOp ⋙ coGrothendieckReverseFunctor P hP ≅ H) → Nonempty (J ≅ T) := by
  let R := coGrothendieckReverseFunctor P hP
  have : R.Full := by
    constructor
    intro x y f
    exact ⟨(coGrothOfRev hP (a := y.unop) (b := x.unop) f).op, coGrothRev_ofRev hP f⟩
  have : R.Faithful := by
    constructor
    intro x y f g h
    exact Quiver.Hom.unop_inj (coGrothRev_injective hP h)
  let j (d : Dᵒᵖ) : P.CoGrothendieck := ⟨(H.obj d.unop).base.unop, (H.obj d.unop).fiber⟩
  let J : Dᵒᵖ ⥤ P.CoGrothendieck :=
    { obj := j
      map := fun {x y} f => (R.preimage (X := op (j y)) (Y := op (j x)) (H.map f.unop)).unop
      map_id := by
        intro x
        apply Quiver.Hom.op_inj
        apply R.map_injective
        rw [Quiver.Hom.op_unop, R.map_preimage, op_id, R.map_id, unop_id, H.map_id]
        rfl
      map_comp := by
        intro x y z f g
        apply Quiver.Hom.op_inj
        apply R.map_injective
        rw [Quiver.Hom.op_unop, R.map_preimage, op_comp, R.map_comp,
          Quiver.Hom.op_unop, Quiver.Hom.op_unop, R.map_preimage, R.map_preimage, unop_comp, H.map_comp] }
  have hJ : J.rightOp ⋙ R = H := by
    refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
    intro x y f
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact R.map_preimage (X := op (j (op x))) (Y := op (j (op y))) (H.map f)
  refine ⟨J, hJ, ?_⟩
  intro T i
  let t := i ≪≫ (eqToIso hJ).symm
  let e : T.rightOp ≅ J.rightOp := NatIso.ofComponents
    (fun x => R.preimageIso (t.app x)) (by
      intro x y f
      apply R.map_injective
      rw [R.map_comp, R.map_comp]
      exact (congrArg (_ ≫ ·) (R.map_preimage _)).trans ((t.hom.naturality f).trans
        (congrArg (· ≫ _) (R.map_preimage _).symm)))
  refine ⟨NatIso.ofComponents (fun z => (e.app z.unop).unop) ?_⟩
  intro x y f
  exact congrArg Quiver.Hom.unop (e.hom.naturality f.unop).symm
end HodgeAtoms.Stack
