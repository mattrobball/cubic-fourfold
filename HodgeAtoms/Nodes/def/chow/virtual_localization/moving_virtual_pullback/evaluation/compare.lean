module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs
public import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_precomp
public import HodgeAtoms.Nodes.«def».stack_layer.co_groth_reverse
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.evaluation.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.evaluation.compare_step

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- Compare the two evaluations at the same image label. -/
theorem quotientEvaluationId_compare_label {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X Z : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (c : A.action ⟶ (trivialCoherentAction (yonedaGrp.obj G) Z.val).action)
    (d : (stackActionQuotientSlicePresentation G X A).1 ⟶ Z.val)
    (h : IsTorsorQuotientCoconeEvaluationId G X Z A c d) :
    let P := stackActionQuotientSlicePresentation G X A
    let E := P.2.val.functor
    let D := Pseudofunctor.CoGrothendieck.map d
    let K := grothendieckPrecomp (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))) Z.val
    letI : ∀ U, IsGroupoid (Z.val.obj U) := fun U => Z.property.1 U.as
    ∀ (t : P.1.CoGrothendieck)
      (l : SchemeActionLabels G ((torsorTotalSpace G).obj (E.obj t).base)),
      ∃ χ : (⟨op (D.obj t).base, (D.obj t).fiber⟩ : Z.val.Grothendieck) ⟶
          K.obj ((Pseudofunctor.Grothendieck.map c).obj ((E.obj t).fiber.val.obj l)),
        HEq χ.base (l.fiber.down.as ≫ (E.obj t).base.fiber.π ≫
          eqToHom (Functor.congr_obj P.2.property t)).op ∧
        ∀ (m : t ⟶ t)
          (a : l ⟶ (schemeActionLabelsMap G ((torsorTotalSpace G).map (E.map m).base)).obj l),
          coGrothReverse Z.val (D.map m) ≫ χ ≫
            K.map ((Pseudofunctor.Grothendieck.map c).map
              ((Functor.Fiber.fiberInclusion.map (E.map m).fiber).app l)) =
          χ ≫ K.map ((Pseudofunctor.Grothendieck.map c).map ((E.obj t).fiber.val.map a)) := by
  refine fun t l => ?_
  let E := (stackActionQuotientSlicePresentation G X A).2.val.functor
  let K := grothendieckPrecomp (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))) Z.val
  letI : ∀ U, IsGroupoid (Z.val.obj U) := fun U => Z.property.1 U.as
  obtain ⟨χ, hb, hm⟩ := quotientEvaluationId_image_label G X Z A c d h t l
  obtain ⟨χ', hb', hm'⟩ := compare_intertwines_step G c K
    (Pseudofunctor.Grothendieck.forget Z.val)
    (stackActionQuotientSlicePresentation G X A).2.val.functor t l χ
    (fun m => coGrothReverse Z.val ((Pseudofunctor.CoGrothendieck.map d).map m)) hm
  exact ⟨χ', hb'.trans hb, hm'⟩

end HodgeAtoms.Stack
