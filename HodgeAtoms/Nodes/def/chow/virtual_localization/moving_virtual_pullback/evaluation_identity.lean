module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs
public import HodgeAtoms.Nodes.«def».stack_layer.co_groth_reverse
public import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_precomp
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.evaluation.compare
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.marked_label_step

/-! # The comparison arrows of a cocone evaluated at the identity of the presentation -/

public noncomputable section

open CategoryTheory Opposite
open scoped Bicategory

namespace HodgeAtoms.Stack

open AlgebraicGeometry
open scoped MonObj Pseudofunctor.StrongTrans

universe u

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- If the identity of the presentation of a quotient satisfies the evaluation property for a
cocone, then every point of the presentation has a comparison arrow, natural for its
endomorphisms, to the cocone at each label. -/
theorem evaluationId_comparison_identity {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (hZ : (∀ U, IsGroupoid ((stackActionQuotientSlicePresentation G X A).1.obj ⟨U⟩)) ∧
      (stackActionQuotientSlicePresentation G X A).1.IsStack (Scheme.fppfTopology.over S))
    [∀ U, IsGroupoid ((stackActionQuotientSlicePresentation G X A).1.obj U)]
    (c : A.action ⟶ (trivialCoherentAction (yonedaGrp.obj G)
      (stackActionQuotientSlicePresentation G X A).1).action)
    (h : IsTorsorQuotientCoconeEvaluationId G X ⟨_, hZ⟩ A c (𝟙 _))
    (t : (stackActionQuotientSlicePresentation G X A).1.CoGrothendieck)
    (l : SchemeActionLabels G ((torsorTotalSpace G).obj
      ((stackActionQuotientSlicePresentation G X A).2.val.functor.obj t).base)) :
    let P := stackActionQuotientSlicePresentation G X A
    let E := P.2.val.functor
    let K := grothendieckPrecomp (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))) P.1
    ∃ χ : (⟨op t.base, t.fiber⟩ : P.1.Grothendieck) ⟶
        K.obj ((Pseudofunctor.Grothendieck.map c).obj ((E.obj t).fiber.val.obj l)),
      HEq χ.base (l.fiber.down.as ≫ (E.obj t).base.fiber.π ≫
        eqToHom (Functor.congr_obj P.2.property t)).op ∧
      ∀ (m : t ⟶ t)
        (a : l ⟶ (schemeActionLabelsMap G ((torsorTotalSpace G).map (E.map m).base)).obj l),
        coGrothReverse P.1 m ≫ χ ≫ K.map ((Pseudofunctor.Grothendieck.map c).map
            ((Functor.Fiber.fiberInclusion.map (E.map m).fiber).app l)) =
          χ ≫ K.map ((Pseudofunctor.Grothendieck.map c).map ((E.obj t).fiber.val.map a)) := by
  intro P E K
  exact comparison_of_eq_id P.1 (Pseudofunctor.CoGrothendieck.map (𝟙 P.1))
    (Pseudofunctor.CoGrothendieck.map_id_eq (F := P.1)) t _ _ _
    (quotientEvaluationId_compare_label G X ⟨P.1, hZ⟩ A c (𝟙 P.1) h t l)

end HodgeAtoms.Stack
