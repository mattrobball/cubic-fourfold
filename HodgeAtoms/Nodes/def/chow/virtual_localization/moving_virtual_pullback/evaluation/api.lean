module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs
import all HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs
public import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_precomp
public import HodgeAtoms.Nodes.«def».stack_layer.co_groth_reverse

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
theorem quotientEvaluationId_image_label {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X Z : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (c : A.action ⟶ (trivialCoherentAction (yonedaGrp.obj G) Z.val).action)
    (d : (stackActionQuotientSlicePresentation G X A).1 ⟶ Z.val)
    (h : IsTorsorQuotientCoconeEvaluationId G X Z A c d) :
    let P := stackActionQuotientSlicePresentation G X A
    let post := P.2.val.functor ⋙ stackActionQuotientTotalMap G c
    let image := Pseudofunctor.CoGrothendieck.map d
    let z (t : P.1.CoGrothendieck) : Z.val.Grothendieck :=
      ⟨op (image.obj t).base, (image.obj t).fiber⟩
    let K := grothendieckPrecomp (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))) Z.val
    letI : ∀ U, IsGroupoid (Z.val.obj U) := fun U => Z.property.1 U.as
    ∀ (t : P.1.CoGrothendieck)
      (l : SchemeActionLabels G ((torsorTotalSpace G).obj (post.obj t).base)),
      ∃ χ : z t ⟶ K.obj ((post.obj t).fiber.val.obj l),
        HEq χ.base (l.fiber.down.as ≫ (post.obj t).base.fiber.π ≫
          eqToHom (Functor.congr_obj P.2.property t)).op ∧
        ∀ (m : t ⟶ t)
          (a : l ⟶ (schemeActionLabelsMap G ((torsorTotalSpace G).map (post.map m).base)).obj l),
          coGrothReverse Z.val (image.map m) ≫ χ ≫
            K.map ((Functor.Fiber.fiberInclusion.map (post.map m).fiber).app l) =
          χ ≫ K.map ((post.obj t).fiber.val.map a) := by
  unfold IsTorsorQuotientCoconeEvaluationId at h
  obtain ⟨χ, hb, hl, hm⟩ := h
  refine fun t l => ⟨χ t l, hb t l, fun m a => ?_⟩
  rw [coGrothReverse_eq]
  exact (hm m l).trans (hl t a).symm

end HodgeAtoms.Stack
