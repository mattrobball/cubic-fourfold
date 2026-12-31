module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.stackActionQuotientProjection
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdPrecompHelpers
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_labelled_charts
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.markedChartNaturality
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.markedChartMorphNat

public section

open CategoryTheory Opposite AlgebraicGeometry Limits
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {S : Scheme.{u}} (G : Grp (Over S)) [IsAffineHom G.X.hom] [Flat G.X.hom]
  [LocallyOfFinitePresentation G.X.hom]

/-- A marked chart over the base with initial split marks, evaluation isomorphisms,
lifted label arrows and evaluation arrows natural in both the label and the torsor. -/
theorem exists_stackActionQuotient_markedChart_eval
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩)) :
    ∃ (Φ : A.action.Grothendieckᵒᵖ ⥤ StackActionQuotientTotal G A)
      (l : ∀ z : A.action.Grothendieck,
        SchemeActionLabels G ((torsorTotalSpace G).obj (Φ.obj (op z)).base))
      (i : ∀ z, (Φ.obj (op z)).fiber.val.obj (l z) ≅ z)
      (base : ∀ z, (l z).base = z.base)
      (b : ∀ (y : StackActionQuotientTotal G A)
        (k : SchemeActionLabels G ((torsorTotalSpace G).obj y.base)),
        Φ.obj (op (y.fiber.val.obj k)) ⟶ y),
      Φ ⋙ stackActionQuotientProjection G A =
        (Pseudofunctor.Grothendieck.forget A.action ⋙
          Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))).op ⋙ unopUnop (Over S) ∧
      Nonempty (∀ z, IsInitial (l z)) ∧
      (∀ z, ∃ s : (Φ.obj (op z)).base.base ⟶ ((torsorTotalSpace G).obj (Φ.obj (op z)).base).X,
        s ≫ (Φ.obj (op z)).base.fiber.π = 𝟙 _) ∧
      (∀ z, HEq ((l z).fiber.down.as ≫ (Φ.obj (op z)).base.fiber.π) (𝟙 z.base.base.unop)) ∧
      (∀ z, (Pseudofunctor.Grothendieck.forget A.action).IsHomLift (𝟙 z.base) (i z).hom) ∧
      (∀ {z z' : A.action.Grothendieck} (h : z ⟶ z'),
        ∃ a : l z ⟶ (schemeActionLabelsMap G ((torsorTotalSpace G).map (Φ.map h.op).base)).obj (l z'),
          a.base = eqToHom (base z) ≫ h.base ≫ eqToHom (base z').symm ∧
          ((i z).hom ≫ h ≫ (i z').inv) ≫ (Functor.Fiber.fiberInclusion.map
            (Φ.map h.op).fiber).app (l z') = (Φ.obj (op z)).fiber.val.map a) ∧
      (∀ y k, HEq (b y k).base.base (k.fiber.down.as ≫ y.base.fiber.π)) ∧
      (∀ y k, ∃ e : (schemeActionLabelsMap G ((torsorTotalSpace G).map (b y k).base)).obj
            (l (y.fiber.val.obj k)) = k,
        (Functor.Fiber.fiberInclusion.map (b y k).fiber).app (l (y.fiber.val.obj k)) =
          (i (y.fiber.val.obj k)).hom ≫ eqToHom (congrArg y.fiber.val.obj e.symm)) ∧
      (∀ y {k k' : SchemeActionLabels G ((torsorTotalSpace G).obj y.base)} (a : k ⟶ k'),
        Φ.map (y.fiber.val.map a).op ≫ b y k = b y k') ∧
      (∀ {y y' : StackActionQuotientTotal G A} (m : y ⟶ y')
        (k : SchemeActionLabels G ((torsorTotalSpace G).obj y.base)),
        Φ.map (totalFiberApp G m k).op ≫ b y k ≫ m =
          b y' ((schemeActionLabelsMap G ((torsorTotalSpace G).map m.base)).obj k)) := by
  obtain ⟨Φ, l, i, base, b, proj, ⟨initial⟩, split, sec, vert, lift, hb, spec⟩ :=
    exists_markedChart_witnesses G A hF
  refine ⟨Φ, l, i, base, b, proj, ⟨initial⟩, split, sec, vert, lift, hb, spec, ?_, ?_⟩
  · exact markedChart_evalArrow_nat_label hF Φ l i initial split base lift b spec
  · intro y y' m k
    exact markedChart_evalArrow_nat_morph hF Φ l i initial split base lift b spec m k

end HodgeAtoms.Stack
