module
public import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_precomp
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_change_group
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.concreteCoconeLift
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.marked_torsor
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.marked_sections.api
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.marked_restrict
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.markedChartEvaluation
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.marked_change
public section
open CategoryTheory Opposite AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u
set_option cleanup.letToHave false

/-- Marked evaluation data expressed by sections on the actual bases of the labels. -/
theorem markedChart_normalized {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩)) :
    ∃ (Φ : A.action.Grothendieckᵒᵖ ⥤ StackActionQuotientTotal G A)
      (s : ∀ z : A.action.Grothendieck, z.base.base.unop ⟶
        ((torsorTotalSpace G).obj (Φ.obj (op z)).base).X)
      (b : ∀ (y : StackActionQuotientTotal G A)
        (k : SchemeActionLabels G ((torsorTotalSpace G).obj y.base)),
        Φ.obj (op (y.fiber.val.obj k)) ⟶ y),
      Φ ⋙ stackActionQuotientProjection G A =
        (Pseudofunctor.Grothendieck.forget A.action ⋙
          Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))).op ⋙ unopUnop (Over S) ∧
      (∀ z, HEq (s z ≫ (Φ.obj (op z)).base.fiber.π) (𝟙 z.base.base.unop)) ∧
      (∀ {z z' : A.action.Grothendieck} (h : z ⟶ z'),
        (show z'.base.base.unop ⟶ G.X from h.base.fiber) • (h.base.base.unop ≫ s z) =
          s z' ≫ ((torsorTotalSpace G).map (Φ.map h.op).base).hom) ∧
      (∀ z, ∃ i : (Φ.obj (op z)).fiber.val.obj ⟨z.base, ⟨⟨s z⟩⟩⟩ ≅ z,
        (Pseudofunctor.Grothendieck.forget A.action).IsHomLift (𝟙 z.base) i.hom) ∧
      (∀ y k, HEq (b y k).base.base (k.fiber.down.as ≫ y.base.fiber.π)) ∧
      (∀ y {k k' : SchemeActionLabels G ((torsorTotalSpace G).obj y.base)} (a : k ⟶ k'),
        Φ.map (y.fiber.val.map a).op ≫ b y k = b y k') ∧
      (∀ {y y' : StackActionQuotientTotal G A} (m : y ⟶ y')
        (k : SchemeActionLabels G ((torsorTotalSpace G).obj y.base)),
        Φ.map (totalFiberApp G m k).op ≫ b y k ≫ m =
          b y' ((schemeActionLabelsMap G ((torsorTotalSpace G).map m.base)).obj k)) := by
  obtain ⟨Φ, l, i, base, b, proj, _, _, sec, vert, lift, hb, _, hl, hm⟩ :=
    exists_stackActionQuotient_markedChart_eval G A hF
  obtain ⟨s, hs, hsπ, ht⟩ := markedChart_sections G A Φ l base sec (by
    intro z z' f
    obtain ⟨a, ha, _⟩ := lift f
    exact ⟨a, ha⟩)
  refine ⟨Φ, s, b, proj, hsπ, ht, ?_, hb, hl, hm⟩
  intro z
  let C := fun k => ∃ i : (Φ.obj (op z)).fiber.val.obj k ≅ z,
    (Pseudofunctor.Grothendieck.forget A.action).IsHomLift (𝟙 z.base) i.hom
  exact (congrArg C (hs z)).mp ⟨i z, vert z⟩

end HodgeAtoms.Stack
