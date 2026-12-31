module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdPostPred
import all HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdPostPred
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.commonChart
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.markedRecovery
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.markedChartEvaluation
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdPrecompHelpers
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdPrecompHelpers.api
import HodgeAtoms.Nodes.«def».stack_layer.equivariant_unit_functor

public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.concreteCoconeLift
import all HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.concreteCoconeLift
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdPostPred.api
import all HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.unitCartesianReverse
public import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_precomp
public section
open CategoryTheory AlgebraicGeometry Opposite
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Read evaluation in a chart as arrows from the chart, naturally in labels and tests. -/
theorem evalPostPred_chart {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {X Z : FppfSliceStack S} (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (P : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (F : P.CoGrothendieck ⥤ StackActionQuotientTotal G A)
    (hF : ∀ t, (F.obj t).base.base = t.base)
    (c : A.action ⟶ (trivialCoherentAction (yonedaGrp.obj G) Z.val).action)
    (d : P ⟶ Z.val)
    (h : evalPostPred G P F hF c d)
    (J : A.action.Grothendieckᵒᵖ ⥤ Z.val.CoGrothendieck)
    (hJ : J.rightOp ⋙ coGrothendieckReverseFunctor Z.val Z.property.1 =
        Pseudofunctor.Grothendieck.map c ⋙ grothendieckPrecomp
          (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))) Z.val) :
    let D := Pseudofunctor.CoGrothendieck.map d
    let L := fun t => SchemeActionLabels G ((torsorTotalSpace G).obj (F.obj t).base)
    ∃ b : ∀ (t : P.CoGrothendieck) (l : L t),
        J.obj (op ((F.obj t).fiber.val.obj l)) ⟶ D.obj t,
      (∀ t l, HEq (b t l).base (l.fiber.down.as ≫ (F.obj t).base.fiber.π ≫ eqToHom (hF t))) ∧
      (∀ t {l l' : L t} (a : l ⟶ l'),
        J.map ((F.obj t).fiber.val.map a).op ≫ b t l = b t l') ∧
      ∀ {t t' : P.CoGrothendieck} (m : t ⟶ t') (l : L t),
        J.map (totalFiberApp G (F.map m) l).op ≫ b t l ≫ D.map m =
          b t' ((schemeActionLabelsMap G ((torsorTotalSpace G).map (F.map m).base)).obj l) := by
  intro D L
  let hZ := Z.property.1
  let V (t) := (⟨op (D.obj t).base, (D.obj t).fiber⟩ : Z.val.Grothendieck)
  let pred (K : A.action.Grothendieck ⥤ Z.val.Grothendieck) :=
    ∃ χ : ∀ t (l : L t), V t ⟶ K.obj ((F.obj t).fiber.val.obj l),
      (∀ t l, HEq (χ t l).base (l.fiber.down.as ≫ (F.obj t).base.fiber.π ≫ eqToHom (hF t)).op) ∧
      (∀ t {l l' : L t} (a : l ⟶ l'), χ t l ≫ K.map ((F.obj t).fiber.val.map a) = χ t l') ∧
      ∀ {t t' : P.CoGrothendieck} (m : t ⟶ t') (l : L t),
        coGrothRev hZ (D.map m) ≫ χ t l ≫ K.map (totalFiberApp G (F.map m) l) =
          χ t' ((schemeActionLabelsMap G ((torsorTotalSpace G).map (F.map m).base)).obj l)
  have hv : pred (J.rightOp ⋙ coGrothendieckReverseFunctor Z.val hZ) := by
    rw [show J.rightOp ⋙ coGrothendieckReverseFunctor Z.val hZ = _ from hJ]
    obtain ⟨χ, hb, hl, hm⟩ := h
    refine ⟨χ, hb, hl, ?_⟩
    intro t t' m l
    rw [totalFiberApp_def]
    exact hm m l
  obtain ⟨χ, hb, hl, hm⟩ := hv
  let b (t) (l : L t) : J.obj (op ((F.obj t).fiber.val.obj l)) ⟶ D.obj t :=
    coGrothOfRev hZ (χ t l)
  have rev (t) (l : L t) : coGrothRev hZ (b t l) = χ t l := coGrothRev_ofRev hZ _
  refine ⟨b, ?_, ?_, ?_⟩
  · intro t l
    have un {a b b' : (Over S)ᵒᵖ} (f : a ⟶ b) (g : a ⟶ b') (h : HEq f g)
        (e : b = b') : HEq f.unop g.unop := by
      subst b'
      rw [eq_of_heq h]
    have h₀ := congrArg Pseudofunctor.Grothendieck.base
      (Functor.congr_obj hJ ((F.obj t).fiber.val.obj l))
    have h₁ := congrArg (fun x => x.base) (Functor.congr_obj (F.obj t).fiber.property l)
    exact un _ _ (hb t l) (h₀.trans h₁)
  · intro t l l' a
    apply coGrothRev_injective hZ
    rw [coGrothRev_comp, rev, rev]
    exact hl t a
  · intro t t' m l
    apply coGrothRev_injective hZ
    rw [coGrothRev_comp, coGrothRev_comp, rev, rev, Category.assoc]
    exact hm m l

end HodgeAtoms.Stack
