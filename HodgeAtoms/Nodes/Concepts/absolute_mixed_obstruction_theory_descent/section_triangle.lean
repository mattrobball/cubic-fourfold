module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.pointed_quotient_evaluation_functor
public import HodgeAtoms.Nodes.Concepts.torsor_total_projection
public import HodgeAtoms.Nodes.«def».stack_layer.pointed_torsor_family_evaluation
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdPrecompHelpers.api

public section
open CategoryTheory Opposite AlgebraicGeometry
open scoped Bicategory MonObj
namespace HodgeAtoms.Stack
universe u v w

attribute [local irreducible] pointedQuotientEvaluationFunctor pointedQuotientEvaluationRestriction

/-- The canonical restriction of a pointed evaluation gives the label triangle on each arrow. -/
theorem pointedSection_labelTriangle {S : Scheme.{u}} (G : Grp (Over S))
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u,u+1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    {D : Type v} [Category.{w} D] (Y : D ⥤ StackActionQuotientTotal G A) :
    let H := quotientSlice G.X (Over.mk (𝟙 S))
    let R := Y ⋙ Pseudofunctor.CoGrothendieck.forget _
    let B := R ⋙ Pseudofunctor.CoGrothendieck.forget H
    let E := R ⋙ torsorTotalSpace G ⋙ Mod.forget (D := Over S) G.X
    ∀ s : B ⟶ E,
    let e := pointedQuotientEvaluationFunctor G A hF Y s
    let l : ∀ x, SchemeActionLabels G ((torsorTotalSpace G).obj (Y.obj x).base) :=
      fun x => unitLabel (s.app x)
    let i : ∀ x, (Y.obj x).fiber.val.obj (l x) ≅ e.val.obj (op x) :=
      fun x => eqToIso (e.property.2.1 x).symm
    ∀ {x y : D} (f : x ⟶ y), ∃ m : l y ⟶
        (schemeActionLabelsMap G ((torsorTotalSpace G).map (Y.map f).base)).obj (l x),
      ((i y).hom ≫ e.val.map f.op ≫ (i x).inv) ≫ totalFiberApp G (Y.map f) (l x) =
        (Y.obj y).fiber.val.map m := by
  intro H R B E s e l i x y f
  let r := pointedQuotientEvaluationRestriction G A hF (Y.map f) (B.map f) (s.app x)
    (s.app y) (s.naturality f)
  have hr : r.val = (i y).hom ≫ e.val.map f.op ≫ (i x).inv :=
    (conj_eqToHom_iff_heq r.val (e.val.map f.op) (e.property.2.1 y).symm
      (e.property.2.1 x).symm).mpr (e.property.2.2 f).symm
  refine ⟨(schemeActionSectionRestrictionArrow G ((torsorTotalSpace G).map (Y.map f).base)
    (B.map f) (s.app x) (s.app y) (s.naturality f)).val, ?_⟩
  rw [← hr, totalFiberApp_def]
  exact r.property.1
end HodgeAtoms.Stack
