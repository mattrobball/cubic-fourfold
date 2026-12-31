module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.StackActionQuotientTotal
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.schemeActionLabelsMap
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdPrecompHelpers
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdPrecompHelpers.api
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.markedChartNaturality
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.markedTriangle

public section

open CategoryTheory Opposite AlgebraicGeometry Limits
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {S : Scheme.{u}} {G : Grp (Over S)}
  {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
  {A : CoherentGroupPresheafAction (yonedaGrp.obj G) F}

set_option quotPrecheck false in
local notation "Labels" x:max => SchemeActionLabels G ((torsorTotalSpace G).obj (x).base)
set_option quotPrecheck false in
local notation "push" m:max => schemeActionLabelsMap G ((torsorTotalSpace G).map (m).base)
set_option quotPrecheck false in
local notation "ev" m:max => (Functor.Fiber.fiberInclusion.map (m).fiber)

/-- The evaluation condition survives postcomposition by a quotient arrow, expressed via
`totalFiberApp` without unfolding the pullback pseudofunctor. -/
theorem totalFiberApp_postcomp
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {x y y' : StackActionQuotientTotal G A} (b : x ⟶ y) (m : y ⟶ y')
    {l : Labels x} {k : Labels y} (el : (push b).obj l = k)
    (i : x.fiber.val.obj l ≅ y.fiber.val.obj k)
    (hb : totalFiberApp G b l = i.hom ≫ eqToHom (congrArg y.fiber.val.obj el.symm)) :
    ∃ e : (push (b ≫ m)).obj l = (push m).obj k,
      totalFiberApp G (b ≫ m) l =
        i.hom ≫ totalFiberApp G m k ≫ eqToHom (congrArg y'.fiber.val.obj e.symm) := by
  subst k
  have he : (push (b ≫ m)).obj l = (push m).obj ((push b).obj l) :=
    (quotientTotal_push_comp b m l).symm
  refine ⟨he, ?_⟩
  rw [eqToHom_refl, Category.comp_id] at hb
  have hcomp := totalFiberApp_comp G b m l
  rw [hb] at hcomp
  exact (eq_comp_eqToHom_of_heq hcomp (congrArg y'.fiber.val.obj he.symm)).trans
    (Category.assoc _ _ _)

section Chart

variable (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
  (Φ : A.action.Grothendieckᵒᵖ ⥤ StackActionQuotientTotal G A)
  (l : ∀ z : A.action.Grothendieck, SchemeActionLabels G ((torsorTotalSpace G).obj (Φ.obj (op z)).base))
  (i : ∀ z, (Φ.obj (op z)).fiber.val.obj (l z) ≅ z)
  (initial : ∀ z, IsInitial (l z))
  (split : ∀ z, ∃ s : (Φ.obj (op z)).base.base ⟶
      ((torsorTotalSpace G).obj (Φ.obj (op z)).base).X,
      s ≫ (Φ.obj (op z)).base.fiber.π = 𝟙 _)
  (base : ∀ z, (l z).base = z.base)
  (lift : ∀ {z z' : A.action.Grothendieck} (h : z ⟶ z'),
    ∃ a : l z ⟶ (schemeActionLabelsMap G ((torsorTotalSpace G).map (Φ.map h.op).base)).obj (l z'),
      a.base = eqToHom (base z) ≫ h.base ≫ eqToHom (base z').symm ∧
      ((i z).hom ≫ h ≫ (i z').inv) ≫ (ev (Φ.map h.op)).app (l z') =
        (Φ.obj (op z)).fiber.val.map a)
  (evalArrow : ∀ (y : StackActionQuotientTotal G A) (k : SchemeActionLabels G ((torsorTotalSpace G).obj y.base)), Φ.obj (op (y.fiber.val.obj k)) ⟶ y)
  (spec : ∀ y k, ∃ e : (schemeActionLabelsMap G ((torsorTotalSpace G).map (evalArrow y k).base)).obj (l (y.fiber.val.obj k)) = k,
    (ev (evalArrow y k)).app (l (y.fiber.val.obj k)) =
      (i (y.fiber.val.obj k)).hom ≫ eqToHom (congrArg y.fiber.val.obj e.symm))

include hF initial split lift spec

/-- Naturality of marked evaluation under an arrow of the quotient, given the verticality
and postcomposition data for its fibre component. -/
theorem markedChart_evalArrow_nat_morph_of_arrow
    {y y' : StackActionQuotientTotal G A} (k : Labels y) (k' : Labels y')
    (bm : Φ.obj (op (y.fiber.val.obj k)) ⟶ y')
    (v : y.fiber.val.obj k ⟶ y'.fiber.val.obj k')
    (hv : ∃ e : (y.fiber.val.obj k).base = (y'.fiber.val.obj k').base, v.base = eqToHom e)
    (ht : ∃ et : (push bm).obj (l (y.fiber.val.obj k)) = k',
      (ev bm).app (l (y.fiber.val.obj k)) =
        (i (y.fiber.val.obj k)).hom ≫ v ≫ eqToHom (congrArg y'.fiber.val.obj et.symm)) :
    Φ.map v.op ≫ bm = evalArrow y' k' := by
  obtain ⟨a, ha, hp⟩ := lift v
  obtain ⟨eu, hb'⟩ := spec y' k'
  obtain ⟨ehv, hveq⟩ := hv
  obtain ⟨et, hteq⟩ := ht
  have hbase : a.base =
      eqToHom (congrArg Grothendieck.base et) ≫ (Grothendieck.Hom.base (𝟙 k')) ≫
        eqToHom (congrArg Grothendieck.base eu).symm := by
    rw [Grothendieck.id_base]
    exact markedBase_vertical (x := (l (y.fiber.val.obj k)).base)
      (y := (l (y'.fiber.val.obj k')).base) (r := k'.base) a.base v.base
      (base (y.fiber.val.obj k)) (base (y'.fiber.val.obj k')) ehv
      (congrArg Grothendieck.base et) (congrArg Grothendieck.base eu) ha hveq
  have hvid : v ≫ y'.fiber.val.map (𝟙 k') = v :=
    (congrArg (v ≫ ·) (y'.fiber.val.map_id k')).trans (Category.comp_id v)
  exact markedChart_triangle hF (Φ.map v.op) bm (evalArrow y' k')
    (initial _) (split _) a (𝟙 k') et eu hbase (i _) (i _) v v hvid hp hteq hb'

/-- Naturality of marked evaluation under arrows of the quotient. -/
theorem markedChart_evalArrow_nat_morph
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {y y' : StackActionQuotientTotal G A} (m : y ⟶ y') (k : Labels y) :
    Φ.map (totalFiberApp G m k).op ≫ evalArrow y k ≫ m = evalArrow y' ((push m).obj k) := by
  obtain ⟨el, hb⟩ := spec y k
  have hb' : totalFiberApp G (evalArrow y k) (l (y.fiber.val.obj k)) =
      (i (y.fiber.val.obj k)).hom ≫ eqToHom (congrArg y.fiber.val.obj el.symm) := by
    rw [totalFiberApp_def]
    exact hb
  obtain ⟨et, hteq⟩ := totalFiberApp_postcomp (evalArrow y k) m el (i _) hb'
  rw [totalFiberApp_def] at hteq
  exact markedChart_evalArrow_nat_morph_of_arrow hF Φ l i initial split base lift evalArrow spec
    k ((push m).obj k) (evalArrow y k ≫ m) (totalFiberApp G m k)
    (totalFiberApp_base_eq G m k) ⟨et, hteq⟩

end Chart

end HodgeAtoms.Stack
