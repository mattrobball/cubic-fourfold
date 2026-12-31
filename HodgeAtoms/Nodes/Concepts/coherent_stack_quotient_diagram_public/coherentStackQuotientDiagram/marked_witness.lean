module
public import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_precomp
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_change_group
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.concreteCoconeLift
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.marked_torsor
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.marked_group
public section
open CategoryTheory Opposite AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u
set_option cleanup.letToHave false


/-- Change of group produces a natural map of torsors given at each point by
transport of a marked section of the chart of its value. -/
theorem markedChart_torsor_witness {S : Scheme.{u}} {G H : Grp (Over S)}
    [IsAffineHom H.X.hom] [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom]
    (ρ : H ⟶ G) (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (Φ : A.action.Grothendieckᵒᵖ ⥤ StackActionQuotientTotal G A)
    (proj : ∀ z, (Φ.obj (op z)).base.base = z.base.base.unop)
    (s : ∀ z : A.action.Grothendieck, z.base.base.unop ⟶
      ((torsorTotalSpace G).obj (Φ.obj (op z)).base).X)
    (hsπ : ∀ z, HEq (s z ≫ (Φ.obj (op z)).base.fiber.π) (𝟙 z.base.base.unop))
    (ht : ∀ {z z' : A.action.Grothendieck} (h : z ⟶ z'),
      (show z'.base.base.unop ⟶ G.X from h.base.fiber) • (h.base.base.unop ≫ s z) =
        s z' ≫ ((torsorTotalSpace G).map (Φ.map h.op).base).hom)
    (hi : ∀ z, ∃ i : (Φ.obj (op z)).fiber.val.obj ⟨z.base, ⟨⟨s z⟩⟩⟩ ≅ z,
      (Pseudofunctor.Grothendieck.forget A.action).IsHomLift (𝟙 z.base) i.hom) :
    let R := A.restrictGroup (yonedaGrp.map ρ)
    let g := Grothendieck.map (Functor.whiskerRight (yonedaGrp.map ρ)
      (forget₂ GrpCat MonCat ⋙ MonCat.toCat))
    let B : R.action.Grothendieck ⥤ A.action.Grothendieck := grothendieckPrecomp g A.action
    ∀ (P : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
      (F : P.CoGrothendieck ⥤ StackActionQuotientTotal H R)
      (W : P.CoGrothendieck ⥤ StackActionQuotientTotal G A),
    (∀ t, (F.obj t).base.base = (W.obj t).base.base) →
    HasMarkedChartArrows H (X := X) R P F (stackActionQuotientProjection G A) (B.op ⋙ Φ) W →
    ∃ φ : ∀ t, ((torsorTotalSpace H).obj (F.obj t).base).X ⟶ ((torsorTotalSpace G).obj (W.obj t).base).X,
      (∀ t, ∃ h : (F.obj t).base.base = (W.obj t).base.base,
        φ t ≫ (W.obj t).base.fiber.π = (F.obj t).base.fiber.π ≫ eqToHom h) ∧
      (∀ t {V : Over S} (g : V ⟶ H.X) (p : V ⟶ ((torsorTotalSpace H).obj (F.obj t).base).X),
        (g • p) ≫ φ t = (g ≫ ρ.hom.hom) • (p ≫ φ t)) ∧
      (∀ {t t' : P.CoGrothendieck} (m : t ⟶ t'),
        ((torsorTotalSpace H).map (F.map m).base).hom ≫ φ t' =
          φ t ≫ ((torsorTotalSpace G).map (W.map m).base).hom) ∧
      ∀ t {V : Over S} (p : V ⟶ ((torsorTotalSpace H).obj (F.obj t).base).X),
        let l : SchemeActionLabels H ((torsorTotalSpace H).obj (F.obj t).base) :=
          ⟨(yonedaGrp.obj H).singleObjSection.toFunctor.obj (op V), ⟨⟨p⟩⟩⟩
        let x := (F.obj t).fiber.val.obj l
        let z := B.obj x
        ∃ (y : StackActionQuotientTotal G A) (s : z.base.base.unop ⟶ ((torsorTotalSpace G).obj y.base).X)
          (b : y ⟶ W.obj t) (i : y.fiber.val.obj ⟨z.base, ⟨⟨s⟩⟩⟩ ≅ z),
          (Pseudofunctor.Grothendieck.forget A.action).IsHomLift (𝟙 z.base) i.hom ∧
          p ≫ φ t = eqToHom (congrArg (fun j : Grothendieck (deloopedPresheaf (yonedaGrp.obj H)) => j.base.unop)
            (Functor.congr_obj (F.obj t).fiber.property l).symm) ≫ s ≫ ((torsorTotalSpace G).map b.base).hom := by
  intro R g B P F W hw ha
  refine (markedChart_torsor_map ρ X R A P F W hw (B.op ⋙ Φ)
    (fun x => proj (B.obj x)) (fun x => s (B.obj x))
    (fun x => hsπ (B.obj x)) (markedChart_restrict_sections ρ X A Φ s ht) ha).elim fun φ h =>
      ⟨φ, fun t => ⟨hw t, h.1 t⟩, h.2.1, h.2.2.1, ?_⟩
  intro t V p k x z
  exact (h.2.2.2 t p).elim fun a ha =>
    (hi z).elim fun i hv => ⟨Φ.obj (op z), s z, a, i, hv, ha⟩

end HodgeAtoms.Stack
