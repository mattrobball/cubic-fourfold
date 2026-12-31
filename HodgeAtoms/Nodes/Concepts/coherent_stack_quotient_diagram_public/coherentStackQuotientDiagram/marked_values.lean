module
public import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_precomp
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_change_group
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.concreteCoconeLift
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.marked_torsor
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.marked_witness
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.marked_evaluation
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.marked_normalized
public section
open CategoryTheory Opposite AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u
set_option cleanup.letToHave false


/-- Compatible chart arrows for every marked presentation suffice for a
natural equivariant map over the test bases preserving the values at corresponding points. -/
theorem markedChart_torsor_evaluation {S : Scheme.{u}} {G H : Grp (Over S)}
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    [IsAffineHom H.X.hom] [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom]
    (ρ : H ⟶ G) (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val) :
    let R := A.restrictGroup (yonedaGrp.map ρ)
    let g := Grothendieck.map (Functor.whiskerRight (yonedaGrp.map ρ)
      (forget₂ GrpCat MonCat ⋙ MonCat.toCat))
    let B : R.action.Grothendieck ⥤ A.action.Grothendieck := grothendieckPrecomp g A.action
    ∀ (P : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
      (F : P.CoGrothendieck ⥤ StackActionQuotientTotal H R)
      (W : P.CoGrothendieck ⥤ StackActionQuotientTotal G A),
    (∀ t, (F.obj t).base.base = (W.obj t).base.base) →
    (∀ (Φ : A.action.Grothendieckᵒᵖ ⥤ StackActionQuotientTotal G A)
    (b : ∀ (y : StackActionQuotientTotal G A)
        (k : SchemeActionLabels G ((torsorTotalSpace G).obj y.base)),
        Φ.obj (op (y.fiber.val.obj k)) ⟶ y)
    (_hproj : Φ ⋙ stackActionQuotientProjection G A =
        (Pseudofunctor.Grothendieck.forget A.action ⋙
          Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))).op ⋙ unopUnop (Over S))
    (_hb_base : ∀ y k, HEq (b y k).base.base (k.fiber.down.as ≫ y.base.fiber.π))
    (_hnat_label : ∀ y {k k' : SchemeActionLabels G ((torsorTotalSpace G).obj y.base)} (a : k ⟶ k'),
        Φ.map (y.fiber.val.map a).op ≫ b y k = b y k')
    (_hnat_morph : ∀ {y y' : StackActionQuotientTotal G A} (m : y ⟶ y')
        (k : SchemeActionLabels G ((torsorTotalSpace G).obj y.base)),
        Φ.map (totalFiberApp G m k).op ≫ b y k ≫ m =
          b y' ((schemeActionLabelsMap G ((torsorTotalSpace G).map m.base)).obj k)),
      HasMarkedChartArrows H (X := X) R P F (stackActionQuotientProjection G A) (B.op ⋙ Φ) W) →
    ∃ φ : ∀ t, ((torsorTotalSpace H).obj (F.obj t).base).X ⟶ ((torsorTotalSpace G).obj (W.obj t).base).X,
      (∀ t, ∃ h : (F.obj t).base.base = (W.obj t).base.base,
        φ t ≫ (W.obj t).base.fiber.π = (F.obj t).base.fiber.π ≫ eqToHom h) ∧
      (∀ t {V : Over S} (g : V ⟶ H.X) (p : V ⟶ ((torsorTotalSpace H).obj (F.obj t).base).X),
        (g • p) ≫ φ t = (g ≫ ρ.hom.hom) • (p ≫ φ t)) ∧
      (∀ {t t' : P.CoGrothendieck} (m : t ⟶ t'),
        ((torsorTotalSpace H).map (F.map m).base).hom ≫ φ t' =
          φ t ≫ ((torsorTotalSpace G).map (W.map m).base).hom) ∧
      ∀ t (V : Over S) (p : V ⟶ ((torsorTotalSpace H).obj (F.obj t).base).X),
        Nonempty (coherentEquivariantMap_at H R ((torsorTotalSpace H).obj (F.obj t).base) V p (F.obj t).fiber ≅
          coherentEquivariantMap_at G A ((torsorTotalSpace G).obj (W.obj t).base) V (p ≫ φ t) (W.obj t).fiber) := by
  intro R g B P F W hw arrows
  obtain ⟨Φ, s, b, proj, hsπ, ht, hi, hb, hl, hm⟩ := markedChart_normalized G A X.property.1
  have ha := arrows Φ b proj hb hl hm
  refine (markedChart_torsor_witness ρ X A Φ (fun z => Functor.congr_obj proj (op z))
    s hsπ ht hi P F W hw ha).elim fun φ h => ⟨φ, h.1, h.2.1, h.2.2.1, ?_⟩
  intro t V p
  let l : SchemeActionLabels H ((torsorTotalSpace H).obj (F.obj t).base) :=
    ⟨(yonedaGrp.obj H).singleObjSection.toFunctor.obj (op V), ⟨⟨p⟩⟩⟩
  let x := (F.obj t).fiber.val.obj l
  let z := B.obj x
  let v := coherentEquivariantMap_at H R ((torsorTotalSpace H).obj (F.obj t).base) V p (F.obj t).fiber
  have e : z.base = (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op V) :=
    congrArg g.obj (Functor.congr_obj (F.obj t).fiber.property l)
  have castObj {C D : Cat.{u,u+1}} (h : C = D) (a : C) :
      HEq ((eqToHom h).toFunctor.obj a) a := by subst h; rfl
  have hv : HEq v z.fiber := castObj _ _
  obtain ⟨y, r, a, j, hj, hφ⟩ := h.2.2.2 t p
  rw [hφ]
  exact markedChart_eval_witness G A V (X.property.1 (op V)) v z e hv y (W.obj t) r a j hj

end HodgeAtoms.Stack
