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
public section
open CategoryTheory Opposite AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u
set_option cleanup.letToHave false

/-- The action on a marked section after restriction uses the image of the group label. -/
theorem markedChart_restrict_sections {S : Scheme.{u}} {G H : Grp (Over S)}
    (ρ : H ⟶ G) (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (Φ : A.action.Grothendieckᵒᵖ ⥤ StackActionQuotientTotal G A)
    (s : ∀ z : A.action.Grothendieck, z.base.base.unop ⟶
      ((torsorTotalSpace G).obj (Φ.obj (op z)).base).X)
    (ht : ∀ {z z' : A.action.Grothendieck} (h : z ⟶ z'),
      (show z'.base.base.unop ⟶ G.X from h.base.fiber) • (h.base.base.unop ≫ s z) =
        s z' ≫ ((torsorTotalSpace G).map (Φ.map h.op).base).hom) :
    let R := A.restrictGroup (yonedaGrp.map ρ)
    let g := Grothendieck.map (Functor.whiskerRight (yonedaGrp.map ρ)
      (forget₂ GrpCat MonCat ⋙ MonCat.toCat))
    let B : R.action.Grothendieck ⥤ A.action.Grothendieck := grothendieckPrecomp g A.action
    ∀ {x y : R.action.Grothendieck} (f : x ⟶ y),
      ((show y.base.base.unop ⟶ H.X from f.base.fiber) ≫ ρ.hom.hom) •
        (f.base.base.unop ≫ s (B.obj x)) =
      s (B.obj y) ≫ ((torsorTotalSpace G).map ((B.op ⋙ Φ).map f.op).base).hom := by
  intro R g B x y f
  -- As in schemeActionPoints_comp_grothendieckMap, the extra transport is the unit.
  have hfib : (show y.base.base.unop ⟶ G.X from (g.map f.base).fiber) =
      (show y.base.base.unop ⟶ H.X from f.base.fiber) ≫ ρ.hom.hom := by
    have heq1 : ∀ (a b : SingleObj ((yonedaGrp.obj G).obj y.base.base)) (e : a = b),
        (eqToHom e : a ⟶ b) = (1 : (yonedaGrp.obj G).obj y.base.base) :=
      fun _ _ e => by subst e; rfl
    have hmap : (g.map f.base).fiber =
        eqToHom (by rfl) ≫
          ((Functor.whiskerRight (yonedaGrp.map ρ)
            (forget₂ GrpCat MonCat ⋙ MonCat.toCat)).app y.base.base).toFunctor.map f.base.fiber :=
      Grothendieck.map_map_fiber _ f.base
    have hfib0 : (g.map f.base).fiber =
        ((yonedaGrp.map ρ).app y.base.base).hom f.base.fiber * (1 : (yonedaGrp.obj G).obj y.base.base) := by
      rw [hmap, SingleObj.comp_as_mul, heq1]
      rfl
    rw [mul_one, yonedaGrp_map_app] at hfib0
    exact hfib0
  rw [← hfib]
  exact ht (B.map f)

end HodgeAtoms.Stack
