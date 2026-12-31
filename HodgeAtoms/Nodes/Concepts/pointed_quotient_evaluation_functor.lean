module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_pointed_quotient_section_evaluation
public import HodgeAtoms.Nodes.Concepts.pointed_quotient_evaluation_restriction_identity
public import HodgeAtoms.Nodes.Concepts.pointed_quotient_evaluation_restriction_composition

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v w

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

attribute [local irreducible] pointedQuotientEvaluationRestriction

/-- Evaluate a diagram of equivariant maps at a natural family of points
of their torsors. Restrictions make this a functor over exactly the given
base-test functor with unit group labels. -/
@[blueprint "pointed_quotient_evaluation_functor"]
def pointedQuotientEvaluationFunctor {S : Scheme.{u}} (G : Grp (Over S))
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u,u+1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    {D : Type v} [Category.{w} D] (W : D ⥤ StackActionQuotientTotal G A) :
    let H := quotientSlice G.X (Over.mk (𝟙 S))
    let R := W ⋙ Pseudofunctor.CoGrothendieck.forget _
    let B := R ⋙ Pseudofunctor.CoGrothendieck.forget H
    let E := R ⋙ torsorTotalSpace G ⋙ Mod.forget (D := Over S) G.X
    ∀ s : B ⟶ E, {e : Dᵒᵖ ⥤ A.action.Grothendieck //
      IsPointedQuotientSectionEvaluation G A hF W s e} := by
  intro H R B E s
  let labels := (yonedaGrp.obj G).singleObjSection.toFunctor
  let point (x : D) : SchemeActionLabels G ((torsorTotalSpace G).obj (W.obj x).base) :=
    ⟨labels.obj (op (B.obj x)), ⟨⟨s.app x⟩⟩⟩
  let ev (x : D) := (W.obj x).fiber.val.obj (point x)
  let arrow {x y : D} (f : x ⟶ y) : ev y ⟶ ev x :=
    (pointedQuotientEvaluationRestriction G A hF (W.map f) (B.map f) (s.app x) (s.app y)
      (s.naturality f)).val
  have unit (x : D) {m : W.obj x ⟶ W.obj x} {b : B.obj x ⟶ B.obj x}
      (hu : m = 𝟙 _) (hb : b = 𝟙 _)
      (hs : b ≫ s.app x = s.app x ≫ ((torsorTotalSpace G).map m.base).hom) :
      (pointedQuotientEvaluationRestriction G A hF m b (s.app x) (s.app x) hs).val = 𝟙 (ev x) := by
    subst m b
    exact pointedQuotientEvaluationRestrictionIdentity G A hF (W.obj x) (s.app x)
  have paste {x y z : D} (f : x ⟶ y) (g : y ⟶ z) {m : W.obj x ⟶ W.obj z} {b : B.obj x ⟶ B.obj z}
      (hu : m = W.map f ≫ W.map g) (hb : b = B.map f ≫ B.map g)
      (hs : b ≫ s.app z = s.app x ≫ ((torsorTotalSpace G).map m.base).hom) :
      (pointedQuotientEvaluationRestriction G A hF m b (s.app x) (s.app z) hs).val = arrow g ≫ arrow f := by
    subst m b
    exact (pointedQuotientEvaluationRestrictionComposition G A hF (W.map f) (W.map g)
      (B.map f) (B.map g) (s.app x) (s.app y) (s.app z) (s.naturality f) (s.naturality g)).symm
  let e : Dᵒᵖ ⥤ A.action.Grothendieck :=
    { obj := fun x => ev x.unop
      map := fun f => arrow f.unop
      map_id := fun x => unit x.unop (W.map_id _) (B.map_id _) (s.naturality _)
      map_comp := fun f g => paste g.unop f.unop (W.map_comp _ _) (B.map_comp _ _) (s.naturality _) }
  refine ⟨e, ?_, fun _ => rfl, fun _ => HEq.rfl⟩
  refine CategoryTheory.Functor.ext (fun (x : Dᵒᵖ) => Functor.congr_obj (W.obj x.unop).fiber.property (point x.unop)) ?_
  intro x y f
  exact (pointedQuotientEvaluationRestriction G A hF (W.map f.unop) (B.map f.unop)
    (s.app y.unop) (s.app x.unop) (s.naturality f.unop)).property.2.1

end HodgeAtoms.Stack
