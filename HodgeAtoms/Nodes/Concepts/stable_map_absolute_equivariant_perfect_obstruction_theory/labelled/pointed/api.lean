module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.labelled.pointcurve
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.labelled.pointcurve
public import HodgeAtoms.Nodes.Concepts.pointed_quotient_evaluation_functor
public import HodgeAtoms.Nodes.«def».stack_layer.labelled_torsor_evaluation.api

public section
open CategoryTheory Opposite AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj
namespace HodgeAtoms
universe u
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
attribute [local irreducible] pointedQuotientEvaluationFunctor pointedQuotientEvaluationRestriction

/-- On a diagram with natural sections the compatible-arrow equation
identifies the labelled points with the actual pointed evaluation. -/
theorem unitLabelledPointRecovery_pointed {S : Scheme.{u}} (G : Grp (Over S))
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u,u+1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    {D : Type*} [Category* D] (W : D ⥤ StackActionQuotientTotal G A) :
    let R := W ⋙ Pseudofunctor.CoGrothendieck.forget _
    let B := R ⋙ Pseudofunctor.CoGrothendieck.forget _
    let U := R ⋙ torsorTotalSpace G ⋙ Mod.forget (D := Over S) G.X
    letI : ∀ b, IsGroupoid (A.action.obj b) := fun b => action_fiber_isGroupoid A hF b.as
    let L := grothSectionFunctor A.action (unopUnop _)
    ∀ (s : B ⟶ U) (m : ∀ x, F.obj ⟨op (B.obj x)⟩)
      (m' : ∀ x, A.action.obj ⟨(unitLabel (s.app x)).base⟩),
      let X (x : D) : F.CoGrothendieck := ⟨B.obj x, m x⟩
      let Z (x : D) : LabelledTotal A.action := ⟨op (unitLabel (s.app x)).base, m' x⟩
      ∀ (Q : ∀ x y, (X x ⟶ X y) → (Z x ⟶ Z y) → Prop)
        (_q : unitLabelledPointRecovery (yonedaGrp.obj G) A B m m' Q)
        (e : ∀ d, L.obj (op (Z d)) = (W.obj d).fiber.val.obj (unitLabel (s.app d)))
        (c : ∀ {x y : D}, (x ⟶ y) → (Z x ⟶ Z y))
        (_hi : ∀ x, c (𝟙 x) = 𝟙 _)
        (_hc : ∀ {x y z} (f : x ⟶ y) (g : y ⟶ z), c (f ≫ g) = c f ≫ c g)
        (_he : ∀ {a b : D} (f : a ⟶ b),
          L.map (c f).op ≫ eqToHom (e a) = eqToHom (e b) ≫
            (pointedQuotientEvaluationRestriction G A hF (W.map f) (B.map f)
              (s.app a) (s.app b) (s.naturality f)).val),
      let E := pointedQuotientEvaluationFunctor G A hF W s
      let V := coherentActionUnitLabelledDiagram A hF B E.val E.property.1
      ∃ i : ∀ x, V.val.obj x ≅ X x,
        (∀ x, (i x).hom.base = eqToHom (Functor.congr_obj V.property x)) ∧
        ∀ {x y} (f : x ⟶ y), Q x y ((i x).inv ≫ V.val.map f ≫ (i y).hom) (c f) := by
  intro R B U L s m m' X Z Q q e c hi hc he E V
  let h := E.property.2.1
  unfold unitLabelledPointRecovery at q
  refine q (fun b => action_fiber_isGroupoid A hF b.as) E.val E.property.1 hF c hi hc
    (fun x => (e x).trans (h x).symm) ?_
  intro a b f
  have aux {x y x' y' : A.action.Grothendieck}
      (p : x = x') (r : y = y') (u : x ⟶ y) (v : x' ⟶ y') (w : HEq u v) :
      v ≫ eqToHom r.symm = eqToHom p.symm ≫ u := by
    subst p r
    simp [eq_of_heq w]
  have t := aux (h b) (h a) (E.val.map f.op) _ (E.property.2.2 f)
  rw [← eqToHom_trans (e a) (h a).symm, ← eqToHom_trans (e b) (h b).symm, ← Category.assoc, he,
    Category.assoc, t, Category.assoc]

end HodgeAtoms
