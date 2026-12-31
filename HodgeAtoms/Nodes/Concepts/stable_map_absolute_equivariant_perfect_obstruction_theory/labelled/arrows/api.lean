module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.labelled.evaluation
public import HodgeAtoms.Nodes.Concepts.pointed_quotient_evaluation_restriction
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.labelled.lift.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.labelled.sections
public import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_cancel
import all HodgeAtoms.Nodes.«def».stack_layer.grothendieck_section_functor

public section
open CategoryTheory Opposite AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj
namespace HodgeAtoms
universe u
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Evaluation at independently chosen torsor sections gives a labelled
diagram over the original tests. The arrow label records the inverse
change of section, and compatible arrows recover pointed restriction. -/
theorem labelledSectionArrows {S : Scheme.{u}} (G : Grp (Over S))
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u,u+1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    {D : Type*} [Category* D] (W : D ⥤ StackActionQuotientTotal G A)
    (s : ∀ d, (W.obj d).base.base ⟶ ((torsorTotalSpace G).obj (W.obj d).base).X)
    (hs : ∀ d, s d ≫ (W.obj d).base.fiber.π = 𝟙 _) :
    letI : ∀ b, IsGroupoid (A.action.obj b) := fun b => action_fiber_isGroupoid A hF b.as
    let L := grothSectionFunctor A.action (unopUnop _)
    ∃ ξ : ∀ d, A.action.obj ⟨(unitLabel (s d)).base⟩,
      let X (d : D) : LabelledTotal A.action := ⟨op (unitLabel (s d)).base, ξ d⟩
      ∃ (e : ∀ d, L.obj (op (X d)) = (W.obj d).fiber.val.obj (unitLabel (s d)))
      (c : ∀ {x y : D}, (x ⟶ y) → (X x ⟶ X y)),
      (∀ x, c (𝟙 x) = 𝟙 _) ∧
      (∀ {x y z} (f : x ⟶ y) (g : y ⟶ z), c (f ≫ g) = c f ≫ c g) ∧
      ∀ {a b : D} (f : a ⟶ b),
        let m := W.map f
        let u := (torsorTotalSpace G).map m.base
        ∃ k : (W.obj a).base.base ⟶ G.X,
          k • (s a ≫ u.hom) = m.base.base ≫ s b ∧
          (c f).base.unop =
            (show (unitLabel (s b)).base ⟶ (unitLabel (s a)).base from
              ⟨m.base.base.op, (show (W.obj a).base.base ⟶ G.X from k⁻¹)⟩) ∧
          ∀ h : m.base.base ≫ s b = s a ≫ u.hom,
            L.map (c f).op ≫ eqToHom (e a) = eqToHom (e b) ≫
              (pointedQuotientEvaluationRestriction G A hF m m.base.base (s a) (s b) h).val := by
  intro L
  have : ∀ b, IsGroupoid (A.action.obj b) := fun b => action_fiber_isGroupoid A hF b.as
  obtain ⟨T, d, ht⟩ := labelledEvaluationAtSections G A hF W s hs
  have rep (x : D) : ∃ ξ : A.action.obj ⟨(unitLabel (s x)).base⟩,
      L.obj (op ⟨op (unitLabel (s x)).base, ξ⟩) = T.obj (op x) := by
    have r : (T.obj (op x)).base = (unitLabel (s x)).base :=
      (congrArg (fun t => t.base) (d x)).trans (Functor.congr_obj (W.obj x).fiber.property _)
    generalize (unitLabel (s x)).base = b at r ⊢
    subst b
    exact ⟨(T.obj (op x)).fiber, rfl⟩
  choose ξ e using rep
  let X (x : D) : LabelledTotal A.action := ⟨op (unitLabel (s x)).base, ξ x⟩
  obtain ⟨c, hi, hc, h⟩ := liftLabelledDiagram A.action T X e
  refine ⟨ξ, fun x => (e x).trans (d x), c, hi, hc, ?_⟩
  intro a b f m u
  obtain ⟨k, hk, hl, hu⟩ := ht f
  have he : L.map (c f).op ≫ eqToHom (e a) = eqToHom (e b) ≫ T.map f.op :=
    (h f (c f)).mp rfl
  refine ⟨k, hk, ?_, ?_⟩
  · let P := Pseudofunctor.Grothendieck.forget A.action
    let l : (unitLabel (s b)).base ⟶ (unitLabel (s a)).base :=
      ⟨m.base.base.op, (show (W.obj a).base.base ⟶ G.X from k⁻¹)⟩
    have : P.IsHomLift l (T.map f.op) := hl
    have he' : L.map (c f).op = eqToHom (e b) ≫ T.map f.op ≫ eqToHom (e a).symm := by
      rw [← Category.assoc, ← he, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    change P.map (L.map (c f).op) = l
    rw [he', P.map_comp, P.map_comp, eqToHom_map, eqToHom_map, IsHomLift.fac' P l (T.map f.op)]
    simp only [Category.assoc, eqToHom_trans]
    erw [eqToHom_refl, Category.comp_id, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
  · intro w
    rw [← eqToHom_trans (e a) (d a), ← eqToHom_trans (e b) (d b),
      ← Category.assoc, he, Category.assoc, hu w, Category.assoc]

end HodgeAtoms
