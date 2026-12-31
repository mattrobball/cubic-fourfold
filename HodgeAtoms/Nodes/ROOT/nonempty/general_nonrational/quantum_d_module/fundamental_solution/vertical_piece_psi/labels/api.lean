module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.labelled.evaluation
public import HodgeAtoms.Nodes.Concepts.pointed_quotient_evaluation_restriction
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.labelled.lift.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.labelled.sections
public import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_cancel
import all HodgeAtoms.Nodes.«def».stack_layer.grothendieck_section_functor

import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.target.labels
public section
open CategoryTheory Opposite AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj
namespace HodgeAtoms
universe u
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Evaluation at the chosen sections retains the commuting square with the
transition label on every arrow, including those that change section. -/
theorem verticalSectionEvaluation {S : Scheme.{u}} (G : Grp (Over S))
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u,u+1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    {D : Type*} [Category* D] (W : D ⥤ StackActionQuotientTotal G A)
    (s : ∀ d, (W.obj d).base.base ⟶ ((torsorTotalSpace G).obj (W.obj d).base).X)
    (hs : ∀ d, s d ≫ (W.obj d).base.fiber.π = 𝟙 _) :
    ∃ (T : Dᵒᵖ ⥤ A.action.Grothendieck)
      (e : ∀ d, T.obj (op d) = (W.obj d).fiber.val.obj (unitLabel (s d))),
      ∀ {a b : D} (f : a ⟶ b),
        let m := W.map f
        let u := (torsorTotalSpace G).map m.base
        ∃ k : (W.obj a).base.base ⟶ G.X,
          k • (s a ≫ u.hom) = m.base.base ≫ s b ∧
          (Pseudofunctor.Grothendieck.forget A.action).IsHomLift
            (show (unitLabel (s b)).base ⟶ (unitLabel (s a)).base from
              ⟨m.base.base.op, (show (W.obj a).base.base ⟶ G.X from k⁻¹)⟩) (T.map f.op) ∧
          (∃ δ : unitLabel (s b) ⟶ (schemeActionLabelsMap G u).obj (unitLabel (s a)),
            T.map f.op ≫ eqToHom (e a) ≫ (Functor.Fiber.fiberInclusion.map m.fiber).app
              (unitLabel (s a)) = eqToHom (e b) ≫ (W.obj b).fiber.val.map δ) ∧
          ∀ h : m.base.base ≫ s b = s a ≫ u.hom,
            T.map f.op ≫ eqToHom (e a) = eqToHom (e b) ≫
              (pointedQuotientEvaluationRestriction G A hF m m.base.base (s a) (s b) h).val := by
  let R := W ⋙ Pseudofunctor.CoGrothendieck.forget _
  obtain ⟨k, hk, hunit, _⟩ := torsorSectionArrowLabels G R s hs
  have lab (a b : D) (f : a ⟶ b) :=
    sectionChangeLabel G ((torsorTotalSpace G).map (W.map f).base)
      (W.map f).base.base (s a) (s b) (k f) (hk f).1
  choose δ hδ using lab
  obtain ⟨T, e, ht⟩ := labelledEvaluationFunctor G A hF W s hs (fun f => δ _ _ f)
  refine ⟨T, e, ?_⟩
  intro a b f m u
  refine ⟨k f, (hk f).1, ?_, ⟨δ a b f, (ht f).2⟩, ?_⟩
  · have hl := (ht f).1
    rw [hδ] at hl
    exact hl
  intro h
  let r := pointedQuotientEvaluationRestriction G A hF m m.base.base (s a) (s b) h
  let l := unitLabel (s a)
  let Q := (torsorTotalSpace G).obj (W.obj a).base
  have : IsGroupoid (CoherentEquivariantMaps G A Q) := coherentEquivariantMapFibreGroupoid G A hF Q
  let incl : CoherentEquivariantMaps G A Q ⥤ _ := Functor.Fiber.fiberInclusion
  let j := (incl.mapIso (asIso m.fiber)).app l
  have eq : δ a b f = (schemeActionSectionRestrictionArrow G u m.base.base (s a) (s b) h).val := by
    apply (schemeActionSectionRestrictionArrow G u m.base.base (s a) (s b) h).property.2
    rw [hδ, show k f = 1 from hunit f h.symm, inv_one]
  apply (cancel_mono j.hom).mp
  have hh := (ht f).2
  rw [eq] at hh
  exact (Category.assoc _ _ _).trans (hh.trans
    ((congrArg (eqToHom (e b) ≫ ·) r.property.1.symm).trans (Category.assoc _ _ _).symm))

/-- Evaluation at independently chosen torsor sections gives a labelled
diagram over the original tests. The arrow label records the inverse
change of section, and compatible arrows recover pointed restriction. -/
theorem verticalLabelledArrows {S : Scheme.{u}} (G : Grp (Over S))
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
          (∃ δ : unitLabel (s b) ⟶ (schemeActionLabelsMap G u).obj (unitLabel (s a)),
            L.map (c f).op ≫ eqToHom (e a) ≫ (Functor.Fiber.fiberInclusion.map m.fiber).app
              (unitLabel (s a)) = eqToHom (e b) ≫ (W.obj b).fiber.val.map δ) ∧
          ∀ h : m.base.base ≫ s b = s a ≫ u.hom,
            L.map (c f).op ≫ eqToHom (e a) = eqToHom (e b) ≫
              (pointedQuotientEvaluationRestriction G A hF m m.base.base (s a) (s b) h).val := by
  intro L
  have : ∀ b, IsGroupoid (A.action.obj b) := fun b => action_fiber_isGroupoid A hF b.as
  obtain ⟨T, d, ht⟩ := verticalSectionEvaluation G A hF W s hs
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
  obtain ⟨k, hk, hl, ⟨δ, hδ⟩, hu⟩ := ht f
  have he : L.map (c f).op ≫ eqToHom (e a) = eqToHom (e b) ≫ T.map f.op :=
    (h f (c f)).mp rfl
  refine ⟨k, hk, ?_, ⟨δ, ?_⟩, ?_⟩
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
  · rw [← eqToHom_trans (e a) (d a), ← eqToHom_trans (e b) (d b), ← Category.assoc,
      ← Category.assoc, he, Category.assoc, Category.assoc, hδ, Category.assoc]
  · intro w
    rw [← eqToHom_trans (e a) (d a), ← eqToHom_trans (e b) (d b),
      ← Category.assoc, he, Category.assoc, hu w, Category.assoc]

end HodgeAtoms
