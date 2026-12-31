module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.labelled.evaluation
public import HodgeAtoms.Nodes.Concepts.pointed_quotient_evaluation_restriction
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.labelled.lift.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.labelled.sections
public import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_cancel
import HodgeAtoms.Nodes.Concepts.torsor_section_change_in_classified_torsor
import HodgeAtoms.Nodes.Concepts.torsor_total_projection
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.labelled.arrows.api

public section
open CategoryTheory Opposite AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj
namespace HodgeAtoms
universe u
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- In a classified torsor diagram the chosen sections lift the base
maps to the classifying torsor. Evaluation is labelled by exactly the
inverse changes of these lifts, and is pointed on compatible arrows. -/
theorem classifiedSectionDiagram {S : Scheme.{u}} (G : Grp (Over S))
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u,u+1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    {D : Type*} [Category* D] (W : D ⥤ StackActionQuotientTotal G A)
    (s : ∀ d, (W.obj d).base.base ⟶ ((torsorTotalSpace G).obj (W.obj d).base).X)
    (hs : ∀ d, s d ≫ (W.obj d).base.fiber.π = 𝟙 _)
    (t : (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck)
    (r : ∀ d, (W.obj d).base ⟶ t)
    (hr : ∀ {a b} (f : a ⟶ b), (W.map f).base ≫ r b = r a) :
    letI : ∀ b, IsGroupoid (A.action.obj b) := fun b => action_fiber_isGroupoid A hF b.as
    let L := grothSectionFunctor A.action (unopUnop _)
    let p (d : D) := s d ≫ ((torsorTotalSpace G).map (r d)).hom
    (∀ d, p d ≫ t.fiber.π = (r d).base) ∧
    (∀ {a b} (f : a ⟶ b), (W.map f).base.base ≫ p b ≫ t.fiber.π = p a ≫ t.fiber.π) ∧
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
          k • p a = m.base.base ≫ p b ∧
          (c f).base.unop =
            (show (unitLabel (s b)).base ⟶ (unitLabel (s a)).base from
              ⟨m.base.base.op, (show (W.obj a).base.base ⟶ G.X from k⁻¹)⟩) ∧
          ∀ h : m.base.base ≫ s b = s a ≫ u.hom,
            L.map (c f).op ≫ eqToHom (e a) = eqToHom (e b) ≫
              (pointedQuotientEvaluationRestriction G A hF m m.base.base (s a) (s b) h).val := by
  intro L p
  have hp (d : D) : p d ≫ t.fiber.π = (r d).base := by
    have hw : ((torsorTotalSpace G).map (r d)).hom ≫ t.fiber.π =
        (W.obj d).base.fiber.π ≫ (r d).base := (torsorTotalProjection G).naturality (r d)
    dsimp only [p]
    rw [Category.assoc, hw, ← Category.assoc, hs, Category.id_comp]
  refine ⟨hp, ?_, ?_⟩
  · intro a b f
    rw [hp, hp]
    exact congrArg (fun v => v.base) (hr f)
  obtain ⟨ξ, e, c, hi, hc, hl⟩ := labelledSectionArrows G A hF W s hs
  refine ⟨ξ, e, c, hi, hc, ?_⟩
  intro a b f m u
  obtain ⟨k, hk, hbase, hpoint⟩ := hl f
  exact ⟨k, torsorSectionChangeInClassifiedTorsor G m.base (r a) (r b) (hr f)
    (s a) (s b) k hk, hbase, hpoint⟩

end HodgeAtoms
