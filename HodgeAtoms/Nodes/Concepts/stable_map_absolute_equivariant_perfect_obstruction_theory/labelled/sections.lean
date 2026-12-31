module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.labelled.evaluation
public import HodgeAtoms.Nodes.Concepts.pointed_quotient_evaluation_restriction
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.target.labels

public section
open CategoryTheory Opposite AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj
namespace HodgeAtoms
universe u
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
attribute [local irreducible] pointedQuotientEvaluationRestriction

/-- The action arrow from the pulled target section to the transported
source section has the inverse of the forward transition as its label. -/
theorem sectionChangeLabel {S : Scheme.{u}} (G : Grp (Over S))
    {Q R : Mod (Over S) G.X} (m : Q ⟶ R) {V W : Over S} (b : V ⟶ W)
    (s : V ⟶ Q.X) (t : W ⟶ R.X) (g : V ⟶ G.X) (h : g • (s ≫ m.hom) = b ≫ t) :
    ∃ δ : unitLabel t ⟶ (schemeActionLabelsMap G m).obj (unitLabel s),
      δ.base = ⟨b.op, (show V ⟶ G.X from g⁻¹)⟩ := by
  refine ⟨⟨⟨b.op, (show V ⟶ G.X from g⁻¹)⟩, Discrete.eqToHom ?_⟩, rfl⟩
  change g⁻¹ • (b ≫ t) = s ≫ m.hom
  rw [← h, inv_smul_smul]

/-- Evaluate the quotient on arbitrary sections. The base labels are
inverse transitions and on section-preserving arrows the evaluation
is exactly the pointed restriction. -/
theorem labelledEvaluationAtSections {S : Scheme.{u}} (G : Grp (Over S))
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
  refine ⟨k f, (hk f).1, ?_, ?_⟩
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

end HodgeAtoms
