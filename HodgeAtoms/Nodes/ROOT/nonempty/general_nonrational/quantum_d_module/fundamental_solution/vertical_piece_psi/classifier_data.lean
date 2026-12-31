module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.comparison.base
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.comparison.chart.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_piece_psi.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_piece_psi.pointed
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.comparison.section.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_piece_psi.section.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_piece_psi.section_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_piece_psi.associated_diagram
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_piece_psi.source.api
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs.api
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite HodgeAtoms.Stack
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map forget)
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T1" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
attribute [local instance] stableMapObjectProperty_isClosed degreeStableMapProperty_isClosed


attribute [local irreducible] pointedQuotientEvaluationFunctor coherentActionUnitLabelledDiagram
attribute [local irreducible] stackActionQuotientSlicePresentation stackActionQuotientForget actionQuotientUnderlyingTestMarking

/-- Transport the slice inclusion and the chosen classifying cell together
with the descended morphism along an equality of coherent actions. -/
theorem verticalClassifierTransport {U : Scheme.{0}} (G : Grp (Over U))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X : FppfSliceStack U) (n : ℕ)
    (A B : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val) (h : A = B) :
    let P := stackActionQuotientSlicePresentation G X A
    let Q := stackActionQuotientSlicePresentation G X B
    ∀ (a : sliceExtension P.1 ⟶ markedCurveStack n)
      (b : sliceExtension Q.1 ⟶ markedCurveStack n),
    HEq b a →
    ∀ (d : P.1 ⟶ prestableCurveStack n U)
      (i : P.1 ⟶ (Over.forget U).op.toPseudofunctor.comp (sliceExtension P.1)),
    IsSliceInclusion.{1,0,0,1} P.1 i →
    Nonempty (i ≫ (Over.forget U).op.toPseudofunctor.whiskerLeft a ≅ d) →
    ∃ (d' : Q.1 ⟶ prestableCurveStack n U)
      (j : Q.1 ⟶ (Over.forget U).op.toPseudofunctor.comp (sliceExtension Q.1)),
      HEq d d' ∧ IsSliceInclusion.{1,0,0,1} Q.1 j ∧
      Nonempty (j ≫ (Over.forget U).op.toPseudofunctor.whiskerLeft b ≅ d') := by
  subst B
  intro P Q a b hab d i hi hc
  cases eq_of_heq hab
  exact ⟨d, i, HEq.rfl, hi, hc⟩

/-- Remove restriction by the identity without changing the labelled cocone. -/
theorem verticalClassifierData {U : Scheme.{0}} (G : Grp (Over U))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X : FppfSliceStack U) (n : ℕ)
    (A B : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val) (h : A = B)
    (hZ : (∀ V, IsGroupoid ((prestableCurveStack n U).obj ⟨V⟩)) ∧
      (prestableCurveStack n U).IsStack (Scheme.fppfTopology.over U)) :
    let Z : FppfSliceStack U := ⟨prestableCurveStack n U,hZ⟩
    let P := stackActionQuotientSlicePresentation G X (A.restrictGroup (yonedaGrp.map (𝟙 G)))
    let Q := stackActionQuotientSlicePresentation G X B
    ∀ (c : A.action ⟶ (trivialCoherentAction (yonedaGrp.obj G) Z.val).action)
      (a : sliceExtension P.1 ⟶ markedCurveStack n)
      (b : sliceExtension Q.1 ⟶ markedCurveStack n),
    HEq b a →
    ∀ (d : P.1 ⟶ Z.val)
      (i : P.1 ⟶ (Over.forget U).op.toPseudofunctor.comp (sliceExtension P.1)),
    IsTorsorQuotientCoconeEvaluation (𝟙 G) X Z A c d →
    IsSliceInclusion.{1,0,0,1} P.1 i →
    Nonempty (i ≫ (Over.forget U).op.toPseudofunctor.whiskerLeft a ≅ d) →
    ∃ (c' : B.action ⟶ (trivialCoherentAction (yonedaGrp.obj G) Z.val).action)
      (d' : Q.1 ⟶ Z.val)
      (j : Q.1 ⟶ (Over.forget U).op.toPseudofunctor.comp (sliceExtension Q.1)),
      HEq c' c ∧ IsTorsorQuotientCoconeEvaluationId G X Z B c' d' ∧
      IsSliceInclusion.{1,0,0,1} Q.1 j ∧
      Nonempty (j ≫ (Over.forget U).op.toPseudofunctor.whiskerLeft b ≅ d') := by
  subst B
  intro Z P Q c a b hab d i hd hi hc
  obtain ⟨d', j, he, hj, hc'⟩ := verticalClassifierTransport G X n _ A
    (CoherentGroupPresheafAction.restrictGroup_yonedaGrp_id G A) a b hab d i hi hc
  exact ⟨c, d', j, HEq.rfl,
    (IsTorsorQuotientCoconeEvaluationId.iff_evaluation G (X := X) (Z := Z)
      (A := A) (c := c) he).mpr hd, hj, hc'⟩

end HodgeAtoms
