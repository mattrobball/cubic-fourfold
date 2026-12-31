module

public import HodgeAtoms.Nodes.Concepts.stable_map_chow_evaluation
import HodgeAtoms.Nodes.Concepts.stable_map_chow_evaluation.api
import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action.api.degreeEvaluationOver_left
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.cup_at_zero.degree_zero_primary_correlators.big_n_eval_agree.degree_zero_family_map_factors_through_base

/-!
# In class zero all marked evaluations agree
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- A family of stable maps of class zero has the same value at every marking. -/
theorem degreeEvaluationOver_eq_of_class_zero (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (U : Over (Spec (CommRingCat.of ℂ))) (i j : Fin n) :
    letI := degreeStableMapProperty_isClosed Y n 0
    ∀ x : (degreeStableMapProperty Y n 0).fullsubcategory.obj ⟨op U⟩,
      degreeEvaluationOver Y n 0 U i x = degreeEvaluationOver Y n 0 U j x := by
  intro x
  letI := degreeStableMapProperty_isClosed Y n 0
  apply Over.OverMorphism.ext
  rw [degreeEvaluationOver_left, degreeEvaluationOver_left]
  obtain ⟨y, hy, hmap⟩ := degreeZeroFamilyMapFactorsThroughBase Y n U x.obj x.property.degree
  rw [hmap]
  simp only [Category.assoc, pullback.lift_fst]
  rw [← Category.assoc, ← Category.assoc, x.obj.of.obj.curve.marking_comp_toBase,
    x.obj.of.obj.curve.marking_comp_toBase]

/-- In class zero the equivariant evaluation maps of the stable map stack at any two markings
agree. -/
theorem stableMapChowEvaluation_eq_of_class_zero (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over (Spec (CommRingCat.of ℂ)))) (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
    [IsAffineHom T.X.hom] [Flat T.X.hom] [LocallyOfFinitePresentation T.X.hom]
    (n : ℕ) {r : ℕ} (ρ : TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r)) ⟶ T) (i j : Fin n) :
    stableMapChowEvaluation Y T hT n 0 ρ i = stableMapChowEvaluation Y T hT n 0 ρ j :=
  stableMapChowEvaluation_congr Y T hT n 0 ρ i j fun U x =>
    degreeEvaluationOver_eq_of_class_zero Y n U i j x

end HodgeAtoms.Stack
