module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.actual_novikov_to_bulk
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.actual_novikov_to_bulk.api

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

set_option cleanup.letToHave false in
/-- The graded Novikov ring admits a grading that vanishes in odd degrees and matches the
parities of the basis degrees. -/
theorem actualNovikovSeries_exists
    (Y : SmoothProjectiveComplexVariety)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hA : IsAmple Y.scheme A)
    (L : ℕ) (φ : Module.Basis (Fin (L + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n)))
    (e : Fin (L + 1) → ℕ) (hφ : ∀ i, ∃ a, φ i = DirectSum.of _ (e i) a)
    (hunit : φ 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint Y.over)))) :
    let n := TopologicalSpace.dim Y.over.left
    let g := novikov_ring.actualNovikovGrading Y.over n
    let R := novikovRing ℂ Y.over n A hA
    let pieces : ℤ → Submodule ℂ R := fun w =>
      (TauCeti.NovikovSeries.gradeBy ℂ (energyOnEffectiveNumericalClasses Y.over.hom A)
        g w).comap R.val.toLinearMap
    let τDegree : Fin (L + 1) → ℤ := fun i => 2 - (e i : ℤ)
    let τParity : Fin (L + 1) → ZMod 2 := fun i => (e i : ZMod 2)
    ∃ _ : GradedAlgebra pieces, (∀ w : ℤ, Odd w → pieces w = ⊥) ∧
      (∀ i, (τDegree i : ZMod 2) = τParity i) := by
  intro n g R pieces τDegree τParity
  exact (finiteSuperPowerSeries Y A hA L φ e hφ hunit).elim fun grading h =>
    ⟨grading, h.1, h.2.1⟩

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- The map from Novikov series into the signed bulk series ring is the central scalar map of
that ring, for whichever grading of the Novikov ring is chosen by the existence statement. -/
theorem actualNovikovToBulk_hom_central
    (Y : SmoothProjectiveComplexVariety)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hA : IsAmple Y.scheme A)
    (L : ℕ) (φ : Module.Basis (Fin (L + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n)))
    (e : Fin (L + 1) → ℕ) (hφ : ∀ i, ∃ a, φ i = DirectSum.of _ (e i) a)
    (hunit : φ 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint Y.over))))
    (f : novikovRing ℂ Y.over (TopologicalSpace.dim Y.over.left) A hA) :
    let n := TopologicalSpace.dim Y.over.left
    let g := novikov_ring.actualNovikovGrading Y.over n
    let R := novikovRing ℂ Y.over n A hA
    let pieces : ℤ → Submodule ℂ R := fun w =>
      (TauCeti.NovikovSeries.gradeBy ℂ (energyOnEffectiveNumericalClasses Y.over.hom A)
        g w).comap R.val.toLinearMap
    let τDegree : Fin (L + 1) → ℤ := fun i => 2 - (e i : ℤ)
    let τParity : Fin (L + 1) → ZMod 2 := fun i => (e i : ZMod 2)
    ∀ series : ∃ _ : GradedAlgebra pieces, (∀ w : ℤ, Odd w → pieces w = ⊥) ∧
        (∀ i, (τDegree i : ZMod 2) = τParity i),
      letI : GradedAlgebra pieces := series.choose
      (actualNovikovToBulk Y A hA L φ e hφ hunit).hom f =
        (zBulkSeriesRing (R := R) pieces τDegree τParity
          series.choose_spec.1 series.choose_spec.2).1.2.1.1 f := by
  intro n g R pieces τDegree τParity series
  rw [actualNovikovToBulk_def]
  rfl

end HodgeAtoms
