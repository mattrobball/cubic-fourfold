module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.actual_novikov_to_bulk
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.actual_novikov_to_bulk

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- The defining equation sends f to the central scalar f in the actual signed bulk
series ring with its actual Novikov grading. -/
@[blueprint "iritani_actual_novikov_to_bulk_def"]
theorem actualNovikovToBulk_def
    (Y : SmoothProjectiveComplexVariety)
    (E : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hE : IsAmple Y.scheme E)
    (L : ℕ) (φ : Module.Basis (Fin (L + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n)))
    (e : Fin (L + 1) → ℕ) (hφ : ∀ i, ∃ a, φ i = DirectSum.of _ (e i) a)
    (hunit : φ 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint Y.over))))
    :
    actualNovikovToBulk Y E hE L φ e hφ hunit =
      (by
        let n := TopologicalSpace.dim Y.over.left
        let R := novikovRing ℂ Y.over n E hE
        let g := novikov_ring.actualNovikovGrading Y.over n
        let energy := energyOnEffectiveNumericalClasses Y.over.hom E
        let pieces : ℤ → Submodule ℂ R := fun w =>
          (TauCeti.NovikovSeries.gradeBy ℂ energy g w).comap R.val.toLinearMap
        let τDegree : Fin (L + 1) → ℤ := fun i => 2 - (e i : ℤ)
        let τParity : Fin (L + 1) → ZMod 2 := fun i => (e i : ZMod 2)
        have series : ∃ _ : GradedAlgebra pieces, (∀ w : ℤ, Odd w → pieces w = ⊥) ∧
            (∀ i, (τDegree i : ZMod 2) = τParity i) := by
          obtain ⟨grading, even, parity, _⟩ := finiteSuperPowerSeries Y E hE L φ e hφ hunit
          exact ⟨grading, even, parity⟩
        letI : GradedAlgebra pieces := series.choose
        let data := (zBulkSeriesRing (R := R) pieces τDegree τParity
          series.choose_spec.1 series.choose_spec.2).1
        change RingCat.of R ⟶ data.1
        exact @RingCat.ofHom R (↑data.1) inferInstance data.1.ring data.2.1.1) := by
  rw [actualNovikovToBulk.eq_def]

end HodgeAtoms
