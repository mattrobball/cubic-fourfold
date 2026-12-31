module

public meta import HodgeAtoms.Blueprint.Attr

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.super_poly_bulk_filtration
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.finite_super_power_series_public.finiteSuperPowerSeries
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.z_bulk_series_ring
public import TauCeti.RingTheory.Nagata

@[expose] public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped BigOperators Classical TensorProduct

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open BlowupCoefficientRings

/-- The signed bulk series ring with z for the graded Novikov ring of a smooth
projective complex variety, using its normalized homogeneous cohomology basis. -/
noncomputable def actualZBulkSeriesRing
    (Y : SmoothProjectiveComplexVariety)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hA : IsAmple Y.scheme A)
    (L : ℕ) (φ : Module.Basis (Fin (L + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n)))
    (e : Fin (L + 1) → ℕ) (hφ : ∀ i, ∃ a, φ i = DirectSum.of _ (e i) a)
    (hunit : φ 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint Y.over))))
    : RingCat := by
  let n := TopologicalSpace.dim Y.over.left
  let R := novikovRing ℂ Y.over n A hA
  let g := novikov_ring.actualNovikovGrading Y.over n
  let energy := energyOnEffectiveNumericalClasses Y.over.hom A
  let pieces : ℤ → Submodule ℂ R := fun w =>
    (TauCeti.NovikovSeries.gradeBy ℂ energy g w).comap R.val.toLinearMap
  let τDegree : Fin (L + 1) → ℤ := fun i => 2 - (e i : ℤ)
  let τParity : Fin (L + 1) → ZMod 2 := fun i => (e i : ZMod 2)
  have series : ∃ _ : GradedAlgebra pieces, (∀ w : ℤ, Odd w → pieces w = ⊥) ∧
      (∀ i, (τDegree i : ZMod 2) = τParity i) := by
    obtain ⟨grading, even, parity, _⟩ := finiteSuperPowerSeries Y A hA L φ e hφ hunit
    exact ⟨grading, even, parity⟩
  letI : GradedAlgebra pieces := series.choose
  exact (zBulkSeriesRing (R := R) pieces τDegree τParity
    series.choose_spec.1 series.choose_spec.2).1.1


end HodgeAtoms
