module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring

@[expose] public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped Classical

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring

/-- The coefficient at a numerical curve class and bulk monomial in a homogeneous component. -/
@[blueprint "numerical_bulk_series_coefficient"]
noncomputable def numericalBulkSeriesCoefficient
    (Y : SmoothProjectiveComplexVariety)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hA : IsAmple Y.scheme A) (L : ℕ)
    (φ : Module.Basis (Fin (L + 1)) ℚ
      (DirectSum ℕ fun n => Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
    (deg : Fin (L + 1) → ℕ)
    (hφ : ∀ j, ∃ a, φ j = DirectSum.of _ (deg j) a)
    (hunit : φ 0 = DirectSum.of _ 0
      (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint Y.over))))
    (f : (bulkSeriesRing Y A hA L φ deg hφ hunit).1) (v : ℤ)
    (I : {I : Fin (L + 1) →₀ ℕ // ∀ t, (deg t : ZMod 2) = 1 → I t ≤ 1})
    (d : effectiveNumericalCurveClasses Y.over.hom) : ℂ := by
  let N := TopologicalSpace.dim Y.over.left
  letI : SmoothOfRelativeDimension N Y.over.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
  let R := novikovRing ℂ Y.over N A hA
  let pieces : ℤ → Submodule ℂ R := fun w =>
    (TauCeti.NovikovSeries.gradeBy ℂ (energyOnEffectiveNumericalClasses Y.over.hom A)
      (actualNovikovGrading Y.over N) w).comap R.val.toLinearMap
  let shift : Fin (L + 1) → ℤ := fun t => 2 - (deg t : ℤ)
  let parity : Fin (L + 1) → ZMod 2 := fun t => deg t
  let Index := {K : Fin (L + 1) →₀ ℕ // ∀ t, parity t = 1 → K t ≤ 1}
  let family : ℤ → Type := fun w => ∀ K : Index, pieces (w - Finsupp.weight shift K.1)
  change DirectSum ℤ family at f
  exact (f v I).1.1.coeff d

end HodgeAtoms
