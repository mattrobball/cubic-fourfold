module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.numerical_bulk_series_coefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.z_bulk_series_operations
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.finite_bulk_filtration_matching.z_bulk_series_coefficient
public import Mathlib.Data.Finset.Sort
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module

/-- Extract a coefficient after replacing each bulk coordinate by the corresponding
row of a linear substitution. Ordered products use the signed bulk series multiplication. -/
@[blueprint "signed_bulk_linear_substitution_coefficient"]
noncomputable def signedBulkLinearSubstitutionCoefficient
    (Y : SmoothProjectiveComplexVariety)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hA : IsAmple Y.scheme A) (L : ℕ)
    (φ : Module.Basis (Fin (L + 1)) ℚ
      (DirectSum ℕ fun n => Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
    (deg : Fin (L + 1) → ℕ)
    (hφ : ∀ j, ∃ a, φ j = DirectSum.of _ (deg j) a)
    (hunit : φ 0 = DirectSum.of _ 0
      (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint Y.over))))
    (M : Fin (L + 1) → Fin (L + 1) → ℂ)
    (f : (bulkSeriesRing Y A hA L φ deg hφ hunit).1)
    (w : ℤ) (K : {I : Fin (L + 1) →₀ ℕ // ∀ j, (deg j : ZMod 2) = 1 → I j ≤ 1})
    (curve : effectiveNumericalCurveClasses Y.over.hom) : ℂ := by
  classical
  let J := Fin (L + 1)
  let N := TopologicalSpace.dim Y.over.left
  let R := novikovRing ℂ Y.over N A hA
  let d : J → ℤ := fun i => 2 - (deg i : ℤ)
  let ε : J → ZMod 2 := fun i => deg i
  let pieces : ℤ → Submodule ℂ R := fun v =>
    (TauCeti.NovikovSeries.gradeBy ℂ (energyOnEffectiveNumericalClasses Y.over.hom A)
      (novikov_ring.actualNovikovGrading Y.over N) v).comap R.val.toLinearMap
  have series : ∃ _ : GradedAlgebra pieces,
      (∀ v : ℤ, Odd v → pieces v = ⊥) ∧ (∀ j, (d j : ZMod 2) = ε j) := by
    obtain ⟨grading, hEven, hParity, _⟩ := finiteSuperPowerSeries Y A hA L φ deg hφ hunit
    exact ⟨grading, hEven, hParity⟩
  letI : GradedAlgebra pieces := series.choose
  let hEven := series.choose_spec.1
  let hParity := series.choose_spec.2
  let coefficient := numericalBulkSeriesCoefficient Y A hA L φ deg hφ hunit f
  let T := (zBulkSeriesRing (𝕜 := ℂ) (R := R) pieces d ε hEven hParity).1
  let coordinate := (zBulkSeriesOperations (𝕜 := ℂ) (R := R) pieces d ε hEven hParity).2.1
  let linear (i : J) : T.1 :=
    ∑ j, T.2.1.1 (algebraMap ℂ R (M i j)) * coordinate (j : WithBot J)
  let embed : J ↪ WithBot J := ⟨fun j => j, WithBot.coe_injective⟩
  let Kz := K.1.embDomain embed
  have hKz : ∀ j : WithBot J, Option.elim j 0 ε = 1 → Kz j ≤ 1 := by
    intro j hj
    cases j with
    | bot =>
      change (0 : ZMod 2) = 1 at hj
      exact (zero_ne_one hj).elim
    | coe j =>
      change K.1.embDomain embed (embed j) ≤ 1
      rw [Finsupp.embDomain_apply_self]
      exact K.2 j hj
  let n := Finsupp.degree K.1
  let bound : J →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => n
  exact ∑ I ∈ Finset.Iic bound,
    if hI : Finsupp.degree I = n ∧ (∀ j, ε j = 1 → I j ≤ 1) then
      let monomial := ((Finset.univ.sort).map fun i : J => linear i ^ I i).prod
      let sourceDegree := w - Finsupp.weight d K.1 + Finsupp.weight d I
      let expansionCoeff :=
        zBulkSeriesCoefficient (𝕜 := ℂ) (R := R) pieces d ε hEven hParity (Finsupp.weight d K.1) Kz hKz monomial
      coefficient sourceDegree ⟨I, hI.2⟩ curve * expansionCoeff.val.coeff 0
    else 0

end HodgeAtoms
