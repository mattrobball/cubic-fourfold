module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.signed_bulk_linear_substitution_coefficient
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.signed_bulk_linear_substitution_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.finite_bulk_filtration_matching.z_bulk_series_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.numerical_bulk_series_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.z_bulk_series_operations

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module

/-- The substituted coefficient depends on the series only through its numerical bulk
coefficients, linearly: a coefficientwise linear combination is preserved. -/
theorem signedBulkLinearSubstitutionCoefficient_of_coeff_sum
    (Y : SmoothProjectiveComplexVariety)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hA : IsAmple Y.scheme A) (L : ℕ)
    (φ : Module.Basis (Fin (L + 1)) ℚ
      (DirectSum ℕ fun n => Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
    (deg : Fin (L + 1) → ℕ)
    (hφ : ∀ j, ∃ a, φ j = DirectSum.of _ (deg j) a)
    (hunit : φ 0 = DirectSum.of _ 0
      (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint Y.over))))
    {ι : Type*} (s : Finset ι) (a : ι → ℂ)
    (f : (bulkSeriesRing Y A hA L φ deg hφ hunit).1)
    (g : ι → (bulkSeriesRing Y A hA L φ deg hφ hunit).1)
    (curve : effectiveNumericalCurveClasses Y.over.hom)
    (h : ∀ (v : ℤ) (I : {I : Fin (L + 1) →₀ ℕ // ∀ j, (deg j : ZMod 2) = 1 → I j ≤ 1}),
      numericalBulkSeriesCoefficient Y A hA L φ deg hφ hunit f v I curve =
        ∑ t ∈ s, a t * numericalBulkSeriesCoefficient Y A hA L φ deg hφ hunit (g t) v I curve)
    (M : Fin (L + 1) → Fin (L + 1) → ℂ) (w : ℤ)
    (K : {I : Fin (L + 1) →₀ ℕ // ∀ j, (deg j : ZMod 2) = 1 → I j ≤ 1}) :
    signedBulkLinearSubstitutionCoefficient Y A hA L φ deg hφ hunit M f w K curve =
      ∑ t ∈ s, a t *
        signedBulkLinearSubstitutionCoefficient Y A hA L φ deg hφ hunit M (g t) w K curve := by
  unfold signedBulkLinearSubstitutionCoefficient
  dsimp only
  simp_rw [h, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun I _ => ?_
  split_ifs
  · simp_rw [Finset.sum_mul, mul_assoc]
  · simp

/-- The bulk multi-index, moved to `WithBot` coordinates, still has odd entries at most one. -/
theorem signedBulkLinearSubstitution_embDomain_le_one {L : ℕ} (deg : Fin (L + 1) → ℕ)
    (K : {I : Fin (L + 1) →₀ ℕ // ∀ j, (deg j : ZMod 2) = 1 → I j ≤ 1}) :
    ∀ j : WithBot (Fin (L + 1)), Option.elim j 0 (fun i => (deg i : ZMod 2)) = 1 →
      K.1.embDomain ⟨fun j : Fin (L + 1) => (j : WithBot (Fin (L + 1))),
        WithBot.coe_injective⟩ j ≤ 1 := by
  intro j hj
  cases j with
  | bot =>
    change (0 : ZMod 2) = 1 at hj
    exact (zero_ne_one hj).elim
  | coe j =>
    change K.1.embDomain ⟨fun j : Fin (L + 1) => (j : WithBot (Fin (L + 1))),
      WithBot.coe_injective⟩ ((⟨fun j : Fin (L + 1) => (j : WithBot (Fin (L + 1))),
        WithBot.coe_injective⟩ : Fin (L + 1) ↪ WithBot (Fin (L + 1))) j) ≤ 1
    rw [Finsupp.embDomain_apply_self]
    exact K.2 j hj

open scoped Classical in
/-- The substituted coefficient is a sum over profiles `I` of the same total exponent as
the output profile `K`: the numerical bulk coefficient of the original series at the
adjusted degree `w - d(K) + d(I)`, profile `I` and the given curve class, times the
coefficient of the ordered product of the substituted linear monomials at bulk degree
`d(K)`, at the output profile obtained by embedding `K` into `WithBot` coordinates
(exponent `0` at the auxiliary bottom coordinate), and at the zero numerical curve
class. That second factor is not the constant coefficient. The odd Novikov pieces
vanish; the parity condition `(d j : ZMod 2) = ε j` is a property of the bulk grading
`d j = 2 - deg j`, not of the Novikov pieces. -/
theorem signedBulkLinearSubstitutionCoefficient_spec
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
    (curve : effectiveNumericalCurveClasses Y.over.hom) :
    let J := Fin (L + 1)
    let N := TopologicalSpace.dim Y.over.left
    let R := novikovRing ℂ Y.over N A hA
    let d : J → ℤ := fun i => 2 - (deg i : ℤ)
    let ε : J → ZMod 2 := fun i => deg i
    let pieces : ℤ → Submodule ℂ R := fun v =>
      (TauCeti.NovikovSeries.gradeBy ℂ (energyOnEffectiveNumericalClasses Y.over.hom A)
        (novikov_ring.actualNovikovGrading Y.over N) v).comap R.val.toLinearMap
    ∃ (grading : GradedAlgebra pieces) (hEven : ∀ v : ℤ, Odd v → pieces v = ⊥)
      (hParity : ∀ j, (d j : ZMod 2) = ε j),
      letI := grading
      signedBulkLinearSubstitutionCoefficient Y A hA L φ deg hφ hunit M f w K curve =
        let coefficient := numericalBulkSeriesCoefficient Y A hA L φ deg hφ hunit f
        let T := (zBulkSeriesRing (𝕜 := ℂ) (R := R) pieces d ε hEven hParity).1
        let coordinate := (zBulkSeriesOperations (𝕜 := ℂ) (R := R) pieces d ε hEven hParity).2.1
        let linear (i : J) : T.1 :=
          ∑ j, T.2.1.1 (algebraMap ℂ R (M i j)) * coordinate (j : WithBot J)
        let embed : J ↪ WithBot J := ⟨fun j => j, WithBot.coe_injective⟩
        let Kz := K.1.embDomain embed
        have hKz : ∀ j : WithBot J, Option.elim j 0 ε = 1 → Kz j ≤ 1 :=
          signedBulkLinearSubstitution_embDomain_le_one deg K
        let n := Finsupp.degree K.1
        let bound : J →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => n
        ∑ I ∈ Finset.Iic bound,
          if hI : Finsupp.degree I = n ∧ (∀ j, ε j = 1 → I j ≤ 1) then
            let monomial :=
              (((Finset.univ : Finset J).sort (fun a b => a ≤ b)).map fun i : J => linear i ^ I i).prod
            let sourceDegree := w - Finsupp.weight d K.1 + Finsupp.weight d I
            let outputBulkDegree := Finsupp.weight d K.1
            let zeroCurveClass : effectiveNumericalCurveClasses Y.over.hom := 0
            let expansionCoeff :=
              zBulkSeriesCoefficient (𝕜 := ℂ) (R := R) pieces d ε hEven hParity
                outputBulkDegree Kz hKz monomial
            coefficient sourceDegree ⟨I, hI.2⟩ curve *
              expansionCoeff.val.coeff zeroCurveClass
          else 0 := by
  intro J N R d ε pieces
  have series : ∃ _ : GradedAlgebra pieces,
      (∀ v : ℤ, Odd v → pieces v = ⊥) ∧ (∀ j, (d j : ZMod 2) = ε j) := by
    obtain ⟨grading, hEven, hParity, _⟩ := finiteSuperPowerSeries Y A hA L φ deg hφ hunit
    exact ⟨grading, hEven, hParity⟩
  refine ⟨series.choose, series.choose_spec.1, series.choose_spec.2, ?_⟩
  unfold signedBulkLinearSubstitutionCoefficient
  dsimp only

end HodgeAtoms
