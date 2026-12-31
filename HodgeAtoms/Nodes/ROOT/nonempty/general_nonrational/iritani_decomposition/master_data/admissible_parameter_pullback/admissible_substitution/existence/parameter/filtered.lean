module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsActualConeBulkStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.poincare_basis
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.bulk_correlator_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.existence.correlator_facts
public import Other.AlgebraicTopology.Singular.CohomologyZero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.existence.structure_facts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.existence.assembly.api

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct Classical

namespace HodgeAtoms

open BlowupCoefficientRings
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration

set_option quotPrecheck false

local notation "Hℂ[" Y "]" => ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint (Y).over)) n

/-- The filtered substitution data exist in any algebra with an actual cone-bulk structure, for the
quantum product data of `Y`, once the curve coefficients `c_Y` are homogeneous of the curve degree,
the coordinates `u` are homogeneous with split divisor coordinates, and only finitely many terms of
each structure constant lie outside each level of the filtration. -/
theorem filteredSubstitution_exists_of_actualConeBulk
    {S : Type} [CommRing S] [Algebra ℂ S] {GS : ℤ → Submodule ℂ S}
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData ℂ S GS M degM wt d)
    {A : Type} [Ring A] [Algebra ℂ A] (e : A ≃ₐ[ℂ] coneBulkCompletedAlgebra data)
    (grading : ℤ × ZMod 2 → Submodule ℂ A) [GradedRing grading]
    [SupercommutativeAlgebra A grading]
    (𝒜 : ZMod 2 → Submodule ℂ A) [GradedAlgebra 𝒜] (F : ℕ → Ideal A)
    (hG : IsActualConeBulkStructure data e grading 𝒜 F)
    (Y : SmoothProjectiveComplexVariety) {L : ℕ}
    (φ : Module.Basis (Fin (L + 1)) ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
    (deg : Fin (L + 1) → ℕ) (hφ : ∀ j, ∃ a, φ j = DirectSum.of _ (deg j) a)
    (hunit : φ 0 = DirectSum.of _ 0
      (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint Y.over))))
    [FiniteDimensional ℂ Hℂ[Y]]
    (pair : {l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) = 2} →
      Multiplicative (effectiveNumericalCurveClasses Y.over.hom) → ℂ)
    (cY : Multiplicative (effectiveNumericalCurveClasses Y.over.hom) → A)
    (hcurve : ∀ c, cY c ∈ grading (actualNovikovGrading Y.over
      (TopologicalSpace.dim Y.over.left) (Multiplicative.toAdd c), 0))
    (u : Fin (L + 1) → A)
    (hu : ∀ l, u l ∈ grading (2 - (deg l : ℤ), ((deg l : ℤ) : ZMod 2)))
    (hdiv : ∀ l : {l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) = 2}, ∃ (h : ℂ) (v : A),
      u l.1 = algebraMap ℂ A h + v ∧ ∀ m, ∃ n₀, ∀ n ≥ n₀, v ^ n ∈ F m)
    (hterm : ∀ (i j k : Fin (L + 1)) m,
      {p : Multiplicative (effectiveNumericalCurveClasses Y.over.hom) ×
          ({l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) ≠ 2} → ℕ) |
        reducedCorrelatorCoefficient Y φ deg hφ i j k (Multiplicative.toAdd p.1) p.2 ≠ 0 ∧
          cY p.1 * (((Finset.univ : Finset {l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) ≠ 2}).sort
            (· ≤ ·)).map (fun l => (u l.1) ^ (p.2 l))).prod ∉ F m}.Finite) :
    ∃ (𝒱 : ZMod 2 → Submodule ℂ Hℂ[Y]) (_ : DirectSum.Decomposition 𝒱)
      (BA : (A ⊗[ℂ] Hℂ[Y]) →+ (A ⊗[ℂ] Hℂ[Y]) →+ A)
      (h : {l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) = 2} → ℂ)
      (v : {l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) = 2} → A)
      (u' : {l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) ≠ 2} → A)
      (expv : Multiplicative (effectiveNumericalCurveClasses Y.over.hom) → A)
      (ceval : Fin (L + 1) → Fin (L + 1) → Fin (L + 1) → A)
      (star : (A ⊗[ℂ] Hℂ[Y]) →+ (A ⊗[ℂ] Hℂ[Y]) →+ (A ⊗[ℂ] Hℂ[Y])),
      Nodes.Concepts.FilteredActualQuantumCoefficientSubstitution.filteredActualQuantumCoefficientSubstitution
        grading 𝒜 𝒱 F (quantumPoincareBasis Y φ).1 0 (fun j => (deg j : ℤ))
        (quantumPoincareBasis Y φ).2.2 (quantumPoincareBasis Y φ).2.1 BA pair cY
        (fun i j k c P =>
          reducedCorrelatorCoefficient Y φ deg hφ i j k (Multiplicative.toAdd c) P)
        u h v u' expv ceval star := by
  have hdeg0 : deg 0 = 0 := by
    obtain ⟨x, hx⟩ := hφ 0
    by_contra hne
    have h := congrArg (fun y : ⨁ n : ℕ,
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n => y 0) (hx.symm.trans hunit)
    have h' : (0 : Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) 0) =
        Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint Y.over)) :=
      (DirectSum.of_eq_of_ne _ _ _ (Ne.symm hne)).symm.trans (h.trans (DirectSum.of_eq_same _ _))
    exact φ.ne_zero 0 (hunit.trans (by rw [← h', map_zero]))
  have hnd := quantumPoincareBasis_nondegenerate_dual Y φ
  have hdegree : ∀ i j k : Fin (L + 1), ∃ w : ℤ × ZMod 2,
      ∀ (c : Multiplicative (effectiveNumericalCurveClasses Y.over.hom))
        (P : {l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) ≠ 2} → ℕ),
        reducedCorrelatorCoefficient Y φ deg hφ i j k (Multiplicative.toAdd c) P ≠ 0 →
        (actualNovikovGrading Y.over (TopologicalSpace.dim Y.over.left) (Multiplicative.toAdd c),
          (0 : ZMod 2)) +
        ∑ l : {l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) ≠ 2},
          P l • ((2 - (deg l.1 : ℤ), ((deg l.1 : ℤ) : ZMod 2)) : ℤ × ZMod 2) = w := by
    intro i j k
    obtain ⟨w, hw⟩ := reducedCorrelatorCoefficient_degree Y φ deg hφ i j k
    exact ⟨w, fun c P hcP => hw (Multiplicative.toAdd c) P hcP⟩
  exact Nodes.Concepts.FilteredActualQuantumCoefficientSubstitution.filteredActualQuantumCoefficientSubstitution_exists
    (A := A) (V := Hℂ[Y]) (L := Fin (L + 1))
    (M_Y := Multiplicative (effectiveNumericalCurveClasses Y.over.hom))
    grading 𝒜 F (quantumPoincareBasis Y φ).1 0 (fun j => (deg j : ℤ))
    (quantumPoincareBasis Y φ).2.2 (quantumPoincareBasis Y φ).2.1 pair cY
    (fun i j k c P => reducedCorrelatorCoefficient Y φ deg hφ i j k (Multiplicative.toAdd c) P) u
    (hG.antitone data e grading 𝒜 F) (hG.eq_zero data e grading 𝒜 F)
    (fun w => hG.isCompleteFiltration data e grading 𝒜 F w)
    (fun m x hx i => hG.decompose_mem data e grading 𝒜 F m x hx i)
    (by simp [hdeg0])
    (fun d p x hx => hG.grading_le data e grading 𝒜 F d p x hx)
    (fun i j x y hx hy => hG.supercommute data e grading 𝒜 F i j x y hx hy)
    hnd.1 (fun i j hij => quantumPoincareBasis_parity Y φ deg hφ hunit i j hij) hnd.2
    (fun c => actualNovikovGrading Y.over (TopologicalSpace.dim Y.over.left)
      (Multiplicative.toAdd c))
    hcurve hdegree hu hdiv hterm

end HodgeAtoms
