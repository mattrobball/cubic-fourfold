module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsActualConeBulkStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_graded_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.actual_curve_monomial
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.existence.correlator_facts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
public import Mathlib.RingTheory.GradedAlgebra.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.existence.structure_facts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.existence.parameter.curve_term_finiteness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.existence.parameter.term_finiteness

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.existence.nilpotent_part

public noncomputable section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped BigOperators Classical DirectSum TensorProduct MonObj AlgebraicGeometry

namespace HodgeAtoms

open BlowupCoefficientRings
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration

set_option cleanup.letToHave false

/-- Degreewise curve finiteness suffices for a reduced correlator if its non-divisor
coordinates have zero constant cone-bulk coefficient. -/
theorem fourierTermFinite_of_degreeFinite
    {du : ℤ} (laur : LaurentGradedCompletionData ℂ 2 du)
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : @ConeBulkCompletionData ℂ _ laur.carrier laur.commRing laur.algebra
      laur.grading M _ degM wt d)
    {A : Type} [Ring A] [Algebra ℂ A] :
    letI := laur.commRing
    letI := laur.algebra
    ∀ (e : A ≃ₐ[ℂ] coneBulkCompletedAlgebra data)
      (grading : ℤ × ZMod 2 → Submodule ℂ A) (𝒜 : ZMod 2 → Submodule ℂ A)
      [GradedRing grading] [SupercommutativeAlgebra A grading] [GradedAlgebra 𝒜]
      (F : ℕ → Ideal A),
      IsActualConeBulkStructure data e grading 𝒜 F →
      ∀ (Y : SmoothProjectiveComplexVariety)
        (E : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme) (hE : IsAmple Y.scheme E)
        (L : ℕ)
        (φ : Module.Basis (Fin (L + 1)) ℚ
          (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
        (deg : Fin (L + 1) → ℕ) (hφ : ∀ j, ∃ a, φ j = DirectSum.of _ (deg j) a)
        (hunit : φ 0 = DirectSum.of _ 0
          (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint Y.over))))
        (Fc : actualZBulkSeriesRing Y E hE L φ deg hφ hunit →+* A)
        (u : Fin (L + 1) → A)
        (_hcurve : ∀ c, Fc (actualZBulkCurveMonomial Y E hE L φ deg hφ hunit c) ∈
          grading (novikov_ring.actualNovikovGrading Y.over
            (TopologicalSpace.dim Y.over.left) c, 0))
        (_hcfin : ∀ m n, {c | Fc (actualZBulkCurveMonomial Y E hE L φ deg hφ hunit c) ∉ F m ∧
            actualNovikovGrading Y.over (TopologicalSpace.dim Y.over.left) c = n}.Finite)
        (_hpos : ∀ b : M, b ≠ 0 → 0 < wt b)
        (_hfin : ∀ B : ℝ, {b : M | wt b < B}.Finite)
        (_hu : ∀ i, u i ∈ grading (2 - (deg i : ℤ), ((deg i : ℤ) : ZMod 2)))
        (_hz : ∀ i, i ≠ 0 → (deg i : ℤ) ≠ 2 → coneBulkCoefficient data 0 (0, ∅) (e (u i)) = 0)
        (i j k : Fin (L + 1)) (m : ℕ),
      ({p : effectiveNumericalCurveClasses Y.over.hom ×
          ({l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) ≠ 2} → ℕ) |
        reducedCorrelatorCoefficient Y φ deg hφ i j k p.1 p.2 ≠ 0 ∧
          Fc (actualZBulkCurveMonomial Y E hE L φ deg hφ hunit p.1) *
            (((Finset.univ : Finset {l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) ≠ 2}).sort
              (· ≤ ·)).map (fun l => u l.1 ^ p.2 l)).prod ∉ F m}.Finite) := by
  letI := laur.commRing
  letI := laur.algebra
  intro e grading 𝒜 _ _ _ F hG Y E hE L φ deg hφ hunit Fc u hc hcf hp hf hu hz i j k m
  let J := {l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) ≠ 2}
  refine termFinite_of_degreeFinite 𝒜 (fun l : J => u l.1)
    (fun l => ((deg l.1 : ℤ) : ZMod 2)) hG.supercommute
    (fun l => IsActualConeBulkStructure.grading_le data e grading 𝒜 F hG _ _ _ (hu l.1))
    (fun c => Fc (actualZBulkCurveMonomial Y E hE L φ deg hφ hunit c))
    (fun c => IsActualConeBulkStructure.grading_le data e grading 𝒜 F hG _ 0 _ (hc c))
    (reducedCorrelatorCoefficient Y φ deg hφ i j k) (F m)
    (fun l => IsActualConeBulkStructure.pow_tendsto laur data e grading 𝒜 F hG hp hf
      (u l.1) (hz l.1 l.2.1 l.2.2) m)
    (actualNovikovGrading Y.over (TopologicalSpace.dim Y.over.left)) ?_ (hcf m)
  obtain ⟨w, hw⟩ := reducedCorrelatorCoefficient_degree Y φ deg hφ i j k
  intro P
  refine ⟨w.1 - (∑ l : J, P l •
    ((2 - (deg l.1 : ℤ), ((deg l.1 : ℤ) : ZMod 2)) : ℤ × ZMod 2)).1, ?_⟩
  intro c h
  exact eq_sub_of_add_eq (congrArg Prod.fst (hw c P h))

/-- `fourierTermFinite_of_degreeFinite` for an isomorphism of algebra objects: with the
isomorphism as the variable, Lean never compares the ring structures of the two sides. -/
theorem fourierTermFinite_of_degreeFinite_iso
    (r : ℕ) {A0 : Type} [AddCommGroup A0] {QW : AddSubmonoid (A0 × (Fin 3 → ℤ))}
    {degM : QW →+ ℤ} {wt : QW →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ} :
    letI : CommRing (blowupLaurent ℂ (r : ℤ)).carrier := (blowupLaurent ℂ (r : ℤ)).commRing
    letI : Algebra ℂ (blowupLaurent ℂ (r : ℤ)).carrier := (blowupLaurent ℂ (r : ℤ)).algebra
    ∀ (data : let laur := blowupLaurent ℂ (r : ℤ)
        @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1
          QW inferInstance degM wt d)
      {A : AlgCat ℂ} (e : A ≅ coneBulkCompletedAlgebra data)
      (grading : ℤ × ZMod 2 → Submodule ℂ A) (𝒜 : ZMod 2 → Submodule ℂ A)
      [GradedRing grading] [SupercommutativeAlgebra A grading] [GradedAlgebra 𝒜]
      (F : ℕ → Ideal A),
      IsActualConeBulkStructure data e.toAlgEquiv grading 𝒜 F →
      ∀ (Y : SmoothProjectiveComplexVariety)
        (E : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme) (hE : IsAmple Y.scheme E)
        (L : ℕ)
        (φ : Module.Basis (Fin (L + 1)) ℚ
          (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
        (deg : Fin (L + 1) → ℕ) (hφ : ∀ j, ∃ a, φ j = DirectSum.of _ (deg j) a)
        (hunit : φ 0 = DirectSum.of _ 0
          (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint Y.over))))
        (Fc : actualZBulkSeriesRing Y E hE L φ deg hφ hunit →+* A)
        (u : Fin (L + 1) → A)
        (_hcurve : ∀ c, Fc (actualZBulkCurveMonomial Y E hE L φ deg hφ hunit c) ∈
          grading (novikov_ring.actualNovikovGrading Y.over
            (TopologicalSpace.dim Y.over.left) c, 0))
        (_hcfin : ∀ m n, {c | Fc (actualZBulkCurveMonomial Y E hE L φ deg hφ hunit c) ∉ F m ∧
            actualNovikovGrading Y.over (TopologicalSpace.dim Y.over.left) c = n}.Finite)
        (_hpos : ∀ b : QW, b ≠ 0 → 0 < wt b)
        (_hfin : ∀ B : ℝ, {b : QW | wt b < B}.Finite)
        (_hu : ∀ i, u i ∈ grading (2 - (deg i : ℤ), ((deg i : ℤ) : ZMod 2)))
        (_hz : ∀ i, i ≠ 0 → (deg i : ℤ) ≠ 2 → coneBulkCoefficient data 0 (0, ∅) (e.toAlgEquiv (u i)) = 0)
        (i j k : Fin (L + 1)) (m : ℕ),
      ({p : effectiveNumericalCurveClasses Y.over.hom ×
          ({l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) ≠ 2} → ℕ) |
        reducedCorrelatorCoefficient Y φ deg hφ i j k p.1 p.2 ≠ 0 ∧
          Fc (actualZBulkCurveMonomial Y E hE L φ deg hφ hunit p.1) *
            (((Finset.univ : Finset {l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) ≠ 2}).sort
              (· ≤ ·)).map (fun l => u l.1 ^ p.2 l)).prod ∉ F m}.Finite) := by
  intro data A e grading 𝒜 _ _ _ F hG
  exact fourierTermFinite_of_degreeFinite (blowupLaurent ℂ (r : ℤ)) data e.toAlgEquiv grading 𝒜 F hG

/-- `termFinite_of_hcurve` for an isomorphism of algebra objects: with the
isomorphism as the variable, Lean never compares the ring structures of the two sides. -/
theorem termFinite_of_hcurve_iso
    {du : ℤ} (laur : LaurentGradedCompletionData ℂ 2 du)
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : @ConeBulkCompletionData ℂ _ laur.carrier laur.commRing laur.algebra
      laur.grading M _ degM wt d)
    {A : AlgCat ℂ} :
    letI := laur.commRing
    letI := laur.algebra
    ∀ (e : A ≅ coneBulkCompletedAlgebra data)
      (grading : ℤ × ZMod 2 → Submodule ℂ A) (𝒜 : ZMod 2 → Submodule ℂ A)
      [GradedRing grading] [SupercommutativeAlgebra A grading] [GradedAlgebra 𝒜]
      (F : ℕ → Ideal A),
      IsActualConeBulkStructure data e.toAlgEquiv grading 𝒜 F →
      ∀ (Y : SmoothProjectiveComplexVariety)
        (E : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme) (hE : IsAmple Y.scheme E)
        (L : ℕ)
        (φ : Module.Basis (Fin (L + 1)) ℚ
          (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
        (deg : Fin (L + 1) → ℕ) (hφ : ∀ j, ∃ a, φ j = DirectSum.of _ (deg j) a)
        (hunit : φ 0 = DirectSum.of _ 0
          (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint Y.over))))
        (Fc : actualZBulkSeriesRing Y E hE L φ deg hφ hunit →+* A)
        (u : Fin (L + 1) → A)
        (_hcurve : ∀ c, Fc (actualZBulkCurveMonomial Y E hE L φ deg hφ hunit c) ∈
          grading (novikov_ring.actualNovikovGrading Y.over
            (TopologicalSpace.dim Y.over.left) c, 0))
        (_hcfin : ∀ m, {c | Fc (actualZBulkCurveMonomial Y E hE L φ deg hφ hunit c) ∉ F m}.Finite)
        (i j k : Fin (L + 1)) (m : ℕ),
      ({p : effectiveNumericalCurveClasses Y.over.hom ×
          ({l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) ≠ 2} → ℕ) |
        reducedCorrelatorCoefficient Y φ deg hφ i j k p.1 p.2 ≠ 0 ∧
          Fc (actualZBulkCurveMonomial Y E hE L φ deg hφ hunit p.1) *
            (((Finset.univ : Finset {l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) ≠ 2}).sort
              (· ≤ ·)).map (fun l => u l.1 ^ p.2 l)).prod ∉ F m}.Finite) := by
  letI := laur.commRing
  letI := laur.algebra
  intro e grading 𝒜 _ _ _ F hG
  exact termFinite_of_hcurve laur data e.toAlgEquiv grading 𝒜 F hG

end HodgeAtoms
