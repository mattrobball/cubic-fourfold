module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_coefficient_extension.center_laurent_series_substitution_public.centerLaurentSeriesSubstitutionSpec
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.actual_novikov_to_bulk
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.reading
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.source
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.center.api

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped BigOperators Classical TensorProduct DirectSum

namespace HodgeAtoms

open BlowupCoefficientRings
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

section

variable (Z : SmoothProjectiveComplexVariety)
    (AZ : TauCeti.AlgebraicGeometry.InvertibleSheaf Z.scheme)
    (hAZ : IsAmple Z.scheme AZ)
    (L : ℕ) (φ : Module.Basis (Fin (L + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Z.over)) n)))
    (e : Fin (L + 1) → ℕ) (hφ : ∀ i, ∃ a, φ i = DirectSum.of _ (e i) a)
    (hunit : φ 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint Z.over))))
    (d : {a : ℕ // 0 < a} → ℕ)
    (j : Fin (L + 1) → {a : ℕ // 0 < a}) (hj : Function.Injective j)
    (hd : ∀ i, d (j i) = e i)
    (P : Type) [AddCommGroup P] (C : AddSubmonoid (P × (Fin 3 → ℤ))) (degC : C →+ ℤ)
    (wt : C →+ ℝ) (degA : ℤ)
    (laur : LaurentGradedCompletionData ℂ 2 degA)
    (tgt : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1
      laur.2.2.1 laur.2.2.2.1 C inferInstance degC wt d)

local notation "MZ" => effectiveNumericalCurveClasses Z.over.hom
local notation "Bcenter" => actualZBulkSeriesRing Z AZ hAZ L φ e hφ hunit

set_option cleanup.letToHave false in
/-- The coefficient of a center substitution, with the curve map written by its pushforward
and the Laurent exponent by any function that agrees with it. -/
theorem centerSubstitution_pushforward_coefficient
    (π : MZ →+ C) (ν : MZ →+ ℤ) (A : AlgCat ℂ) (F : Bcenter →+* A)
    (hspec : centerLaurentSeriesSubstitutionSpec Z AZ hAZ L φ e hφ hunit d j hj hd
      C degC wt degA laur tgt π ν A F)
    (push : MZ → P) (hπ : ∀ δ, (π δ).1 = (push δ, 0))
    (lau : MZ → ℤ) (hν : ∀ δ, ν δ = lau δ)
    (f : novikovRing ℂ Z.over (TopologicalSpace.dim Z.over.left) AZ hAZ)
    (y : degreewiseBulkCoordinateCompletion tgt.quotData)
    (hy : HEq (F ((actualNovikovToBulk Z AZ hAZ L φ e hφ hunit).hom f)) y)
    (q : C) (mb : ({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) ×
      Finset {a : {n : ℕ // 0 < n} // Odd (d a)}) (m : ℕ) (k : ℤ)
    {inst : ∀ δ : MZ, Decidable (q.val = (push δ, 0) ∧ mb = (0, ∅) ∧ m = 0 ∧ k = lau δ)} :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    (Function.support fun δ : MZ =>
        @ite ℂ (q.val = (push δ, 0) ∧ mb = (0, ∅) ∧ m = 0 ∧ k = lau δ) (inst δ)
          (f.val.coeff δ) 0).Finite ∧
      laur.2.2.2.2.1.2.2 m k (coneBulkCoefficient tgt q mb y) =
        ∑ᶠ δ : MZ, @ite ℂ (q.val = (push δ, 0) ∧ mb = (0, ∅) ∧ m = 0 ∧ k = lau δ) (inst δ)
          (f.val.coeff δ) 0 := by
  let : CommRing laur.1 := laur.2.1
  let : Algebra ℂ laur.1 := laur.2.2.1
  have key := centerLaurentSeriesSubstitutionSpec_central_coefficient Z AZ hAZ L φ e hφ hunit
    d j hj hd C degC wt degA laur tgt π ν A F hspec f y hy q mb m k
  have hfun : (fun δ : MZ =>
        @ite ℂ (q.val = (push δ, 0) ∧ mb = (0, ∅) ∧ m = 0 ∧ k = lau δ) (inst δ)
          (f.val.coeff δ) 0) =
      fun δ : MZ => @ite ℂ (π δ = q ∧ mb = (0, ∅) ∧ m = 0 ∧ k = ν δ)
        (@instDecidableAnd _ _ (Classical.propDecidable _) inferInstance) (f.val.coeff δ) 0 := by
    funext δ
    have h1 : q.val = (push δ, 0) ↔ π δ = q :=
      ⟨fun h => Subtype.ext ((hπ δ).trans h.symm), fun h => h ▸ hπ δ⟩
    have h2 : k = lau δ ↔ k = ν δ := by rw [hν δ]
    simp only [h1, h2]
    split_ifs <;> rfl
  rw [hfun]
  exact key

set_option cleanup.letToHave false in
/-- The coefficient of a center substitution, read for any presentation of the target completion. -/
theorem centerSubstitution_pushforward_coefficient_of_sigma
    (π : MZ →+ C) (ν : MZ →+ ℤ) (A : AlgCat ℂ) (F : Bcenter →+* A)
    (hspec : centerLaurentSeriesSubstitutionSpec Z AZ hAZ L φ e hφ hunit d j hj hd
      C degC wt degA laur tgt π ν A F)
    (push : MZ → P) (hπ : ∀ δ, (π δ).1 = (push δ, 0))
    (lau : MZ → ℤ) (hν : ∀ δ, ν δ = lau δ)
    (f : novikovRing ℂ Z.over (TopologicalSpace.dim Z.over.left) AZ hAZ)
    (T : Σ (Q : AddSubmonoid (P × (Fin 3 → ℤ))) (degQ : Q →+ ℤ) (eQ : Q →+ ℝ),
      @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1
        laur.2.2.1 laur.2.2.2.1 Q inferInstance degQ eQ d)
    (hT : T = ⟨C, degC, wt, tgt⟩)
    (y : degreewiseBulkCoordinateCompletion T.2.2.2.quotData)
    (hy : HEq (F ((actualNovikovToBulk Z AZ hAZ L φ e hφ hunit).hom f)) y)
    (q : T.1) (mb : ({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) ×
      Finset {a : {n : ℕ // 0 < n} // Odd (d a)}) (m : ℕ) (k : ℤ)
    {inst : ∀ δ : MZ, Decidable (q.val = (push δ, 0) ∧ mb = (0, ∅) ∧ m = 0 ∧ k = lau δ)} :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    (Function.support fun δ : MZ =>
        @ite ℂ (q.val = (push δ, 0) ∧ mb = (0, ∅) ∧ m = 0 ∧ k = lau δ) (inst δ)
          (f.val.coeff δ) 0).Finite ∧
      laur.2.2.2.2.1.2.2 m k (coneBulkCoefficient T.2.2.2 q mb y) =
        ∑ᶠ δ : MZ, @ite ℂ (q.val = (push δ, 0) ∧ mb = (0, ∅) ∧ m = 0 ∧ k = lau δ) (inst δ)
          (f.val.coeff δ) 0 := by
  subst hT
  exact centerSubstitution_pushforward_coefficient Z AZ hAZ L φ e hφ hunit d j hj hd P C degC wt
    degA laur tgt π ν A F hspec push hπ lau hν f y hy q mb m k

end

end HodgeAtoms
