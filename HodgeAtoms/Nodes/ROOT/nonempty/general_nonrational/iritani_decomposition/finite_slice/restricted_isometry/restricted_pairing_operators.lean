module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.sigma_chain_rule
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_operators.coefficients
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.laurent_ext
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_graded_completion_public.coneBulkGradedCompletion

public section

open CategoryTheory
open scoped TensorProduct Classical

namespace HodgeAtoms

open BlowupCoefficientRings

/-- A linear map on a cone-bulk completion with the coefficient formula of `z ↦ -z` is the
canonical reflection algebra map, and one with the coefficient formula of the odd-coordinate sign
is the canonical parity algebra map. They are therefore multiplicative, fix `1`, and commute. -/
theorem coneBulkSigns_eq_canonical
    {du : ℤ} (hdu : du < 0) (laur : LaurentGradedCompletionData ℂ 2 du)
    (hlaur : laur = laurentGradedCompletion ℂ 2 (by decide) du hdu)
    {C : Type} [AddCommMonoid C] (degC : C →+ ℤ) (wt : C →+ ℝ)
    (hwt : ∀ c, 0 ≤ wt c) {d : {a : ℕ // 0 < a} → ℕ}
    (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1
      C inferInstance degC wt d)
    (hdata : data = @coneBulkGradedCompletion ℂ inferInstance laur.1 laur.2.1 laur.2.2.1
      laur.2.2.2.1 laur.2.2.2.2.2.1 laur.2.2.2.2.2.2.1 laur.2.2.2.2.2.2.2.2.1
      C inferInstance degC wt hwt d) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    letI : TopologicalSpace (degreewiseBulkCoordinateCompletion data.quotData) :=
      degreewiseCompletionTopology data.quotData
    let ops := canonicalLaurentConeBulkOperators du hdu laur hlaur C degC wt hwt d data hdata
    ∀ (Z P : coneBulkCompletedAlgebra data →ₗ[ℂ] coneBulkCompletedAlgebra data),
      (∀ (x : coneBulkCompletedAlgebra data) (c : C)
        (mb : ({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) ×
          Finset {a : {n : ℕ // 0 < n} // Odd (d a)}) (p : ℕ) (n : ℤ),
        LaurentCompletionPresentation.coefficient laur.2.2.2.2 p n
          (coneBulkCoefficient data c mb (Z x)) =
        (-1 : ℂ) ^ p * LaurentCompletionPresentation.coefficient laur.2.2.2.2 p n
          (coneBulkCoefficient data c mb x)) →
      (∀ (x : coneBulkCompletedAlgebra data) (c : C)
        (mb : ({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) ×
          Finset {a : {n : ℕ // 0 < n} // Odd (d a)}) (p : ℕ) (n : ℤ),
        LaurentCompletionPresentation.coefficient laur.2.2.2.2 p n
          (coneBulkCoefficient data c mb (P x)) =
        (-1 : ℂ) ^ mb.2.card * LaurentCompletionPresentation.coefficient laur.2.2.2.2 p n
          (coneBulkCoefficient data c mb x)) →
      Z = ops.reflect.toLinearMap ∧ P = ops.parity.toLinearMap ∧
        (∀ x y, Z (x * y) = Z x * Z y) ∧
        (∀ x y, P (x * y) = P x * P y) ∧
        Z 1 = 1 ∧ P 1 = 1 ∧
        (∀ x, P (Z x) = Z (P x)) := by
  letI : CommRing laur.1 := laur.2.1
  letI : Algebra ℂ laur.1 := laur.2.2.1
  letI : TopologicalSpace (degreewiseBulkCoordinateCompletion data.quotData) :=
    degreewiseCompletionTopology data.quotData
  classical
  dsimp only
  intro Z P hZ hP
  let ops := canonicalLaurentConeBulkOperators du hdu laur hlaur C degC wt hwt d data hdata
  let Gens := laurentConeBulkGenerators du laur C degC wt d data
  have hcoords : LaurentConeBulkCoordinatesOn du laur C degC wt d data
      (coneBulkCompletedAlgebra data) (degreewiseCompletionTopology data.quotData)
      Gens.1 Gens.2.1 Gens.2.2.1 Gens.2.2.2 := by
    refine ⟨?_, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩
    rfl
  obtain ⟨rho, hrho_coeff, hrho_ops⟩ :=
    exists_coneBulkCoefficient_reflection du hdu laur C degC wt d data
      (coneBulkCompletedAlgebra data) (degreewiseCompletionTopology data.quotData)
      Gens.1 Gens.2.1 Gens.2.2.1 Gens.2.2.2 hcoords ops rfl
  have hZeq : Z = ops.reflect.toLinearMap := by
    apply LinearMap.ext
    intro x
    apply coneBulk_eq_of_laurentCoefficient laur data (Z x) (ops.reflect x)
    intro c mb p n
    have hz := hZ x c mb p n
    have h2 := hrho_ops c mb x
    have h2' : coneBulkCoefficient data c mb (ops.reflect x) =
        rho (coneBulkCoefficient data c mb x) := by
      simpa using h2
    have hr := hrho_coeff p n (coneBulkCoefficient data c mb x)
    calc laur.presentation.coefficient p n (coneBulkCoefficient data c mb (Z x))
        = (-1 : ℂ) ^ p * laur.presentation.coefficient p n
            (coneBulkCoefficient data c mb x) := hz
      _ = laur.presentation.coefficient p n (rho (coneBulkCoefficient data c mb x)) :=
          hr.symm
      _ = laur.presentation.coefficient p n
            (coneBulkCoefficient data c mb (ops.reflect x)) :=
          congrArg (laur.presentation.coefficient p n) h2'.symm
  have hPeq : P = ops.parity.toLinearMap := by
    apply LinearMap.ext
    intro x
    apply coneBulk_eq_of_laurentCoefficient laur data (P x) (ops.parity x)
    intro c mb p n
    have hp := hP x c mb p n
    have h2 := congrArg (laur.presentation.coefficient p n)
      (coneBulkCoefficient_parity du hdu laur C degC wt d data
        (coneBulkCompletedAlgebra data) (degreewiseCompletionTopology data.quotData)
        Gens.1 Gens.2.1 Gens.2.2.1 Gens.2.2.2 hcoords ops rfl c mb x)
    have h2' : laur.presentation.coefficient p n
        (coneBulkCoefficient data c mb (ops.parity x)) =
        (-1 : ℂ) ^ mb.2.card * laur.presentation.coefficient p n
          (coneBulkCoefficient data c mb x) := by
      simpa [smul_eq_mul] using h2
    calc laur.presentation.coefficient p n (coneBulkCoefficient data c mb (P x))
        = (-1 : ℂ) ^ mb.2.card * laur.presentation.coefficient p n
            (coneBulkCoefficient data c mb x) := hp
      _ = laur.presentation.coefficient p n
            (coneBulkCoefficient data c mb (ops.parity x)) := h2'.symm
  have hZmul : ∀ x y, Z (x * y) = Z x * Z y := by
    intro x y
    rw [hZeq]
    exact map_mul ops.reflect x y
  have hPmul : ∀ x y, P (x * y) = P x * P y := by
    intro x y
    rw [hPeq]
    exact map_mul ops.parity x y
  have hZone : Z 1 = 1 := by
    rw [hZeq]
    exact map_one ops.reflect
  have hPone : P 1 = 1 := by
    rw [hPeq]
    exact map_one ops.parity
  have hPZ : ∀ x, P (Z x) = Z (P x) := by
    intro x
    apply coneBulk_eq_of_laurentCoefficient laur data (P (Z x)) (Z (P x))
    intro c mb p n
    rw [hP (Z x) c mb p n, hZ x c mb p n, hZ (P x) c mb p n, hP x c mb p n]
    ring
  exact ⟨hZeq, hPeq, hZmul, hPmul, hZone, hPone, hPZ⟩

end HodgeAtoms
