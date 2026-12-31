module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.finite_cone_bulk_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_actual
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_operators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.z_connection_from_homogeneity.scalar_euler
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.v1.curve_support

public section

open CategoryTheory
open scoped TensorProduct Classical

namespace HodgeAtoms

open BlowupCoefficientRings

attribute [local irreducible] coneBulkCoefficient

/-- The scalar Euler equation of a homogeneous series on a finite slice, read in a presentation
by its own completion data. -/
private theorem laurentData_scalar_euler
    {Λ : Type} [AddCommGroup Λ] (du : ℤ) (hdu : du < 0)
    (laur : LaurentGradedCompletionData ℂ 2 du) {d : {k : ℕ // 0 < k} → ℕ}
    {C : AddSubmonoid Λ} {deg : C →+ ℤ} {wt : C →+ ℝ}
    {data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1
      C inferInstance deg wt d}
    {A : AlgCat.{0} ℂ} {τ : TopologicalSpace A} {z a : A} {Q : C → A}
    {b : {k : ℕ // 0 < k} → A}
    (hc : LaurentConeBulkCoordinatesOn du laur C deg wt d data A τ z a Q b)
    (ops : LaurentConeBulkOperators A C d z a Q b)
    (χ : C →+ ℂ) (w : ℂ) (hw : w = (du : ℂ) / 2) (hχ : ∀ c, χ c = (deg c : ℂ) / 2)
    {K : Type} [Fintype K] (e : K ↪ {k : ℕ // 0 < k}) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    ∀ (m : A = coneBulkCompletedAlgebra data),
      (∀ t : A, z * t = t * z) ∧
      ∀ (W : ℤ) (y : coneBulkCompletedAlgebra data),
        y ∈ finiteConeBulkCompletion data (Finset.univ.map e) →
        (∀ c mb p n, laur.presentation.coefficient p n
            (coneBulkCoefficient data c mb y) ≠ 0 →
          2 * (p : ℤ) + n * du + deg c +
            (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1 = W) →
        (ops.zEuler ((eqToIso m).toAlgEquiv.symm y) +
            ops.curveDerivation χ w ((eqToIso m).toAlgEquiv.symm y) +
            ∑ i, (1 - (d (e i) : ℂ) / 2) •
              (b (e i) * ops.bulkDerivative (e i) ((eqToIso m).toAlgEquiv.symm y)) =
          ((W : ℂ) / 2) • (eqToIso m).toAlgEquiv.symm y) ∧
        ((∀ c mb p n, laur.presentation.coefficient p n
            (coneBulkCoefficient data c mb y) ≠ 0 → p = 0) →
          ops.zEuler ((eqToIso m).toAlgEquiv.symm y) = 0) := by
  subst hw
  let : CommRing laur.1 := laur.2.1
  let : Algebra ℂ laur.1 := laur.2.2.1
  intro m
  refine ⟨(presented_z_eq_canonical_and_central laur deg wt d data hc m).2, ?_⟩
  intro W y
  obtain ⟨x, rfl⟩ := (eqToIso m).toAlgEquiv.surjective y
  intro hy hW
  have hs : (eqToIso m).toAlgEquiv.symm ((eqToIso m).toAlgEquiv x) = x :=
    AlgEquiv.symm_apply_apply _ _
  rw [hs]
  exact finiteSlice_scalar_euler du hdu laur C deg wt d data A τ z a Q b hc ops m
    χ hχ e W x hy hW

/-- The scalar Euler equation of a homogeneous series on a finite slice, read in a presentation
by one completion package when the series belongs to an equal package. A series with no positive
power of `z` has zero `z` derivative, and `z` is central in the presentation. -/
theorem laurentPackage_scalar_euler
    {Λ : Type} [AddCommGroup Λ] (du : ℤ) (hdu : du < 0)
    (laur : LaurentGradedCompletionData ℂ 2 du) {d : {k : ℕ // 0 < k} → ℕ}
    {C : AddSubmonoid Λ} {deg : C →+ ℤ} {wt : C →+ ℝ}
    {data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1
      C inferInstance deg wt d}
    {P : Σ (C : AddSubmonoid Λ) (deg : C →+ ℤ) (wt : C →+ ℝ),
      @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1
        C inferInstance deg wt d}
    (hP : ⟨C, deg, wt, data⟩ = P)
    {A : AlgCat.{0} ℂ} {τ : TopologicalSpace A} {z a : A} {Q : C → A}
    {b : {k : ℕ // 0 < k} → A}
    (hc : LaurentConeBulkCoordinatesOn du laur C deg wt d data A τ z a Q b)
    (ops : LaurentConeBulkOperators A C d z a Q b)
    (χ : C →+ ℂ) (w : ℂ) (hw : w = (du : ℂ) / 2) (hχ : ∀ c, χ c = (deg c : ℂ) / 2)
    {K : Type} [Fintype K] (e : K ↪ {k : ℕ // 0 < k}) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    ∀ (m : A = coneBulkCompletedAlgebra P.2.2.2),
      (∀ t : A, z * t = t * z) ∧
      ∀ (W : ℤ) (y : coneBulkCompletedAlgebra P.2.2.2),
        y ∈ finiteConeBulkCompletion P.2.2.2 (Finset.univ.map e) →
        (∀ c mb p n, laur.presentation.coefficient p n
            (coneBulkCoefficient P.2.2.2 c mb y) ≠ 0 →
          2 * (p : ℤ) + n * du + P.2.1 c +
            (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1 = W) →
        (ops.zEuler ((eqToIso m).toAlgEquiv.symm y) +
            ops.curveDerivation χ w ((eqToIso m).toAlgEquiv.symm y) +
            ∑ i, (1 - (d (e i) : ℂ) / 2) •
              (b (e i) * ops.bulkDerivative (e i) ((eqToIso m).toAlgEquiv.symm y)) =
          ((W : ℂ) / 2) • (eqToIso m).toAlgEquiv.symm y) ∧
        ((∀ c mb p n, laur.presentation.coefficient p n
            (coneBulkCoefficient P.2.2.2 c mb y) ≠ 0 → p = 0) →
          ops.zEuler ((eqToIso m).toAlgEquiv.symm y) = 0) := by
  subst hP
  exact laurentData_scalar_euler du hdu laur hc ops χ w hw hχ e

end HodgeAtoms
