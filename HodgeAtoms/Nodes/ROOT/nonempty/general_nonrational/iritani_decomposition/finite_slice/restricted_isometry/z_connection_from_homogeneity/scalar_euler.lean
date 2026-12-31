module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.z_connection_from_homogeneity.bulk_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.sigma_degree_parity
public import HodgeAtoms.Nodes.«def».iritani.finite_cone_bulk_completion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.z_connection_from_homogeneity.euler_identity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.laurent_coefficient_curve_derivation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.z_connection_from_homogeneity.z_derivation_coefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.z_connection_from_homogeneity.bulk_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.euler_intertwining.child1.cone_bulk_z_coefficient_ext.coefficient_separation

public section

open CategoryTheory
open scoped TensorProduct Classical

namespace HodgeAtoms

open BlowupCoefficientRings
/-- On a finite slice the scalar Euler equation sums just over the chosen coordinates.
For a parameter with no positive z powers the z derivative vanishes separately. -/
theorem finiteSlice_scalar_euler
    (degA : ℤ) (hdegA : degA < 0) (laur : LaurentGradedCompletionData ℂ 2 degA)
    (C : Type) [AddCommMonoid C] (degC : C →+ ℤ) (wt : C →+ ℝ)
    (d : {a : ℕ // 0 < a} → ℕ)
    (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1
      laur.2.2.1 laur.2.2.2.1 C inferInstance degC wt d) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    ∀ (A : AlgCat.{0} ℂ) (τ : TopologicalSpace A) (z a : A) (Q : C → A)
      (b : {k : ℕ // 0 < k} → A)
      (_ : LaurentConeBulkCoordinatesOn degA laur C degC wt d data A τ z a Q b)
      (ops : LaurentConeBulkOperators A C d z a Q b)
      (h : A = coneBulkCompletedAlgebra data)
      (χ : C →+ ℂ) (_ : ∀ c, χ c = (degC c : ℂ) / 2)
      {K : Type} [Fintype K] (e : K ↪ {k : ℕ // 0 < k}) (W : ℤ) (x : A),
      (eqToIso h).toAlgEquiv x ∈ finiteConeBulkCompletion data (Finset.univ.map e) →
      let nz (c : C) (mb : ({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) ×
          Finset {a : {n : ℕ // 0 < n} // Odd (d a)}) (p : ℕ) (n : ℤ) :=
        laur.presentation.coefficient p n
          (coneBulkCoefficient data c mb ((eqToIso h).toAlgEquiv x)) ≠ 0
      (∀ c mb p n, nz c mb p n → 2 * (p : ℤ) + n * degA + degC c +
          (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1 = W) →
      (ops.zEuler x + ops.curveDerivation χ ((degA : ℂ) / 2) x +
          ∑ i, (1 - (d (e i) : ℂ) / 2) • (b (e i) * ops.bulkDerivative (e i) x) =
        ((W : ℂ) / 2) • x) ∧
      ((∀ c mb p n, nz c mb p n → p = 0) → ops.zEuler x = 0) := by
  let : CommRing laur.1 := laur.2.1
  let : Algebra ℂ laur.1 := laur.2.2.1
  intro A τ z a Q b hc ops h χ hχ K _ e W x hx nz hw
  let S := Finset.univ.map e
  let ε := (eqToIso h).toAlgEquiv
  constructor
  · have he := laurentConeBulk_euler_identity degA hdegA laur C degC wt d data A τ z a Q b
      hc ops h χ hχ S W x
    unfold S at he
    rw [Finset.sum_map] at he
    apply he
    intro c mb p n hn
    refine ⟨hw c mb p n hn, ?_⟩
    intro k hk
    by_contra hnot
    apply hn
    have hzero := (mem_finiteConeBulkCompletion data S (ε x)).mp hx c mb
    have hz : coneBulkCoefficient data c mb (ε x) = 0 := by
      apply hzero
      exact bulkMult_ne_zero_mem d mb S k hk hnot
    change laur.presentation.coefficient p n (coneBulkCoefficient data c mb (ε x)) = 0
    rw [hz, map_zero]
  · intro h0
    apply ε.injective
    rw [map_zero]
    apply coneBulkCoefficient_separation data
    intro c mb
    apply LaurentCompletionPresentation.eq_zero_of_coefficient laur.2.2.2.2
    intro p n
    refine (LaurentConeBulkOperators.laurentCoefficient_zEuler degA hdegA laur C degC wt d data
      A τ z a Q b hc ops h c mb x p n).trans ?_
    by_cases hn : nz c mb p n
    · rw [h0 c mb p n hn, Nat.cast_zero, zero_mul]
    · exact mul_eq_zero_of_right _ (not_not.mp hn)

end HodgeAtoms
