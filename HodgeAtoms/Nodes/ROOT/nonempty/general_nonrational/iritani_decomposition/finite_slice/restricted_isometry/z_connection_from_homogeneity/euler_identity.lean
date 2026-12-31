module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.z_connection_from_homogeneity.bulk_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.sigma_degree_parity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.laurent_coefficient_curve_derivation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.z_connection_from_homogeneity.z_derivation_coefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.z_connection_from_homogeneity.bulk_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.euler_intertwining.child1.cone_bulk_z_coefficient_ext.coefficient_separation

public section

open CategoryTheory
open scoped TensorProduct Classical

namespace HodgeAtoms

open BlowupCoefficientRings

/-- Euler identity: on an element of total degree `W` whose monomials contain only bulk
coordinates in the finite set `S`, the `z`-derivation, the curve derivation with half the
degrees and the weighted bulk derivatives add up to multiplication by `W / 2`. -/
theorem laurentConeBulk_euler_identity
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
      (S : Finset {k : ℕ // 0 < k}) (W : ℤ) (x : A),
      (∀ (c : C) (mb : ({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) ×
          Finset {a : {n : ℕ // 0 < n} // Odd (d a)}) (p : ℕ) (n : ℤ),
        LaurentCompletionPresentation.coefficient laur.2.2.2.2 p n
            (coneBulkCoefficient data c mb ((eqToIso h).toAlgEquiv x)) ≠ 0 →
          2 * (p : ℤ) + n * degA + degC c +
              (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1 = W ∧
            ∀ k, bulkMult d k mb ≠ 0 → k ∈ S) →
      ops.zEuler x + ops.curveDerivation χ ((degA : ℂ) / 2) x +
          ∑ k ∈ S, (1 - (d k : ℂ) / 2) • (b k * ops.bulkDerivative k x) =
        ((W : ℂ) / 2) • x := by
  classical
  letI : CommRing laur.1 := laur.2.1
  letI : Algebra ℂ laur.1 := laur.2.2.1
  intro A τ z a Q b hc ops h χ hχ S W x hx
  let e : A ≃ₐ[ℂ] coneBulkCompletedAlgebra data := (eqToIso h).toAlgEquiv
  apply e.injective
  rw [← sub_eq_zero]
  apply coneBulkCoefficient_separation data
  intro c mb
  rw [map_sub]
  apply LaurentCompletionPresentation.eq_zero_of_coefficient laur.2.2.2.2
  intro p n
  rw [map_sub, sub_eq_zero]
  let X : ℂ := LaurentCompletionPresentation.coefficient laur.2.2.2.2 p n
    (coneBulkCoefficient data c mb (e x))
  have hz : LaurentCompletionPresentation.coefficient laur.2.2.2.2 p n
      (coneBulkCoefficient data c mb (e (ops.zEuler x))) = (p : ℂ) * X :=
    LaurentConeBulkOperators.laurentCoefficient_zEuler degA hdegA laur C degC wt d data
      A τ z a Q b hc ops h c mb x p n
  have hcurve : LaurentCompletionPresentation.coefficient laur.2.2.2.2 p n
      (coneBulkCoefficient data c mb
        (e (ops.curveDerivation χ ((degA : ℂ) / 2) x))) =
      (χ c + (n : ℂ) * ((degA : ℂ) / 2)) * X :=
    LaurentConeBulkOperators.laurentCoefficient_curveDerivation degA hdegA laur C degC wt d
      data A τ z a Q b hc ops h χ ((degA : ℂ) / 2) c mb x p n
  have hbulk : ∀ k : {k : ℕ // 0 < k},
      LaurentCompletionPresentation.coefficient laur.2.2.2.2 p n
        (coneBulkCoefficient data c mb
          (e ((1 - (d k : ℂ) / 2) • (b k * ops.bulkDerivative k x)))) =
      ((1 - (d k : ℂ) / 2) * (bulkMult d k mb : ℂ)) * X := by
    intro k
    rw [map_smul e, map_smul (coneBulkCoefficient data c mb),
      map_smul (LaurentCompletionPresentation.coefficient laur.2.2.2.2 p n), smul_eq_mul]
    have hbd := coneBulkCoefficient_mul_bulkDerivative_explicit degA hdegA laur C degC wt d
      data A τ z a Q b hc ops h k c mb x
    rw [hbd, map_smul (LaurentCompletionPresentation.coefficient laur.2.2.2.2 p n),
      smul_eq_mul]
    ring
  have hR : LaurentCompletionPresentation.coefficient laur.2.2.2.2 p n
      (coneBulkCoefficient data c mb (e (((W : ℂ) / 2) • x))) =
      ((W : ℂ) / 2) * X := by
    rw [map_smul e, map_smul (coneBulkCoefficient data c mb),
      map_smul (LaurentCompletionPresentation.coefficient laur.2.2.2.2 p n), smul_eq_mul]
  have hL : LaurentCompletionPresentation.coefficient laur.2.2.2.2 p n
      (coneBulkCoefficient data c mb
        (e (ops.zEuler x + ops.curveDerivation χ ((degA : ℂ) / 2) x +
          ∑ k ∈ S, (1 - (d k : ℂ) / 2) • (b k * ops.bulkDerivative k x)))) =
      (p : ℂ) * X + (χ c + (n : ℂ) * ((degA : ℂ) / 2)) * X +
        ∑ k ∈ S, ((1 - (d k : ℂ) / 2) * (bulkMult d k mb : ℂ)) * X := by
    rw [map_add e, map_add e, map_sum e,
      map_add (coneBulkCoefficient data c mb), map_add (coneBulkCoefficient data c mb),
      map_sum (coneBulkCoefficient data c mb),
      map_add (LaurentCompletionPresentation.coefficient laur.2.2.2.2 p n),
      map_add (LaurentCompletionPresentation.coefficient laur.2.2.2.2 p n),
      map_sum (LaurentCompletionPresentation.coefficient laur.2.2.2.2 p n),
      hz, hcurve]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    exact hbulk k
  rw [hL, hR]
  by_cases hX : X = 0
  · simp [hX]
  · obtain ⟨hdeg, hS⟩ := hx c mb p n hX
    have hsum := monomialBidegree_fst_eq_sum_bulkMult d S mb hS
    have hcast : ((CountableSuperPolynomialAlgebra.monomialBidegree d mb).1 : ℂ) =
        ∑ k ∈ S, (2 - (d k : ℂ)) * (bulkMult d k mb : ℂ) := by
      rw [hsum, Int.cast_sum]
      apply Finset.sum_congr rfl
      intro k hk
      push_cast
      ring
    have hsumc : ∑ k ∈ S, (1 - (d k : ℂ) / 2) * (bulkMult d k mb : ℂ) =
        (1 / 2) * ∑ k ∈ S, (2 - (d k : ℂ)) * (bulkMult d k mb : ℂ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      ring
    have hdegC : (2 * (p : ℂ) + (n : ℂ) * (degA : ℂ) + (degC c : ℂ) +
        ((CountableSuperPolynomialAlgebra.monomialBidegree d mb).1 : ℂ)) = (W : ℂ) := by
      have hcastdeg := congrArg (fun z : ℤ => (z : ℂ)) hdeg
      push_cast at hcastdeg
      exact hcastdeg
    have hbracket : (p : ℂ) + (χ c + (n : ℂ) * ((degA : ℂ) / 2)) +
        ∑ k ∈ S, (1 - (d k : ℂ) / 2) * (bulkMult d k mb : ℂ) = (W : ℂ) / 2 := by
      rw [hχ c, hsumc, ← hcast, ← hdegC]
      ring
    have hfactor : (p : ℂ) * X + (χ c + (n : ℂ) * ((degA : ℂ) / 2)) * X +
        ∑ k ∈ S, ((1 - (d k : ℂ) / 2) * (bulkMult d k mb : ℂ)) * X =
        ((p : ℂ) + (χ c + (n : ℂ) * ((degA : ℂ) / 2)) +
          ∑ k ∈ S, (1 - (d k : ℂ) / 2) * (bulkMult d k mb : ℂ)) * X := by
      conv_rhs => rw [add_mul, add_mul, Finset.sum_mul]
    rw [hfactor, hbracket]

end HodgeAtoms
