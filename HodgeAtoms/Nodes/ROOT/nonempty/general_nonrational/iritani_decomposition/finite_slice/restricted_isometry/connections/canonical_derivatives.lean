module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.bulk_divisor_coefficients.concrete_coefficients
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.laurent_coefficient_curve_derivation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.z_connection_from_homogeneity.z_derivation_coefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.laurent_ext

public section
open CategoryTheory
namespace HodgeAtoms
open BlowupCoefficientRings

/-- The three derivations are determined by their coefficients for the
given completion. The presentation is carried across the carrier equality. -/
theorem finiteSlice_canonical_derivatives
    (du : ℤ) (hdu : du < 0) (laur : LaurentGradedCompletionData ℂ 2 du)
    (C : Type) [AddCommMonoid C] (deg : C →+ ℤ) (wt : C →+ ℝ)
    (d : {a : ℕ // 0 < a} → ℕ)
    (data : @ConeBulkCompletionData ℂ _ laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1 C _ deg wt d) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    letI : TopologicalSpace (degreewiseBulkCoordinateCompletion data.quotData) :=
      degreewiseCompletionTopology data.quotData
    let G := laurentConeBulkGenerators du laur C deg wt d data
    ∀ (T : LaurentConeBulkOperators (coneBulkCompletedAlgebra data) C d G.1 G.2.1 G.2.2.1 G.2.2.2)
      (A : AlgCat.{0} ℂ) (τ : TopologicalSpace A) (z a : A) (Q : C → A)
      (b : {k : ℕ // 0 < k} → A)
      (_ : LaurentConeBulkCoordinatesOn du laur C deg wt d data A τ z a Q b)
      (ops : LaurentConeBulkOperators A C d z a Q b) (h : A = coneBulkCompletedAlgebra data),
      let e := (eqToIso h).toAlgEquiv
      (∀ k x, e (ops.bulkDerivative k x) = T.bulkDerivative k (e x)) ∧
      (∀ χ w x, e (ops.curveDerivation χ w x) = T.curveDerivation χ w (e x)) ∧
      ∀ x, e (ops.zEuler x) = T.zEuler (e x) := by
  let _ : CommRing laur.1 := laur.2.1
  let _ : Algebra ℂ laur.1 := laur.2.2.1
  let _ : TopologicalSpace (degreewiseBulkCoordinateCompletion data.quotData) :=
    degreewiseCompletionTopology data.quotData
  intro G T A τ z a Q b hc ops h e
  have hG : LaurentConeBulkCoordinatesOn du laur C deg wt d data (coneBulkCompletedAlgebra data)
      (degreewiseCompletionTopology data.quotData) G.1 G.2.1 G.2.2.1 G.2.2.2 :=
    ⟨rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · intro k x
    refine coneBulk_eq_of_laurentCoefficient laur data _ _ fun β ν p n => ?_
    have H := coneBulkCoefficient_bulkDerivative_eq du hdu laur C deg wt d data
    exact congrArg (laur.presentation.coefficient p n)
      ((H A τ z a Q b hc ops h k β ν x).trans
        (H _ _ _ _ _ _ hG T rfl k β ν (e x)).symm)
  · intro χ w x
    refine coneBulk_eq_of_laurentCoefficient laur data _ _ fun β ν p n => ?_
    have H := LaurentConeBulkOperators.laurentCoefficient_curveDerivation du hdu laur C deg wt d data
    exact (H A τ z a Q b hc ops h χ w β ν x p n).trans
      (H _ _ _ _ _ _ hG T rfl χ w β ν (e x) p n).symm
  · intro x
    refine coneBulk_eq_of_laurentCoefficient laur data _ _ fun β ν p n => ?_
    have H := LaurentConeBulkOperators.laurentCoefficient_zEuler du hdu laur C deg wt d data
    exact (H A τ z a Q b hc ops h β ν x p n).trans
      (H _ _ _ _ _ _ hG T rfl β ν (e x) p n).symm

end HodgeAtoms
