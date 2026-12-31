module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkCompletedAlgebra
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_zero_restriction_public.coneBulkZeroRestriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.formal_inversion.coordinate_series.surviving_bulk_coefficient_core
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.formal_inversion.coordinate_series.surviving_bulk_coefficient_transport

public section

open CategoryTheory
open scoped Classical

namespace HodgeAtoms

open BlowupCoefficientRings

set_option cleanup.letToHave false in
/-- An even singleton coefficient after a diagonal substitution commuting with that
derivative is the derivative of the original element evaluated at the origin. -/
@[blueprint "surviving_bulk_coefficient"]
theorem surviving_bulk_coefficient
    (degA : ℤ) (hdegA : degA < 0) (laur : LaurentGradedCompletionData ℂ 2 degA)
    {C : Type} [AddCommMonoid C] (degC : C →+ ℤ) (wt : C →+ ℝ)
    (hwt_pos : ∀ q : C, q ≠ 0 → 0 < wt q)
    {d : {k : ℕ // 0 < k} → ℕ}
    (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1 laur.2.2.1
      laur.2.2.2.1 C inferInstance degC wt d)
    {T : Type} [Ring T] [Algebra ℂ T] [TopologicalSpace T]
    {z a : T} {Q : C → T} {b : {k : ℕ // 0 < k} → T}
    (ops : LaurentConeBulkOperators T C d z a Q b)
    (hcoords : LaurentConeBulkCoordinatesOn degA laur C degC wt d data
      (AlgCat.of ℂ T) inferInstance z a Q b)
    (e : letI : CommRing laur.1 := laur.2.1
      letI : Algebra ℂ laur.1 := laur.2.2.1
      T ≃ₐ[ℂ] coneBulkCompletedAlgebra data)
    (he : letI : CommRing laur.1 := laur.2.1
      letI : Algebra ℂ laur.1 := laur.2.2.1
      ∀ x : T, e x = (eqToIso hcoords.1.symm).toAlgEquiv x)
    (k : {k : ℕ // 0 < k}) (hk : Even (d k))
    (σ : T →ₐ[ℂ] T) {b' : {l : ℕ // 0 < l} → T}
    (hσ : IsBulkFreeSubstitution ops σ b')
    (hb : ∀ l, b' l = 0 ∨ b' l = b l)
    (hcomm : ∀ x, ops.bulkDerivative k (σ x) = σ (ops.bulkDerivative k x))
    (y : T) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    coneBulkCoefficient data 0 (Finsupp.single ⟨k, hk⟩ 1, ∅) (e (σ y)) =
      coneBulkZeroRestriction data (e (ops.bulkDerivative k y)) := by
  letI : CommRing laur.1 := laur.2.1
  letI : Algebra ℂ laur.1 := laur.2.2.1
  letI : TopologicalSpace (degreewiseBulkCoordinateCompletion data.quotData) :=
    degreewiseCompletionTopology data.quotData
  show coneBulkCoefficient data 0 (Finsupp.single ⟨k, hk⟩ 1, ∅) (e (σ y)) =
    coneBulkZeroRestriction data (e (ops.bulkDerivative k y))
  have hcoords' := hcoords
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hcoords'
  rw [he (σ y), he (ops.bulkDerivative k y)]
  exact surviving_bulk_coefficient_transport
    h1 h2 h3 h4 h5 h6 k ops σ hσ hb hcomm
    (coneBulkCoefficient data 0 (Finsupp.single ⟨k, hk⟩ 1, ∅))
    (coneBulkZeroRestriction data)
    (fun opsX σX b'X hσX hbX hcommX y0 =>
      surviving_bulk_coefficient_core degA hdegA laur degC wt hwt_pos data k hk
        opsX σX hσX hbX hcommX y0)
    y

end HodgeAtoms
