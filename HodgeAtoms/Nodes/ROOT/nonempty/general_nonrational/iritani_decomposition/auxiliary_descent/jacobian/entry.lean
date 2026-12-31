module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkCompletedAlgebra
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_zero_restriction_public.coneBulkZeroRestriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.origin_jets.coefficient

public section

open CategoryTheory
open scoped Classical

namespace HodgeAtoms

open BlowupCoefficientRings

set_option cleanup.letToHave false in
/-- The Laurent coefficients of the zero restriction of a bulk derivative are the coefficients
at curve class zero and the single bulk monomial, read through a given identification of the
coefficient algebra with the completed algebra. -/
theorem iritaniJacobianEntry
    (degA : ℤ) (hdegA : degA < 0) (laur : LaurentGradedCompletionData ℂ 2 degA)
    {C : Type} [AddCommMonoid C] (degC : C →+ ℤ) (wt : C →+ ℝ)
    (hpos : ∀ q : C, q ≠ 0 → 0 < wt q)
    {d : {k : ℕ // 0 < k} → ℕ}
    (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1 laur.2.2.1
      laur.2.2.2.1 C inferInstance degC wt d)
    {T : AlgCat.{0} ℂ} (τ : TopologicalSpace T)
    {z a : T} {Q : C → T} {b : {k : ℕ // 0 < k} → T}
    (ops : LaurentConeBulkOperators T C d z a Q b)
    (hcoords : LaurentConeBulkCoordinatesOn degA laur C degC wt d data T τ z a Q b)
    (h : letI : CommRing laur.1 := laur.2.1
      letI : Algebra ℂ laur.1 := laur.2.2.1
      T = coneBulkCompletedAlgebra data)
    (k : {k : ℕ // 0 < k}) (y : T) (m : ℕ) (n : ℤ) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    laur.2.2.2.2.1.2.2 m n
        (coneBulkZeroRestriction data ((eqToIso h).toAlgEquiv (ops.bulkDerivative k y))) =
      laur.2.2.2.2.1.2.2 m n (coneBulkCoefficient data 0
        (if h : Even (d k) then (Finsupp.single ⟨k, h⟩ 1, ∅)
         else (0, {⟨k, Nat.not_even_iff_odd.mp h⟩})) ((eqToIso h).toAlgEquiv y)) := by
  letI : CommRing laur.1 := laur.2.1
  letI : Algebra ℂ laur.1 := laur.2.2.1
  exact congrArg (laur.2.2.2.2.1.2.2 m n)
    (coneBulkZeroRestriction_bulkDerivative_eq_coefficient degA hdegA laur degC wt hpos data
      ops hcoords (eqToIso h).toAlgEquiv (fun _ => rfl) k y)

end HodgeAtoms
