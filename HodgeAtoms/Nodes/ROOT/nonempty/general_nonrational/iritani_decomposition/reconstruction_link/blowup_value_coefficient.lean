module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkCompletedAlgebra
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient

public section

namespace HodgeAtoms

open CategoryTheory BlowupCoefficientRings

/-- The coefficient of `x^k y^ζ` on the curve class `c`, at bulk degree zero, of an element of the
completed algebra of the blowup. -/
@[blueprint "blowup_value_coefficient"]
noncomputable def blowupValueCoefficient (r : ℕ)
    (C : Type) [AddCommMonoid C] (degC : C →+ ℤ) (wt : C →+ ℝ)
    (d : {k : ℕ // 0 < k} → ℕ)
    (data : ConeBulkCompletionData ℂ (blowupLaurent ℂ (r : ℤ)).1
      (blowupLaurent ℂ (r : ℤ)).2.2.2.1 C degC wt d)
    {A : AlgCat.{0} ℂ} (hA : A = coneBulkCompletedAlgebra data)
    (c : C) (k ζ : ℤ) (y : A) : ℂ :=
  if 0 ≤ ζ then
    (blowupLaurent ℂ (r : ℤ)).2.2.2.2.1.2.2 ζ.toNat k
      (coneBulkCoefficient data c (0, ∅) ((eqToIso hA).toAlgEquiv y)) else 0

theorem blowupValueCoefficient_eq (r : ℕ)
    (C : Type) [AddCommMonoid C] (degC : C →+ ℤ) (wt : C →+ ℝ)
    (d : {k : ℕ // 0 < k} → ℕ)
    (data : ConeBulkCompletionData ℂ (blowupLaurent ℂ (r : ℤ)).1
      (blowupLaurent ℂ (r : ℤ)).2.2.2.1 C degC wt d)
    {A : AlgCat.{0} ℂ} (hA : A = coneBulkCompletedAlgebra data) :
    blowupValueCoefficient r C degC wt d data hA = fun c k ζ y => if 0 ≤ ζ then
      (blowupLaurent ℂ (r : ℤ)).2.2.2.2.1.2.2 ζ.toNat k
        (coneBulkCoefficient data c (0, ∅) ((eqToIso hA).toAlgEquiv y)) else 0 := by
  rfl

end HodgeAtoms
