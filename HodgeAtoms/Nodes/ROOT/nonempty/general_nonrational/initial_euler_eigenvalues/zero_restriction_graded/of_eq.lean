module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkCompletedAlgebra
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_actual
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsActualConeBulkStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsConeBulkCoefficientLimit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_zero_restriction_public.coneBulkZeroRestriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.zero_restriction_graded

public section

open CategoryTheory

namespace HodgeAtoms

open BlowupCoefficientRings

set_option cleanup.letToHave false in
/-- Let `A` be an algebra equal to a completed Laurent cone-and-bulk algebra, with the actual
gradings. If `x` has degree `w` and its coefficients lie in a given submodule, then its
restriction to `Q = b = 0` has degree `w` and lies in that submodule. -/
theorem coneBulkZeroRestriction_mem_of_degree_of_eq
    (degA : ℤ) (laur : LaurentGradedCompletionData ℂ 2 degA)
    (C : Type) [AddCommMonoid C] (degC : C →+ ℤ) (wt : C →+ ℝ)
    (d : {a : ℕ // 0 < a} → ℕ)
    (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1
      laur.2.2.1 laur.2.2.2.1 C inferInstance degC wt d)
    {A : AlgCat.{0} ℂ} (hA : A = @coneBulkCompletedAlgebra ℂ inferInstance laur.1
      laur.2.1 laur.2.2.1 laur.2.2.2.1 C inferInstance degC wt d data)
    (grading : ℤ × ZMod 2 → Submodule ℂ A) (𝒜 : ZMod 2 → Submodule ℂ A) (F : ℕ → Ideal A)
    (hstruct : letI : CommRing laur.1 := laur.2.1
      letI : Algebra ℂ laur.1 := laur.2.2.1
      IsActualConeBulkStructure data (eqToIso hA).toAlgEquiv grading 𝒜 F)
    (S₀ : letI : CommRing laur.1 := laur.2.1
      letI : Algebra ℂ laur.1 := laur.2.2.1
      Submodule ℂ laur.1)
    (w : ℤ) (x : A)
    (hx : x ∈ ⨆ p : ZMod 2, grading (w, p))
    (hS₀ : letI : CommRing laur.1 := laur.2.1
      letI : Algebra ℂ laur.1 := laur.2.2.1
      IsConeBulkCoefficientLimit data (eqToIso hA).toAlgEquiv S₀ x) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    coneBulkZeroRestriction data ((eqToIso hA).toAlgEquiv x) ∈ laur.2.2.2.1 w ∧
      coneBulkZeroRestriction data ((eqToIso hA).toAlgEquiv x) ∈ S₀ := by
  let : CommRing laur.1 := laur.2.1
  let : Algebra ℂ laur.1 := laur.2.2.1
  exact coneBulkZeroRestriction_mem_of_degree data (eqToIso hA).toAlgEquiv grading 𝒜 F
    hstruct S₀ w x hx hS₀

end HodgeAtoms
