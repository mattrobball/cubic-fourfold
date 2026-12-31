module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_actual
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkCompletedAlgebra
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_generators.api

/-!
# The presented curve and bulk coordinates, read in the completion

An algebra identified with a cone-bulk completion carries coordinates `Q`, `b`. The
identification sends them to the canonical images of the curve and bulk generators.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace HodgeAtoms

open BlowupCoefficientRings

/-- An identification of algebras sends a family to the family it is identified with. -/
theorem eqToIso_toAlgEquiv_apply_of_heq {A B : AlgCat.{0} ℂ} (h : A = B) {ι : Type}
    {f : ι → A} {g : ι → B} (hfg : HEq f g) (i : ι) :
    (eqToIso h).toAlgEquiv (f i) = g i := by
  cases h
  cases eq_of_heq hfg
  rfl

set_option cleanup.letToHave false in
/-- The identification of a presented algebra with the cone-bulk completion sends `Q_c` to the
canonical image of the curve generator of `c`, and `b_k` to the canonical image of the bulk
generator with label `k`. -/
theorem LaurentConeBulkCoordinatesOn.curve_and_bulk
    {degA : ℤ} {laur : LaurentGradedCompletionData ℂ 2 degA}
    {C : Type} [AddCommMonoid C] {degC : C →+ ℤ} {wt : C →+ ℝ}
    {d : {a : ℕ // 0 < a} → ℕ}
    {data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1
      laur.2.2.1 laur.2.2.2.1 C inferInstance degC wt d}
    {A : AlgCat.{0} ℂ} (hA : A = @coneBulkCompletedAlgebra ℂ inferInstance laur.1
      laur.2.1 laur.2.2.1 laur.2.2.2.1 C inferInstance degC wt d data)
    {τ : TopologicalSpace A} {z a : A} {Q : C → A} {b : {k : ℕ // 0 < k} → A}
    (hcoords : LaurentConeBulkCoordinatesOn degA laur C degC wt d data A τ z a Q b) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    (∀ c : C, (eqToIso hA).toAlgEquiv (Q c) = degreewiseCompletionCanonicalMap data.quotData
      (((1 : laur.1) ⊗ₜ[ℂ] AddMonoidAlgebra.single c (1 : ℂ)) ⊗ₜ[ℂ] 1)) ∧
    ∀ k, (eqToIso hA).toAlgEquiv (b k) = degreewiseCompletionCanonicalMap data.quotData
      (((1 : laur.1) ⊗ₜ[ℂ] 1) ⊗ₜ[ℂ] natBulkGenerator ℂ d k) := by
  letI : CommRing laur.1 := laur.2.1
  letI : Algebra ℂ laur.1 := laur.2.2.1
  exact ⟨fun c => (eqToIso_toAlgEquiv_apply_of_heq hA hcoords.2.2.2.2.1 c).trans
      (laurentConeBulkGenerators_curve degA laur C degC wt d data c),
    fun k => (eqToIso_toAlgEquiv_apply_of_heq hA hcoords.2.2.2.2.2 k).trans
      (laurentConeBulkGenerators_bulk degA laur C degC wt d data k)⟩

end HodgeAtoms
