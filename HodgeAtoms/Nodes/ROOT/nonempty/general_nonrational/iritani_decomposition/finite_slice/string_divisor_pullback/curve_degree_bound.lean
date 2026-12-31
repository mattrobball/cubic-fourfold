module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsActualConeBulkStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkCompletedAlgebra
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.string_divisor_pullback.curve_transport

public section
open CategoryTheory
open scoped TensorProduct
namespace HodgeAtoms
open BlowupCoefficientRings

set_option quotPrecheck false
set_option cleanup.letToHave false

-- Elaborate the canonical tensor over an arbitrary cone, so the ring and
-- algebra instances agree with the coefficient criterion.
local notation "canonicalTerm" =>
  (fun {degA : ℤ} (L : LaurentGradedCompletionData ℂ 2 degA)
      {M : Type} [AddCommMonoid M] (Q : AddSubmonoid M)
      (degM : Q →+ ℤ) (wt : Q →+ ℝ) (d : {a : ℕ // 0 < a} → ℕ) =>
    letI : CommRing L.carrier := L.commRing
    letI : Algebra ℂ L.carrier := L.algebra
    fun (data : ConeBulkCompletionData ℂ L.carrier L.grading Q degM wt d)
        (a : Q) (n : ℤ) =>
      degreewiseCompletionCanonicalMap data.quotData
        ((L.presentation.polynomialMap (LaurentPolynomial.T n) ⊗ₜ[ℂ]
          AddMonoidAlgebra.single a (1 : ℂ)) ⊗ₜ[ℂ] 1))

/-- Assume finite weight sublevels after imposing an upper bound on the degree.
Then only finitely many indices of any fixed degree survive a filtration cutoff. -/
theorem finite_curveImages_of_degree_bound
    {degA : ℤ} {laur : LaurentGradedCompletionData ℂ 2 degA}
    {M : Type} [AddCommMonoid M] {C : AddSubmonoid M} {degC : C →+ ℤ} {wt : C →+ ℝ}
    {d : {a : ℕ // 0 < a} → ℕ}
    {data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1
      laur.2.2.1 laur.2.2.2.1 C inferInstance degC wt d}
    {A : AlgCat.{0} ℂ} (hA : A = @coneBulkCompletedAlgebra ℂ inferInstance laur.1
      laur.2.1 laur.2.2.1 laur.2.2.2.1 C inferInstance degC wt d data)
    (hneg : degA < 0) (grading : ℤ × ZMod 2 → Submodule ℂ A)
    (𝒜 : ZMod 2 → Submodule ℂ A) (F : ℕ → Ideal A)
    (hG :
      letI : CommRing laur.1 := laur.2.1
      letI : Algebra ℂ laur.1 := laur.2.2.1
      IsActualConeBulkStructure data
        ((fun {A B : AlgCat ℂ} (i : A ≅ B) => (i.toAlgEquiv : A ≃ₐ[ℂ] B)) (eqToIso hA))
        grading 𝒜 F)
    (hw : ∀ B : ℝ, {k | wt k < B}.Finite)
    {I : Type*} (Q : I → A) (D : I → ℤ)
    (hv : ∀ i,
      letI : CommRing laur.1 := laur.2.1
      letI : Algebra ℂ laur.1 := laur.2.2.1
      let eTgt : A ≃ₐ[ℂ] coneBulkCompletedAlgebra data :=
        ((fun {A B : AlgCat ℂ} (i : A ≅ B) => (i.toAlgEquiv : A ≃ₐ[ℂ] B)) (eqToIso hA))
      ∃ (k : C) (n : ℤ), Q i = eTgt.symm (canonicalTerm laur C degC wt d data k n) ∧
        degC k + n * degA = D i)
    (hf : ∀ (ex : I → M × ℤ) (hl : ∀ i, (ex i).1 ∈ C)
      (y : I → @coneBulkCompletedAlgebra ℂ inferInstance laur.1 laur.2.1 laur.2.2.1
        laur.2.2.2.1 C inferInstance degC wt d data),
      (∀ i, HEq (Q i) (y i)) →
      (∀ i, letI : CommRing laur.1 := laur.2.1
            letI : Algebra ℂ laur.1 := laur.2.2.1
            laur.presentation.coefficient 0 (ex i).2
              (coneBulkCoefficient data ⟨(ex i).1, hl i⟩ (0, ∅) (y i)) ≠ 0) →
      ∀ (β : C) (n : ℤ), {i | (∃ k : C, k.val = (ex i).1 ∧ wt k ≤ wt β) ∧ D i ≤ n}.Finite) (n : ℤ) :
    (∀ i, Q i ∈ grading (D i, 0)) ∧ ∀ m, {i | Q i ∉ F m ∧ D i = n}.Finite := by
  have h := finite_curveImages_of_transport (laur := laur) (data := data)
    hA hneg grading 𝒜 F hG hw Q D (fun i => D i ≤ n) hv
    (fun ex hl y hy hne β => hf ex hl y hy hne β n)
  exact ⟨h.1, fun m => (h.2 m).subset fun _ hi => ⟨hi.1, le_of_eq hi.2⟩⟩

end HodgeAtoms
