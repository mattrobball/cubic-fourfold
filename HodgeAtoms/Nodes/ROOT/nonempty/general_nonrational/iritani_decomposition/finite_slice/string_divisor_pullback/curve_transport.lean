module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsActualConeBulkStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkCompletedAlgebra
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.string_divisor_pullback.curve_image_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.transport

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

/-- The finite coefficient fiber criterion over an identified coefficient algebra.
The weight bound may be restricted to a predicate on the source classes. -/
theorem finite_curveImages_of_transport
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
    {I : Type*} (Q : I → A) (D : I → ℤ) (P : I → Prop)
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
      ∀ β : C, {i | (∃ k : C, k.val = (ex i).1 ∧ wt k ≤ wt β) ∧ P i}.Finite) :
    (∀ i, Q i ∈ grading (D i, 0)) ∧ ∀ m, {i | Q i ∉ F m ∧ P i}.Finite := by
  let := laur.commRing
  let := laur.algebra
  let e : A ≃ₐ[ℂ] coneBulkCompletedAlgebra data :=
    ((fun {A B : AlgCat ℂ} (i : A ≅ B) => (i.toAlgEquiv : A ≃ₐ[ℂ] B)) (eqToIso hA))
  refine finite_curveImages_of_coefficient_fibers hneg laur data e grading 𝒜 F hG hw Q D P hv ?_
  intro κ ν hne β
  have h := hf (fun i => ((κ i).val, ν i)) (fun i => (κ i).property)
    (fun i => e (Q i)) (fun i => heq_eqToIso_toAlgEquiv hA (Q i)) hne β
  refine h.subset ?_
  rintro i ⟨he, hp⟩
  exact ⟨⟨β, congrArg Subtype.val he.symm, le_rfl⟩, hp⟩

end HodgeAtoms
