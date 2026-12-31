module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.Localization.Integral

public section

/-- Stacks Project, Lemma 10.70.10 (Tag 052R): for a domain `A`, an ideal `I` and a nonzero
`a ∈ I`, the affine blowup algebra `A[I/a]` — the `A`-subalgebra `B` of `A_a` whose elements are
exactly the fractions `x / a ^ n` with `x ∈ I ^ n` — is a domain, and `A → A[I/a]` is injective. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.blowup_integral.chart_domain.nonzero_case"]
theorem HodgeAtoms.affine_blowup_algebra_isDomain
    {A : Type*} [CommRing A] [IsDomain A] (I : Ideal A) (a : A) (_ha : a ∈ I) (ha0 : a ≠ 0)
    (B : Subalgebra A (Localization.Away a))
    (_hB : ∀ y, y ∈ B ↔ ∃ (n : ℕ) (x : A), x ∈ I ^ n ∧
      y = IsLocalization.mk' (Localization.Away a) x (⟨a ^ n, n, rfl⟩ : Submonoid.powers a)) :
    IsDomain B ∧ Function.Injective (algebraMap A B) := by
  -- `A → A_a` is injective: the powers of `a ≠ 0` are nonzerodivisors in the domain `A`
  have hinj : Function.Injective (algebraMap A (Localization.Away a)) :=
    IsLocalization.injective (Localization.Away a)
      (powers_le_nonZeroDivisors_of_noZeroDivisors ha0)
  have : IsDomain (Localization.Away a) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors ha0)
  refine ⟨inferInstance, ?_⟩
  intro x y hxy
  apply hinj
  have := congrArg (fun z : B => (z : Localization.Away a)) hxy
  simpa using this
