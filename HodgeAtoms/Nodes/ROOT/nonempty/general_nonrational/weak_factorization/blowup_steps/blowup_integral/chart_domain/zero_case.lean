module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Basic

public section

/-- Let `A` be an integral domain, `I` an ideal, `a ∈ I`, and `B = A[I/a]` the
`A`-subalgebra of `A_a` of fractions `x / a ^ n` with `x ∈ I ^ n`. If `a = 0`, then
`A_a` and `B` are the zero ring and `Spec B` is empty. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.blowup_integral.chart_domain.zero_case"]
theorem HodgeAtoms.blowupChart_zero_case
    {A : Type*} [CommRing A] [IsDomain A] (I : Ideal A) (a : A) (haI : a ∈ I)
    (B : Subalgebra A (Localization.Away a))
    (hB : ∀ z, z ∈ B ↔ ∃ n : ℕ, ∃ x ∈ I ^ n,
      z = IsLocalization.mk' (Localization.Away a) x (⟨a ^ n, n, rfl⟩ : Submonoid.powers a))
    (ha : a = 0) :
    Subsingleton (Localization.Away a) ∧ Subsingleton B ∧ IsEmpty (PrimeSpectrum B) := by
  have h0 : (0 : A) ∈ Submonoid.powers a := ⟨1, by simp [ha]⟩
  have hL : Subsingleton (Localization.Away a) :=
    (IsLocalization.subsingleton_iff (M := Submonoid.powers a)).mpr h0
  have hBsub : Subsingleton B := by
    refine ⟨fun x y => Subtype.ext (Subsingleton.elim (x : Localization.Away a) y)⟩
  -- `B` is described by its fractions; `a ∈ I` places `a / a` in `B`.
  have _hmem : IsLocalization.mk' (Localization.Away a) a
      (⟨a ^ 1, 1, rfl⟩ : Submonoid.powers a) ∈ B :=
    (hB _).mpr ⟨1, a, by simpa using haI, rfl⟩
  exact ⟨hL, hBsub, PrimeSpectrum.isEmpty_iff_subsingleton.mpr hBsub⟩
