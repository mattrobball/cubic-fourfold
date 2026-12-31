module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.BlowUp.AffineBlowUpAlgebra
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.blowup_integral.chart_domain.zero_case
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.blowup_integral.chart_domain.nonzero_case
public import Mathlib.RingTheory.Spectrum.Prime.Defs

public section

/-- For an integral domain `A`, an ideal `I`, and `a ∈ I`, use Hironaka's actual
affine blow-up subalgebra `A[I/a] ⊆ Localization.Away a`. If `a = 0`, its
localization and chart algebra are subsingletons and the chart spectrum is empty.
If `a ≠ 0`, the chart algebra is a domain and its canonical structure map from
`A` is injective. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.blowup_integral.chart_domain"]
theorem HodgeAtoms.affine_blowup_chart_domain
    {A : Type*} [CommRing A] [IsDomain A] (I : Ideal A) (a : A) (haI : a ∈ I) :
    (a = 0 →
      Subsingleton (Localization.Away a) ∧
        Subsingleton (AlgebraicGeometry.affineBlowUpAlgebra I a) ∧
        IsEmpty (PrimeSpectrum (AlgebraicGeometry.affineBlowUpAlgebra I a))) ∧
    (a ≠ 0 →
      IsDomain (AlgebraicGeometry.affineBlowUpAlgebra I a) ∧
        Function.Injective (algebraMap A (AlgebraicGeometry.affineBlowUpAlgebra I a))) := by
  let B : Subalgebra A (Localization.Away a) :=
    AlgebraicGeometry.affineBlowUpAlgebra I a
  have hB : ∀ y, y ∈ B ↔ ∃ n : ℕ, ∃ x ∈ I ^ n,
      y = IsLocalization.mk' (Localization.Away a) x
        (⟨a ^ n, n, rfl⟩ : Submonoid.powers a) := by
    intro y
    change y ∈ AlgebraicGeometry.affineBlowUpAlgebra I a ↔ _
    simpa only [AlgebraicGeometry.awayFrac, Localization.mk_eq_mk'_apply] using
      (AlgebraicGeometry.mem_affineBlowUpAlgebra_iff
        (I := I) (a := a) haI (y := y))
  constructor
  · intro ha
    exact HodgeAtoms.blowupChart_zero_case I a haI B hB ha
  · intro ha0
    exact HodgeAtoms.affine_blowup_algebra_isDomain I a haI ha0 B hB
