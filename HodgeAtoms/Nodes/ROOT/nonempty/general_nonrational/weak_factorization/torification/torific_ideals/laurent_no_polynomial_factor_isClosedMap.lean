module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.Spectrum.Prime.Topology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.laurent_range_spec_closedMap
import TauCeti.Algebra.Polynomial.Laurent.Polynomial

public noncomputable section

namespace HodgeAtoms

/-- If a `K`-algebra homomorphism to the Laurent polynomial ring factors through the
polynomial ring neither at zero nor, after inversion, at infinity, then the induced map
on prime spectra is closed. -/
@[blueprint "laurent_no_polynomial_factor_isClosedMap"]
theorem laurent_no_polynomial_factor_isClosedMap {K : Type*} [Field K]
    {A : Type*} [CommRing A] [Algebra K A]
    (f : A →ₐ[K] LaurentPolynomial K)
    (hzero : ¬ ∃ F : A →ₐ[K] Polynomial K,
      (Polynomial.toLaurentAlg.restrictScalars K).comp F = f)
    (hinf : ¬ ∃ F : A →ₐ[K] Polynomial K,
      (Polynomial.toLaurentAlg.restrictScalars K).comp F =
        LaurentPolynomial.invert.toAlgHom.comp f) :
    IsClosedMap (PrimeSpectrum.comap f.toRingHom) := by
  refine laurent_range_spec_closedMap f ?_ ?_
  · intro hsub
    apply hzero
    rw [TauCeti.exists_algHom_toLaurent_comp_eq_iff]
    intro a n hn
    exact hsub ((AlgHom.mem_range f).2 ⟨a, rfl⟩) n hn
  · intro hsub
    apply hinf
    rw [TauCeti.exists_algHom_toLaurent_comp_eq_iff]
    intro a n hn
    have hcoeff := hsub ((AlgHom.mem_range f).2 ⟨a, rfl⟩) (-n) (neg_pos.mpr hn)
    simpa [LaurentPolynomial.invert_apply] using hcoeff

end HodgeAtoms
