module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.laurent_subalgebra_integral
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Defs

public noncomputable section

namespace HodgeAtoms

/-- If the range of a `K`-algebra homomorphism to the Laurent polynomial ring is contained
in neither polynomial half, then the homomorphism is integral. -/
@[blueprint "laurent_range_isIntegral"]
theorem laurent_range_isIntegral {K : Type*} [Field K] {A : Type*} [CommRing A]
    [Algebra K A] (f : A →ₐ[K] LaurentPolynomial K)
    (hneg : ¬ (f.range : Set (LaurentPolynomial K)) ⊆
      {g | ∀ n : ℤ, n < 0 → g.coeff n = 0})
    (hpos : ¬ (f.range : Set (LaurentPolynomial K)) ⊆
      {g | ∀ n : ℤ, 0 < n → g.coeff n = 0}) :
    f.toRingHom.IsIntegral := by
  have hIntRange : Algebra.IsIntegral f.range (LaurentPolynomial K) :=
    laurent_subalgebra_integral f.range hneg hpos
  have hg : (algebraMap f.range (LaurentPolynomial K)).IsIntegral :=
    algebraMap_isIntegral_iff.mpr hIntRange
  have hf : f.rangeRestrict.toRingHom.IsIntegral := by
    apply RingHom.isIntegral_of_surjective
    exact AlgHom.rangeRestrict_surjective f
  have hcomp := RingHom.IsIntegral.trans _ _ hf hg
  have heq : (algebraMap f.range (LaurentPolynomial K)).comp
      f.rangeRestrict.toRingHom = f.toRingHom := by
    ext a
    simp
  rwa [heq] at hcomp

end HodgeAtoms
