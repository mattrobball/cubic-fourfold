module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.LocalizedBorelLoopCohomology

public noncomputable section

open scoped TensorProduct
namespace HodgeAtoms

variable (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (R : Type) [CommRing R]

set_option quotPrecheck false in
local notation "denominators[" R "]" =>
  Submonoid.closure {p : MvPolynomial Bool R | p ≠ 0 ∧ ∃ n : ℕ, p.IsHomogeneous n}

/-- A Laurent series at infinity with unlocalized Borel cohomology coefficients
represents a localized Borel loop if an injective homogeneous denominator
clears the series to a polynomial representative of the same loop:
multiplication by the denominator is injective on coefficient sequences
vanishing above some exponent, so no nonzero such sequence is annihilated.
Exponents index powers of z, including negative powers. -/
@[blueprint "borel_loop_expansion_at_infinity"]
def BorelLoopExpansionAtInfinity (v : LocalizedBorelLoopCohomology Y R)
    (a : ℤ → BorelCohomologyRing Y R) : Prop :=
  (∃ N : ℤ, ∀ i > N, a i = 0) ∧
    ∃ (s : denominators[R]) (p : BorelLoopCohomologyRing Y R),
      (∀ (b : ℤ → BorelCohomologyRing Y R), (∃ N : ℤ, ∀ i > N, b i = 0) →
        (∀ i : ℤ,
          ((algebraMap (MvPolynomial Bool R) (BorelLoopCohomologyRing Y R)) s.val).sum
            (fun j c => c * b (i - j)) = 0) →
        ∀ i : ℤ, b i = 0) ∧
      v = Localization.mk 1 s ⊗ₜ[MvPolynomial Bool R] p ∧
      ∀ i : ℤ,
        ((algebraMap (MvPolynomial Bool R) (BorelLoopCohomologyRing Y R)) s.val).sum
          (fun j c => c * a (i - j)) = if 0 ≤ i then p.coeff i.toNat else 0


end HodgeAtoms
