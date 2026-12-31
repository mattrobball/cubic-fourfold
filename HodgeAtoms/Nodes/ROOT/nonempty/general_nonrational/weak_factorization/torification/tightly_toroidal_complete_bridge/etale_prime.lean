module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.TensorProduct.Quotient
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import TauCeti.RingTheory.Etale.Normal
import StacksFrontier.RingTheory.Localization.AtPrimeQuotient

public section

namespace HodgeAtoms

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- The extension of a prime ideal `P` of `R` to the localization of an étale
`R`-algebra `B` at a prime `q` above `P` is prime, when `R ⧸ P` is an integrally
closed domain. -/
theorem isPrime_map_localization_atPrime_of_etale
    {R B : Type*} [CommRing R] [CommRing B] [Algebra R B] [Algebra.Etale R B]
    {P : Ideal R} [P.IsPrime] [IsIntegrallyClosed (R ⧸ P)]
    {q : Ideal B} [q.IsPrime]
    (hq : P.map (algebraMap R B) ≤ q) :
    (P.map (algebraMap R (Localization.AtPrime q))).IsPrime := by
  classical
  set J := P.map (algebraMap R B) with hJ
  set q' := q.map (Ideal.Quotient.mk J) with hq'
  haveI : q'.IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hq
  have hcomap : q'.comap (Ideal.Quotient.mk J) = q := by
    rw [hq', Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, sup_eq_left]
    intro x hx
    simp only [Ideal.mem_comap, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at hx
    exact hq hx
  haveI : IsLocalization.AtPrime
      (Localization.AtPrime q ⧸ J.map (algebraMap B (Localization.AtPrime q))) q' :=
    Stacks.isLocalization_atPrime_quotient q (Localization.AtPrime q) J q' hcomap
  have hext : P.map (algebraMap R (Localization.AtPrime q)) =
      J.map (algebraMap B (Localization.AtPrime q)) := by
    rw [hJ, IsScalarTower.algebraMap_eq R B (Localization.AtPrime q), Ideal.map_map]
  rw [hext, ← Ideal.Quotient.isDomain_iff_prime]
  haveI : Algebra.Etale (R ⧸ P) (B ⧸ J) :=
    Algebra.Etale.of_equiv
      (Algebra.TensorProduct.quotIdealMapEquivQuotTensor B P).symm
  haveI : IsDomain (Localization.AtPrime q') :=
    TauCeti.Algebra.Etale.isDomain_localization_atPrime_of_isIntegrallyClosed (R ⧸ P) q'
  let e := IsLocalization.algEquiv q'.primeCompl
    (Localization.AtPrime q ⧸ J.map (algebraMap B (Localization.AtPrime q)))
    (Localization.AtPrime q')
  exact e.toMulEquiv.isDomain _

end HodgeAtoms
