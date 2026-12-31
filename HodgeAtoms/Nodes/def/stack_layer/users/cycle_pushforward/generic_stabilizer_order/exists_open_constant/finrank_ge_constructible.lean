module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.Constructible
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
public import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import TauCeti.RingTheory.FittingIdeal.BaseChange
import TauCeti.RingTheory.FittingIdeal.Matrix

public section

open TopologicalSpace Topology TensorProduct

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- For a finitely presented module `M` over a commutative ring `R`, the set of primes `x`
where the fibre dimension `dim_{kappa(x)} (M ⊗_R κ(x))` is at least `m` is constructible in
`Spec R`: it is the vanishing locus of the `(m-1)`-st Fitting ideal of `M`, a finite
intersection of basic-open complements. -/
@[blueprint "finrank_ge_constructible"]
theorem finrank_ge_constructible {R : Type u} [CommRing R]
    (M : Type u) [AddCommGroup M] [Module R M] [Module.FinitePresentation R M]
    (m : ℕ) :
    IsConstructible {x : PrimeSpectrum R |
      m ≤ Module.finrank (x.asIdeal).ResidueField ((x.asIdeal).ResidueField ⊗[R] M)} := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    have h : {x : PrimeSpectrum R |
        0 ≤ Module.finrank (x.asIdeal).ResidueField ((x.asIdeal).ResidueField ⊗[R] M)} =
        Set.univ := by
      ext x
      simp
    rw [h]
    exact Topology.IsConstructible.univ
  · -- The set is the zero locus of the `(m-1)`-st Fitting ideal of `M`.
    have hset : {x : PrimeSpectrum R |
        m ≤ Module.finrank (x.asIdeal).ResidueField ((x.asIdeal).ResidueField ⊗[R] M)} =
        PrimeSpectrum.zeroLocus
          ((TauCeti.fittingIdeal R M (m - 1) : Ideal R) : Set R) := by
      ext x
      rw [Set.mem_ofPred_eq, PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe,
        TauCeti.fittingIdeal_le_iff_lt_finrank]
      omega
    rw [hset]
    have hretro : IsRetrocompact ((PrimeSpectrum.zeroLocus
        ((TauCeti.fittingIdeal R M (m - 1) : Ideal R) : Set R))ᶜ) :=
      PrimeSpectrum.isRetrocompact_zeroLocus_compl_of_fg (TauCeti.fittingIdeal_fg (m - 1))
    have hopen : IsOpen ((PrimeSpectrum.zeroLocus
        ((TauCeti.fittingIdeal R M (m - 1) : Ideal R) : Set R))ᶜ) :=
      (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl
    exact isConstructible_compl.1 (IsRetrocompact.isConstructible hopen hretro)

end HodgeAtoms.Stack.IntegralSubstack
