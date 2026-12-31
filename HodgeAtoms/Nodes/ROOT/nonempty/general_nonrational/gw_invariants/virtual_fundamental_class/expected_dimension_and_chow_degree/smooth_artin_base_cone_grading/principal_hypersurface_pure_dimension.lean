module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import TauCeti.RingTheory.KrullDimension.FiniteType

public section

namespace HodgeAtoms

open Ideal

/-- Every component of the hypersurface cut out by a nonzerodivisor in a finite-type
algebra with components of dimension `d + 1` has dimension `d`. -/
@[blueprint "principal_hypersurface_pure_dimension"]
theorem principalHypersurface_pureDimension {k R : Type*} [Field k] [CommRing R]
    [Algebra k R] [Algebra.FiniteType k R] (x : R) (hx : x ∈ nonZeroDivisors R) (d : ℕ)
    (hR : ∀ q ∈ minimalPrimes R, ringKrullDim (R ⧸ q) = (d : WithBot ℕ∞) + 1)
    (p : Ideal R) (hp : p ∈ (span {x}).minimalPrimes) :
    ringKrullDim (R ⧸ p) = d := by
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  have : p.IsPrime := hp.isPrime
  obtain ⟨q, hq, hqp⟩ := Ideal.exists_minimalPrimes_le (I := ⊥) (J := p) bot_le
  have : q.IsPrime := hq.isPrime
  have : IsDomain (R ⧸ q) := (Ideal.Quotient.isDomain_iff_prime q).mpr hq.isPrime
  let p' := p.map (Ideal.Quotient.mk q)
  have : p'.IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hqp
  have hheight : p'.height = 1 := by
    refine le_antisymm ?_ ?_
    · apply Ideal.map_height_le_one_of_mem_minimalPrimes (I := q)
      refine ⟨⟨hp.isPrime, sup_le hqp hp.le⟩, ?_⟩
      intro r hr hrp
      exact hp.2 ⟨hr.1, le_sup_right.trans hr.2⟩ hrp
    · apply Order.one_le_iff_ne_zero.mpr
      rw [ne_eq, Ideal.height_eq_zero_iff_eq_bot]
      intro hbot
      have hxp : x ∈ p := hp.le (Ideal.subset_span (by simp))
      have hx' : Ideal.Quotient.mk q x ∈ p' := Ideal.mem_map_of_mem _ hxp
      rw [hbot, Ideal.mem_bot] at hx'
      exact (notMem_nonZeroDivisors_of_mem_mem_minimalPrimes
        (Ideal.Quotient.eq_zero_iff_mem.mp hx') hq) hx
  have hquot : ringKrullDim ((R ⧸ q) ⧸ p') = ringKrullDim (R ⧸ p) :=
    ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hqp)
  have hdim := Ideal.height_add_ringKrullDim_quotient_of_finiteType k p'
  rw [hheight, hquot, hR q hq] at hdim
  generalize ringKrullDim (R ⧸ p) = n at hdim ⊢
  cases n using WithBot.recBotCoe with
  | bot =>
      change (1 : WithBot ℕ∞) + ⊥ = (↑(d : ℕ∞) : WithBot ℕ∞) + ↑(1 : ℕ∞) at hdim
      rw [WithBot.add_bot, ← WithBot.coe_add] at hdim
      exact (WithBot.bot_ne_coe hdim).elim
  | coe n =>
      norm_cast at hdim ⊢
      apply ENat.add_right_injective_of_ne_top (by simp : (1 : ℕ∞) ≠ ⊤)
      simpa only [Nat.cast_add, Nat.cast_one, add_comm (d : ℕ∞) 1] using hdim

end HodgeAtoms
