module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
import TauCeti.Algebra.Polynomial.Laurent.Coeff

public noncomputable section

namespace HodgeAtoms
open TauCeti

set_option quotPrecheck false
local notation "𝒮(" p "," e "," A ")" => NovikovSeries
  (SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- Reindex a coefficientwise polynomial in the inverse loop variable as a Laurent loop. -/
theorem exists_neg_loop_expansion
    {D K : Type} [AddCommMonoid D] [LinearOrder K]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (Q : Matrix K K 𝒮(p, e, PowerSeries (LaurentSeries ℂ)))
    (hfin : ∀ d m, ∃ n0 : ℕ, ∀ i j n, n0 ≤ n →
      PowerSeries.coeff n (((Q i j).coeff d).coeff m) = 0) :
    ∃ U : Matrix K K 𝒮(p, e, LaurentSeries (LaurentPolynomial ℂ)),
      ∀ i j d m k (z : ℤ),
        ((((U i j).coeff d).coeff m).coeff k).coeff z =
          if z ≤ 0 then (PowerSeries.coeff (-z).toNat (((Q i j).coeff d).coeff m)).coeff k else 0 := by
  classical
  choose bound hb using hfin
  let term (n : ℕ) (a : LaurentSeries ℂ) : LaurentSeries (LaurentPolynomial ℂ) :=
    { coeff := fun k => LaurentPolynomial.C (a.coeff k) * LaurentPolynomial.T (-(n : ℤ))
      isPWO_support' := a.isPWO_support'.mono fun k hk => by
        intro h
        apply hk
        change LaurentPolynomial.C (a.coeff k) * _ = 0
        rw [h, map_zero, zero_mul] }
  let entry (b : ℕ) (a : PowerSeries (LaurentSeries ℂ)) :=
    ∑ n ∈ Finset.range b, term n (PowerSeries.coeff n a)
  have hz (b : ℕ) : entry b 0 = 0 := by
    apply HahnSeries.ext
    funext k
    simp [entry, HahnSeries.coeff_sum, term]
  let L := LaurentSeries (LaurentPolynomial ℂ)
  let row (i j : K) (d : D) : SuperMvPowerSeries p (AlgHom.id L L) :=
    { coeff := fun m => entry (bound d m) (((Q i j).coeff d).coeff m)
      coeff_eq_zero_of_not_oddSquarefree := fun {m} hm => by
        rw [SuperMvPowerSeries.coeff_eq_zero_of_not_oddSquarefree _ hm, hz] }
  refine ⟨Matrix.of fun i j => ⟨row i j, fun c =>
    ((Q i j).finite_lt c).subset fun d hd => ⟨fun h => hd.1 ?_, hd.2⟩⟩, ?_⟩
  · apply SuperMvPowerSeries.ext
    funext m
    change entry (bound d m) (((Q i j).coeff d).coeff m) = _
    rw [h, SuperMvPowerSeries.coeff_zero, hz, SuperMvPowerSeries.coeff_zero]
  · intro i j d m k z
    change ((entry (bound d m) (((Q i j).coeff d).coeff m)).coeff k).coeff z = _
    unfold entry
    rw [HahnSeries.coeff_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    simp only [term, LaurentPolynomial.coeff_C_mul_T]
    split
    next hz =>
      rw [Finset.sum_eq_single (-z).toNat]
      · rw [if_pos (show -(((-z).toNat : ℕ) : ℤ) = z by omega)]
      · intro n _ hn
        exact if_neg (by omega)
      · intro h
        rw [hb d m i j _ (Nat.le_of_not_gt (fun hlt => h (Finset.mem_range.mpr hlt)))]
        simp
    next hz =>
      exact Finset.sum_eq_zero fun n _ => if_neg (by omega)

end HodgeAtoms
