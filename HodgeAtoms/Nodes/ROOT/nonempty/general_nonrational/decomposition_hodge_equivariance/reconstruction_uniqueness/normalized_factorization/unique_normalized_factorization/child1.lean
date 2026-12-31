module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.Algebra.Polynomial.Laurent.Coeff
public import TauCeti.RingTheory.NovikovSeries.Multiplication
public import TauCeti.RingTheory.SuperMvPowerSeries.Basic

public section

open TauCeti

namespace HodgeAtoms

local notation "LoopSeries[" parity "," energy "]" =>
  NovikovSeries (SuperMvPowerSeries parity (AlgHom.id (LaurentSeries (LaurentPolynomial ℂ))
    (LaurentSeries (LaurentPolynomial ℂ)))) _ energy

/-- In the graded Novikov and signed bulk completion, simultaneous nonnegative and
nonpositive loop support leaves only the degree-zero coefficient in each matrix entry. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.normalized_factorization.unique_normalized_factorization.child1"]
theorem normalizedFactorization_overlap
    {V Γ M : Type*} [DecidableEq V] [DecidableEq Γ] [LinearOrder Γ]
    [AddCommMonoid M] [DecidableEq M]
    (parity : Γ → ZMod 2) (energy : M →+ ℝ)
    (K : Matrix V V (LoopSeries[parity, energy])) :
    let coeff (A : Matrix V V (LoopSeries[parity, energy])) (i j : V) (d : M) (n : Γ →₀ ℕ) (a z : ℤ) :=
      ((((A i j).coeff d).coeff n).coeff a).coeff z
    (∀ i j d n a z, z < 0 → coeff K i j d n a z = 0) →
    (∀ i j d n a z, 0 < z → coeff K i j d n a z = 0) →
    (∀ i j d n a z, z ≠ 0 → coeff K i j d n a z = 0) ∧
    ((∀ i j d n a, coeff K i j d n a 0 = coeff 1 i j d n a 0) → K = 1) := by
  dsimp only
  intro hpos hneg
  have hz i j d n a z (hne : z ≠ 0) : ((((K i j).coeff d).coeff n).coeff a).coeff z = 0 :=
    (lt_or_gt_of_ne hne).elim (hpos i j d n a z) (hneg i j d n a z)
  refine ⟨hz, ?_⟩
  intro hzero
  apply Matrix.ext
  intro i j
  apply NovikovSeries.ext
  intro d
  apply SuperMvPowerSeries.ext
  funext n
  apply HahnSeries.ext
  funext a
  apply LaurentPolynomial.ext
  intro z
  by_cases heq : z = 0
  · subst z
    exact hzero i j d n a
  · rw [hz i j d n a z heq]
    by_cases hij : i = j <;> by_cases hd : d = 0 <;> by_cases hn : n = 0 <;>
      by_cases ha : a = 0 <;>
      simp [Matrix.one_apply, NovikovSeries.coeff_one, SuperMvPowerSeries.coeff_one,
        HahnSeries.coeff_one, LaurentPolynomial.coeff_one, hij, hd, hn, ha, heq]

end HodgeAtoms
