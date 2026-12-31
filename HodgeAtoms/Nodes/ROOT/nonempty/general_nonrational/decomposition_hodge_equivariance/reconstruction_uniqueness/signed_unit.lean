module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.translated_slice_coordinates
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Data.Matrix.Mul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.comparison_loop_origin_one
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.origin_unit
public noncomputable section

open TauCeti
open scoped Classical

namespace HodgeAtoms

local notation "𝒮(" p "," e "," A ")" => NovikovSeries
  (SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- A signed coefficient matrix whose initial columns are the constant basis is a unit. -/
theorem signedBlowup_isUnit
    {D K H : Type} [AddCommMonoid D] [LinearOrder K] {inst : DecidableEq K} [Fintype K]
    [Ring H] [Algebra ℂ H]
    (p : K → ZMod 2) (e : D →+ ℝ) (hp : ∀ d, d ≠ 0 → 0 < e d)
    (hfin : ∀ c : ℝ, {d | e d < c}.Finite)
    (b : Module.Basis K ℂ H) (deg : K → ℕ)
    (a : K → ℤ → Polynomial H)
    (ha : ∀ j k, a j k = if k = 0 then Polynomial.C (b j) else 0)
    (U : Matrix K K 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ)))
    (hu : ∀ i j k z, ((((U i j).coeff 0).coeff 0).coeff k).coeff z =
      if 0 ≤ z then (-1 : ℂ) ^ (oddDegree p 0 * deg i) *
        b.repr ((a j k).coeff z.toNat) i else 0) :
    let R := 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ))
    let origin (x : R) : R := NovikovSeries.single 0
      (SuperMvPowerSeries.C p _ ((x.coeff 0).coeff 0))
    IsUnit U ∧ U.map origin = 1 := by
  intro R origin
  obtain rfl : inst = LinearOrder.toDecidableEq := Subsingleton.elim _ _
  suffices he : U.map origin = 1 from ⟨originUnitMatrix_isUnit p e hp hfin U he, he⟩
  apply comparisonLoop_origin_one p e b U
  intro i j k z
  simpa only [ha, map_zero, zero_mul, pow_zero, one_mul] using hu i j k z

end HodgeAtoms
