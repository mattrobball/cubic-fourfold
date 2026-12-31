module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.NovikovSeries.Multiplication
public import TauCeti.RingTheory.SuperMvPowerSeries.Derivative
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.connection_unique

public noncomputable section
namespace HodgeAtoms

local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- A family of Laurent series, indexed by curve classes and bulk monomials, that vanishes where a
given matrix of series does, is the coefficient family of a matrix which is constant in the loop
variable. -/
theorem exists_loopConstant_matrix
    {D K : Type} [AddCommMonoid D] [LinearOrder K]
    (p : K → ZMod 2) (e : D →+ ℝ) {B : Type} [CommRing B] [Algebra ℂ B]
    (Q : Matrix K K (𝒮(p,e,B)))
    (c : K → K → D → (K →₀ ℕ) → LaurentSeries ℂ)
    (hc : ∀ i j d m, ((Q i j).coeff d).coeff m = 0 → c i j d m = 0) :
    ∃ C : Matrix K K (𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ))),
      ∀ i j d m (k z : ℤ), ((((C i j).coeff d).coeff m).coeff k).coeff z =
        if z = 0 then (c i j d m).coeff k else 0 := by
  let L (x : LaurentSeries ℂ) : LaurentSeries (LaurentPolynomial ℂ) :=
    x.map (LaurentPolynomial.C : ℂ →+* LaurentPolynomial ℂ)
  have hL0 : L 0 = 0 := by
    ext k : 2
    simp [L]
  let S (i j : K) (d : D) : TauCeti.SuperMvPowerSeries p
      (AlgHom.id (LaurentSeries (LaurentPolynomial ℂ)) (LaurentSeries (LaurentPolynomial ℂ))) :=
    { coeff := fun m => L (c i j d m)
      coeff_eq_zero_of_not_oddSquarefree := fun {m} hm => by
        rw [hc i j d m (((Q i j).coeff d).coeff_eq_zero_of_not_oddSquarefree hm), hL0] }
  refine ⟨Matrix.of fun i j =>
    { coeff := S i j
      finite_lt := fun t => ((Q i j).finite_lt t).subset fun d hd => ⟨fun h0 => hd.1 ?_, hd.2⟩ }, ?_⟩
  · refine TauCeti.SuperMvPowerSeries.ext (funext fun m => ?_)
    show L (c i j d m) = 0
    rw [hc i j d m (by rw [h0]; rfl), hL0]
  · intro i j d m k z
    show ((L (c i j d m)).coeff k).coeff z = _
    show (LaurentPolynomial.C ((c i j d m).coeff k)).coeff z = _
    rw [← mul_one (LaurentPolynomial.C _), ← LaurentPolynomial.T_zero,
      LaurentPolynomial.coeff_C_mul_T]
    by_cases hz : z = 0 <;> simp [hz, eq_comm]

end HodgeAtoms
