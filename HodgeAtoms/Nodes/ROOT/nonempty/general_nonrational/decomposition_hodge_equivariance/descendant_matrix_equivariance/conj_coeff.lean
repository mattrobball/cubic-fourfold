module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.NovikovSeries.Multiplication
public import TauCeti.RingTheory.SuperMvPowerSeries.Basic
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Mul
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_matrix_equivariance.scalar

public noncomputable section
namespace HodgeAtoms
local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e
local notation "T(" p "," e ")" => 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ))

theorem descendantMatrix_conj_coeff {K D J : Type} [LinearOrder K] [AddCommMonoid D]
    [Fintype J] {p : K → ZMod 2} {e : D →+ ℝ} (U V : Matrix J J ℂ)
    (M : Matrix J J (T(p,e))) (i j : J) (d : D) (m : K →₀ ℕ) (k z : ℤ) :
    let lift : ℂ → T(p,e) := fun a => TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.C p (AlgHom.id _ _) (HahnSeries.C (LaurentPolynomial.C a)))
    (((((U.map lift * M * V.map lift) i j).coeff d).coeff m).coeff k).coeff z =
      ∑ l, V l j * ∑ r, U i r * ((((M r l).coeff d).coeff m).coeff k).coeff z := by
  intro lift
  let F : T(p,e) →+ ℂ :=
    { toFun := fun x => (((x.coeff d).coeff m).coeff k).coeff z
      map_add' := fun _ _ => rfl
      map_zero' := rfl }
  have hleft (a : ℂ) (x : T(p,e)) : F (lift a * x) = a * F x :=
    (congrArg (fun y : LaurentPolynomial ℂ => y.coeff z)
      (descendantSeries_scalar_mul (LaurentPolynomial.C a) x d m k).1).trans
        (LaurentPolynomial.coeff_C_mul a _ z)
  have hright (x : T(p,e)) (a : ℂ) : F (x * lift a) = a * F x :=
    (congrArg (fun y : LaurentPolynomial ℂ => y.coeff z)
      (descendantSeries_scalar_mul (LaurentPolynomial.C a) x d m k).2).trans
        (LaurentPolynomial.coeff_C_mul a _ z)
  change F ((U.map lift * M * V.map lift) i j) = _
  simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, hright, hleft]
  rfl

end HodgeAtoms
