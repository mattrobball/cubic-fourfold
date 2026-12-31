module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Complex.Basic
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import Mathlib.RingTheory.HahnSeries.Multiplication
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.loop_transport

public noncomputable section

open TauCeti
open scoped Classical

namespace HodgeAtoms

local notation "𝒮(" p "," e ")" => NovikovSeries
  (SuperMvPowerSeries p (AlgHom.id (LaurentSeries (LaurentPolynomial ℂ))
    (LaurentSeries (LaurentPolynomial ℂ)))) _ e

/-- The constant series with complex value `w` in the completed loop ring. -/
local notation "const(" p "," e "," w ")" => (NovikovSeries.single 0
  (SuperMvPowerSeries.C p (AlgHom.id _ _) (HahnSeries.C (LaurentPolynomial.C w))) : 𝒮(p,e))

/-- The coefficients of a complex constant in the completed loop ring. -/
theorem loopConstant_coeff
    {D K : Type} [AddCommMonoid D] [LinearOrder K]
    (p : K → ZMod 2) (e : D →+ ℝ) (w : ℂ) (d : D) (m : K →₀ ℕ) (k z : ℤ) :
    ((((const(p,e,w)).coeff d).coeff m).coeff k).coeff z =
      if d = 0 ∧ m = 0 ∧ k = 0 ∧ z = 0 then w else 0 := by
  by_cases hd : d = 0
  · subst hd
    rw [NovikovSeries.coeff_single_same, SuperMvPowerSeries.coeff_C]
    by_cases hm : m = 0
    · subst hm
      rw [if_pos rfl, HahnSeries.C_apply]
      by_cases hk : k = 0
      · subst hk
        rw [HahnSeries.coeff_single_same, LaurentPolynomial.C_apply]
        simp
      · rw [HahnSeries.coeff_single_of_ne hk]
        simp [hk]
    · rw [if_neg hm]
      simp [hm]
  · rw [NovikovSeries.coeff_single_of_ne hd]
    simp [hd]

/-- The coefficients of a matrix over the completed loop ring applied to a complex vector are the
corresponding combinations of the coefficients of its entries. -/
theorem loopMatrix_mulVec_constant_coeff
    {D K : Type} [AddCommMonoid D] [LinearOrder K] [Fintype K]
    (p : K → ZMod 2) (e : D →+ ℝ) (M : Matrix K K (𝒮(p,e))) (w : K → ℂ)
    (i : K) (d : D) (m : K →₀ ℕ) (k z : ℤ) :
    ((((M.mulVec (fun j => const(p,e,w j)) i).coeff d).coeff m).coeff k).coeff z =
      ∑ j, ((((M i j).coeff d).coeff m).coeff k).coeff z * w j := by
  let C : Matrix K K (𝒮(p,e)) := Matrix.of fun l _ => const(p,e,w l)
  have h00 : ∀ l j, ((C l j).coeff 0).coeff 0 = HahnSeries.C (LaurentPolynomial.C (w l)) := by
    intro l j
    show ((const(p,e,w l)).coeff 0).coeff 0 = _
    rw [NovikovSeries.coeff_single_same, SuperMvPowerSeries.coeff_zero_C]
  have hC : C.map (fun a => NovikovSeries.single 0
      (SuperMvPowerSeries.C p (AlgHom.id _ _) ((a.coeff 0).coeff 0))) = C := by
    refine Matrix.ext fun l j => ?_
    rw [Matrix.map_apply, h00]
    rfl
  have hprod := (const_matrix_mul_coeff p e C M hC i i d m).2
  let φ : LaurentSeries (LaurentPolynomial ℂ) →+ ℂ :=
    { toFun := fun x => (x.coeff k).coeff z
      map_zero' := by simp
      map_add' := fun x y => by simp }
  have hmv : M.mulVec (fun j => const(p,e,w j)) i = (M * C) i i := rfl
  rw [hmv]
  refine (congrArg φ hprod).trans ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [h00]
  show (((((M i l).coeff d).coeff m) * HahnSeries.C (LaurentPolynomial.C (w l))).coeff k).coeff z = _
  rw [HahnSeries.C_apply, HahnSeries.coeff_mul_single_zero, mul_comm,
    LaurentPolynomial.coeff_C_mul, mul_comm]

/-- Two matrices over the completed loop ring with the same coefficients are equal. -/
theorem loopMatrix_ext
    {D K : Type} [AddCommMonoid D] [LinearOrder K]
    (p : K → ZMod 2) (e : D →+ ℝ) {A B : Matrix K K (𝒮(p,e))}
    (h : ∀ i j d m k z, ((((A i j).coeff d).coeff m).coeff k).coeff z =
      ((((B i j).coeff d).coeff m).coeff k).coeff z) : A = B :=
  Matrix.ext fun i j => NovikovSeries.ext fun d => SuperMvPowerSeries.ext (funext fun m =>
    HahnSeries.ext (funext fun k => LaurentPolynomial.ext fun z => h i j d m k z))

end HodgeAtoms
