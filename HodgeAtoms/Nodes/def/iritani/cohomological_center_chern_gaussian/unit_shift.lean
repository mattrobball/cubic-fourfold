module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.cohomological_center_chern_gaussian
public import Mathlib.RingTheory.Binomial
import HodgeAtoms.Nodes.«def».iritani.cohomological_center_chern_gaussian.api
import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion.translate_series
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.stationary_gaussian_translation.center_chern_shift
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Tactic.Ring

public section

namespace HodgeAtoms

/-- Multiplication of a Laurent series over an algebra by the denominator of the centre factor
becomes, in the square-zero extension, multiplication by the same denominator. -/
private theorem centerDenominator_inr {R M : Type} [CommRing R] [Ring M] [Module R M]
    [Module Rᵐᵒᵖ M] [IsCentralScalar R M] (s : R →+* M) (hs : ∀ (a : R) (x : M), a • x = s a * x)
    (r : ℕ) (w : R) (ch : Fin r → R) (h : LaurentSeries M) :
    (((HahnSeries.C (s w) - HahnSeries.single (-1) 1) ^ r + ∑ i : Fin r, HahnSeries.C (s (ch i)) *
        (HahnSeries.C (s w) - HahnSeries.single (-1) 1) ^ (r - 1 - i.val)) * h).map
          (TrivSqZeroExt.inrHom R M) =
      ((HahnSeries.C (TrivSqZeroExt.inlHom R M w) - HahnSeries.single (-1) 1) ^ r +
        ∑ i : Fin r, HahnSeries.C (TrivSqZeroExt.inlHom R M (ch i)) *
          (HahnSeries.C (TrivSqZeroExt.inlHom R M w) - HahnSeries.single (-1) 1) ^
            (r - 1 - i.val)) * h.map (TrivSqZeroExt.inrHom R M) := by
  let Φ : LaurentSeries M →+ LaurentSeries (TrivSqZeroExt R M) :=
    AddMonoidHom.mk' (fun g => g.map (TrivSqZeroExt.inrHom R M)) fun g g' => by
      ext n : 2
      rw [HahnSeries.coeff_add, HahnSeries.map_coeff, HahnSeries.map_coeff, HahnSeries.map_coeff,
        HahnSeries.coeff_add, map_add]
  have hC (a : R) (g : LaurentSeries M) :
      Φ (HahnSeries.C (s a) * g) = HahnSeries.C (TrivSqZeroExt.inlHom R M a) * Φ g := by
    refine HahnSeries.ext (funext fun n => ?_)
    rw [HahnSeries.C_apply, HahnSeries.C_apply, HahnSeries.coeff_single_mul]
    refine (congrArg (TrivSqZeroExt.inrHom R M) (HahnSeries.coeff_single_mul ..)).trans ?_
    rw [← hs]
    exact (TrivSqZeroExt.inl_mul_inr a (g.coeff (n - 0))).symm
  have hl (g : LaurentSeries M) :
      Φ (HahnSeries.single (-1) 1 * g) = HahnSeries.single (-1) 1 * Φ g := by
    refine HahnSeries.ext (funext fun n => ?_)
    rw [HahnSeries.coeff_single_mul, one_mul]
    refine (congrArg (TrivSqZeroExt.inrHom R M) (HahnSeries.coeff_single_mul ..)).trans ?_
    rw [one_mul]
    rfl
  have hpow (k : ℕ) (g : LaurentSeries M) :
      Φ ((HahnSeries.C (s w) - HahnSeries.single (-1) 1) ^ k * g) =
        (HahnSeries.C (TrivSqZeroExt.inlHom R M w) - HahnSeries.single (-1) 1) ^ k * Φ g := by
    induction k generalizing g with
    | zero => rw [pow_zero, pow_zero, one_mul, one_mul]
    | succ k ih => rw [pow_succ, pow_succ, mul_assoc, mul_assoc, ih, sub_mul, sub_mul, map_sub, hC, hl]
  change Φ _ = _ * Φ h
  rw [add_mul, add_mul, map_add, hpow, Finset.sum_mul, Finset.sum_mul, map_sum]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [mul_assoc, mul_assoc, hC, hpow]

/-- The unit shift of the centre Gaussian, on the module part of a square-zero extension. -/
private theorem centerGaussianModule_unitShift {R M : Type} [CommRing R] [Ring M] [Module R M]
    [Module Rᵐᵒᵖ M] [IsCentralScalar R M] [Algebra ℂ R]
    (s : R →+* M) (hs : ∀ (a : R) (x : M), a • x = s a * x)
    (r : ℕ) (hr : 2 ≤ r) (j : Fin (r - 1)) (u : Rˣ) (ch : Fin r → R)
    (f f' h : LaurentSeries M)
    (hf' : ∀ m : ℤ, f'.coeff m =
      ∑ᶠ i : ℕ, (Ring.choose (m - 1) i) • (s u ^ i * f.coeff (m - (i : ℤ))))
    (hh : ((HahnSeries.C (s u) - HahnSeries.single (-1) 1) ^ r + ∑ i : Fin r,
      HahnSeries.C (s (ch i)) * (HahnSeries.C (s u) - HahnSeries.single (-1) 1) ^ (r - 1 - i.val)) *
        h = HahnSeries.single (-1) 1 * f') (m : ℤ) :
    let E := TrivSqZeroExt R M
    let incl := TrivSqZeroExt.inlHom R M
    letI : Algebra ℂ E := (incl.comp (algebraMap ℂ R)).toAlgebra
    letI : Algebra ℚ E := ((algebraMap ℂ E).comp (algebraMap ℚ ℂ)).toAlgebra
    letI : IsScalarTower ℚ ℂ E := IsScalarTower.of_algebraMap_eq' rfl
    let T (t : LaurentSeries M) (n : ℤ) : M := TrivSqZeroExt.sndHom R M
      ((centerGaussianChernEvaluation r hr j (Units.map incl.toMonoidHom u) (incl ∘ ch)
        (t.map (TrivSqZeroExt.inrHom R M))).coeff n)
    T h (m + ((r : ℤ) - 1)) = T f m := by
  let E := TrivSqZeroExt R M
  let incl : R →+* E := TrivSqZeroExt.inlHom R M
  letI : Algebra ℂ E := (incl.comp (algebraMap ℂ R)).toAlgebra
  letI : Algebra ℚ E := ((algebraMap ℂ E).comp (algebraMap ℚ ℂ)).toAlgebra
  letI : IsScalarTower ℚ ℂ E := IsScalarTower.of_algebraMap_eq' rfl
  dsimp only
  refine congrArg (TrivSqZeroExt.sndHom R M) ?_
  refine centerGaussianChernEvaluation_unitShift r hr j (Units.map incl.toMonoidHom u) (incl ∘ ch)
    (f.map (TrivSqZeroExt.inrHom R M)) (f'.map (TrivSqZeroExt.inrHom R M))
    (h.map (TrivSqZeroExt.inrHom R M)) (fun n => ?_) ?_ m
  · obtain ⟨N, hN⟩ := exists_coeff_eq_zero_of_lt f
    rw [HahnSeries.map_coeff, hf']
    refine ((TrivSqZeroExt.inrHom R M).toAddMonoidHom.map_finsum
      (finsum_translate_hasFiniteSupport hN (s u) n)).trans (finsum_congr fun i => ?_)
    rw [map_zsmul]
    refine congrArg (_ • ·) ?_
    rw [← map_pow, ← hs]
    refine (TrivSqZeroExt.inl_mul_inr ((u : R) ^ i) (f.coeff (n - (i : ℤ)))).symm.trans ?_
    refine congrArg (· * _) ?_
    exact map_pow incl (u : R) i
  · refine (centerDenominator_inr s hs r (u : R) ch h).symm.trans ?_
    rw [hh]
    refine HahnSeries.ext (funext fun n => ?_)
    rw [HahnSeries.coeff_single_mul, one_mul, HahnSeries.map_coeff, HahnSeries.coeff_single_mul,
      one_mul, HahnSeries.map_coeff]

set_option backward.isDefEq.respectTransparency false in
/-- Let `f'` be `f` with `λ` moved to `λ - z`, and
`((z - λ) ^ r + ∑ cᵢ (z - λ) ^ (r - 1 - i)) h = λ f'`. Then the cohomological centre Gaussian of
`h` is that of `f`, moved by `r - 1`. -/
@[blueprint "cohomological_center_chern_gaussian.unit_shift"]
theorem cohomologicalCenterChernGaussian_unitShift (F : Type) [TopologicalSpace F]
    (r : ℕ) (hr : 2 ≤ r) (j : Fin (r - 1))
    (ch : Fin r → Subalgebra.center ℂ (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)))
    (f f' h : LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)))
    (hf' : ∀ m : ℤ, f'.coeff m = ∑ᶠ i : ℕ, (Ring.choose (m - 1) i) •
      ((LaurentPolynomial.T 1 : LaurentPolynomial (OrdinaryCohomologyRing F ℂ)) ^ i *
        f.coeff (m - (i : ℤ))))
    (hh : ((HahnSeries.C (LaurentPolynomial.T 1) - HahnSeries.single (-1) 1) ^ r + ∑ i : Fin r,
      HahnSeries.C (ch i).val * (HahnSeries.C (LaurentPolynomial.T 1) -
        HahnSeries.single (-1) 1) ^ (r - 1 - i.val)) * h = HahnSeries.single (-1) 1 * f') (m : ℤ) :
    (cohomologicalCenterChernGaussian F r hr j ch h).coeff (m + ((r : ℤ) - 1)) =
      (cohomologicalCenterChernGaussian F r hr j ch f).coeff m := by
  let B := LaurentPolynomial (OrdinaryCohomologyRing F ℂ)
  let R := ↥(Subalgebra.center ℂ B)
  let scalar : R →+* B := (Subalgebra.center ℂ B).val.toRingHom
  letI left : Module R B := Module.compHom B scalar
  letI right : Module Rᵐᵒᵖ B :=
    Module.compHom B (scalar.comp (RingEquiv.toOpposite R).symm.toRingHom)
  letI symmetric : @IsCentralScalar R B left.toSMul right.toSMul := ⟨fun _ _ => rfl⟩
  let u : Bˣ := LaurentPolynomial.genericUnit (OrdinaryCohomologyRing F ℂ)
  let z : Rˣ :=
    ⟨⟨(u : B), Subalgebra.mem_center_iff.mpr fun b => by
        rw [LaurentPolynomial.genericUnit_val]
        exact (LaurentPolynomial.commute_T 1 b).eq.symm⟩,
     ⟨(↑u⁻¹ : B), Subalgebra.mem_center_iff.mpr fun b => by
        rw [LaurentPolynomial.genericUnit_inv]
        exact (LaurentPolynomial.commute_T (-1) b).eq.symm⟩,
     Subtype.ext u.val_inv, Subtype.ext u.inv_val⟩
  have hz : scalar (z : R) = LaurentPolynomial.T 1 := LaurentPolynomial.genericUnit_val _
  have key := @centerGaussianModule_unitShift R B _ _ left right symmetric _ scalar
    (fun _ _ => rfl) r hr j z ch f f' h (by rw [hz]; exact hf') (by rw [hz]; exact hh) m
  simp only [cohomologicalCenterChernGaussian_def, HahnSeries.map_coeff]
  exact key

end HodgeAtoms
