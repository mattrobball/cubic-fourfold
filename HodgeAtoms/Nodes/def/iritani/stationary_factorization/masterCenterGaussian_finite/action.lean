module

public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.masterCenterGaussian_finite.stage
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.masterCenterGaussian_finite.taylor
public import Mathlib.Algebra.Polynomial.Laurent
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import Mathlib.Tactic

public section
namespace HodgeAtoms.QRR

open scoped LaurentPolynomial

/-- A Laurent-polynomial realization of the exponent identifies the
projected stage action with multiplication by the exponential series.
The input mode p is read in loop mode p+1, removing the dilaton factor. -/
theorem qrrStageOperator_laurent {Γ J : Type} [AddCommMonoid Γ] [LinearOrder J]
    (ω : Γ → ℝ) (w : J → ℤ) (pos : J → ℕ)
    {H : Type} [Ring H] [Algebra ℂ H] {I : Type} [Fintype I] (φ : Module.Basis I ℂ H)
    {ι : Type} [Fintype ι] (weight : ι → ℤ) (ch : ι → ℕ → H) (hw : ∀ α, weight α ≠ 0)
    {R : Type} [CommRing R] [Algebra ℚ R] [Algebra ℂ R] [IsScalarTower ℚ ℂ R]
    (i : R →ₐ[ℂ] H[T;T⁻¹]) (P : PowerSeries R) (hP : PowerSeries.constantCoeff P = 0)
    (hc : ∀ e, i (PowerSeries.coeff e P) =
      ∑ α, ∑ lm ∈ Finset.HasAntidiagonal.antidiagonal (e+1),
        qrrCoefficient (weight α) e lm.2 •
          (LaurentPolynomial.C (ch α lm.1) * LaurentPolynomial.T ((lm.2 : ℤ) - 1)))
    (n L : ℕ) (hL : L ≤ n) (p : ℤ) (b : I)
    (A : ℕ → Stage ω w pos n →ₗ[ℂ] ℂ)
    (hA : ∀ k ≤ L, ∀ e x, A k (stageLambda ω w pos n e * x) =
      if e ≤ k then A (k-e) x else 0)
    (x : LoopStage ω w pos H n) (f : LaurentSeries H[T;T⁻¹]) (o : ℤ)
    (hf : ∀ k < o, f.coeff k = 0)
    (hy : ∀ k ≤ L, ∀ q : ℤ, p - L ≤ q → q ≤ p + L → ∀ a,
      A k (loopCoord ω w pos φ n (q+1) a x) =
        φ.repr ((f.coeff ((k : ℤ) + o)).coeff q) a) :
    A L (loopCoord ω w pos φ n (p+1) b (qrrStageOperator ω w pos H weight ch hw n x)) =
      φ.repr (((HahnSeries.ofPowerSeries ℤ H[T;T⁻¹] (PowerSeries.map i.toRingHom
        (PowerSeries.subst P (PowerSeries.exp R))) * f).coeff ((L : ℤ) + o)).coeff p) b := by
  let E := (HahnSeries.ofPowerSeries ℤ H[T;T⁻¹]).comp (PowerSeries.map i.toRingHom)
  let g (r : ℕ) := E (P ^ r) * f
  have hg (r : ℕ) : ∀ k < o, (g r).coeff k = 0 := by
    have hu : ((0 : ℤ) : WithTop ℤ) ≤ (E (P ^ r)).orderTop := by
      refine HahnSeries.le_orderTop_iff_forall.mpr fun k hk => ?_
      dsimp only [E, RingHom.comp_apply]
      rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_notin_image_support]
      rintro ⟨m,_,rfl⟩
      exact (not_lt.mpr (Int.natCast_nonneg m)) (WithTop.coe_lt_coe.mp hk)
    have hv : (o : WithTop ℤ) ≤ f.orderTop :=
      HahnSeries.le_orderTop_iff_forall.mpr fun k hk => hf k (WithTop.coe_lt_coe.mp hk)
    have ht : (o : WithTop ℤ) ≤ (g r).orderTop :=
      le_trans (by simpa using add_le_add hu hv) HahnSeries.orderTop_add_le_mul
    exact fun k hk => HahnSeries.le_orderTop_iff_forall.mp ht k (WithTop.coe_lt_coe.mpr hk)
  let y (r k : ℕ) (q : ℤ) := ((g r).coeff ((k : ℤ) + o)).coeff (q-1)
  rw [coeff_map_exp_mul i P hP f o hf L]
  refine (qrrStageOperator_window ω w pos φ weight ch hw n L hL (p+1) b A hA x y ?_ ?_).trans ?_
  · intro k hk q hlo hhi a
    simpa [y,g] using hy k hk (q-1) (by omega) (by omega) a
  · intro r k q
    have he : g (r+1) = HahnSeries.ofPowerSeries ℤ H[T;T⁻¹]
        (PowerSeries.map i.toRingHom P) * g r := by
      dsimp only [g]
      rw [pow_succ', map_mul, mul_assoc]
      rfl
    dsimp only [y]
    rw [he, coeff_ofPowerSeries_mul_shift _ _ o (hg r)]
    simp only [PowerSeries.coeff_map, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      hc, Finset.sum_mul, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun α _ =>
      Finset.sum_congr rfl fun lm _ => ?_
    rw [smul_mul_assoc, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, mul_assoc,
      LaurentPolynomial.coeff_C_mul, (LaurentPolynomial.commute_T _ _).eq,
      LaurentPolynomial.coeff_mul_T]
    ring_nf
  · simp only [y, g, E, RingHom.comp_apply, add_sub_cancel_right,
      AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_smul,
      Finsupp.smul_apply]

end HodgeAtoms.QRR
