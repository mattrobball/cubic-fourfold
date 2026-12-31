module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child1
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.PowerSeries.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.initial_comparison_equivariant.base_component_equivariant.gysin_ring_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.mirror_maps_fixed.base_mirror_origin_fixed.raw_euler_origin
import TauCeti.Algebra.Polynomial.Laurent.Coeff

public noncomputable section

open CategoryTheory MonoidalCategory
open scoped Classical

namespace HodgeAtoms

/-- Multiplying the raw Euler series by a constant class amounts to inserting its pullback in every
Gysin image, by the projection formula. -/
theorem rawEulerSeries_mul_C {A B : Type} [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B]
    (f : A →ₗ[ℂ] B) (a : A) (b : B) (hf : ∀ v, f (v * a) = f v * b) (prod : ℕ → Polynomial A) :
    (PowerSeries.mk fun k : ℕ => if k = 0 then (1 : LaurentPolynomial B) else
        ∑ m ∈ (prod k).support, LaurentPolynomial.C ((k.factorial : ℂ)⁻¹ • f ((prod k).coeff m)) *
          LaurentPolynomial.T ((m : ℤ) - k)) * PowerSeries.C (LaurentPolynomial.C b) =
      PowerSeries.mk fun k : ℕ => if k = 0 then LaurentPolynomial.C b else
        ∑ m ∈ (prod k * (Polynomial.C a * ((k : ℂ) • (Polynomial.X : Polynomial A)) ^ 0)).support,
          LaurentPolynomial.C ((k.factorial : ℂ)⁻¹ • f ((prod k *
            (Polynomial.C a * ((k : ℂ) • (Polynomial.X : Polynomial A)) ^ 0)).coeff m)) *
          LaurentPolynomial.T ((m : ℤ) - k) := by
  refine PowerSeries.ext fun k => ?_
  rw [PowerSeries.coeff_mul_C, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  by_cases hk : k = 0
  · rw [ite_eq_left hk, ite_eq_left hk, one_mul]
  rw [ite_eq_right hk, ite_eq_right hk, pow_zero, mul_one]
  have h1 : (∑ m ∈ (prod k).support, LaurentPolynomial.C ((k.factorial : ℂ)⁻¹ •
        f ((prod k).coeff m)) * LaurentPolynomial.T ((m : ℤ) - k)) * LaurentPolynomial.C b =
      ∑ m ∈ (prod k).support, LaurentPolynomial.C ((k.factorial : ℂ)⁻¹ •
        f ((prod k).coeff m * a)) * LaurentPolynomial.T ((m : ℤ) - k) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_assoc, LaurentPolynomial.T_mul, ← mul_assoc, ← map_mul, smul_mul_assoc, ← hf]
  rw [h1]
  refine LaurentPolynomial.ext fun z => ?_
  refine (baseEuler_shifted_coeff (prod k) (fun v => (k.factorial : ℂ)⁻¹ • f (v * a))
    (by rw [zero_mul, map_zero, smul_zero]) k z).trans ?_
  refine Eq.trans ?_ (baseEuler_shifted_coeff (prod k * Polynomial.C a)
    (fun v => (k.factorial : ℂ)⁻¹ • f v) (by rw [map_zero, smul_zero]) k z).symm
  simp only [Polynomial.coeff_mul_C]

/-- The raw series of an exceptional class: a scalar on the inserted class can be moved out of the
insertion. -/
theorem rawExceptionalSeries_smul {A B : Type} [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B]
    (push : A → B) (f : A →ₗ[ℂ] B) (hp : push = f) (a a' : A) (c : ℂ) (ha : a' = c • a) (t : ℕ)
    (prod : ℕ → Polynomial A) :
    (PowerSeries.mk fun k : ℕ => if k = 0 then (0 : LaurentPolynomial B) else
        ∑ m ∈ (prod k * (c • (Polynomial.C a *
            ((k : ℂ) • (Polynomial.X : Polynomial A)) ^ t))).support,
          LaurentPolynomial.C ((k.factorial : ℂ)⁻¹ • push ((prod k * (c • (Polynomial.C a *
            ((k : ℂ) • (Polynomial.X : Polynomial A)) ^ t))).coeff m)) *
          LaurentPolynomial.T ((m : ℤ) - k)) =
      PowerSeries.mk fun k : ℕ => if k = 0 then LaurentPolynomial.C (0 : B) else
        ∑ m ∈ (prod k * (Polynomial.C a' * ((k : ℂ) • (Polynomial.X : Polynomial A)) ^ t)).support,
          LaurentPolynomial.C ((k.factorial : ℂ)⁻¹ • f ((prod k *
            (Polynomial.C a' * ((k : ℂ) • (Polynomial.X : Polynomial A)) ^ t)).coeff m)) *
          LaurentPolynomial.T ((m : ℤ) - k) := by
  subst hp ha
  rw [map_zero, ← Polynomial.smul_C]
  simp only [smul_mul_assoc]

/-- The raw series of the zero class vanishes. -/
theorem rawSeries_zero {A B : Type} [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B]
    (f : A →ₗ[ℂ] B) (a : A) (ha : a = 0) (t : ℕ) (prod : ℕ → Polynomial A) :
    (PowerSeries.mk fun k : ℕ => if k = 0 then LaurentPolynomial.C (0 : B) else
        ∑ m ∈ (prod k * (Polynomial.C a * ((k : ℂ) • (Polynomial.X : Polynomial A)) ^ t)).support,
          LaurentPolynomial.C ((k.factorial : ℂ)⁻¹ • f ((prod k *
            (Polynomial.C a * ((k : ℂ) • (Polynomial.X : Polynomial A)) ^ t)).coeff m)) *
          LaurentPolynomial.T ((m : ℤ) - k)) = 0 := by
  subst ha
  refine PowerSeries.ext fun k => ?_
  rw [PowerSeries.coeff_mk, map_zero, map_zero, zero_mul, mul_zero, Polynomial.support_zero,
    Finset.sum_empty, ite_self, map_zero]

/-- The Gysin map on the total ordinary cohomology, assembled from its homogeneous pieces, is the
finite sum over the support of the class. -/
theorem gysinTotal_eq_sum
    {d x : ℕ} {Y X : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (Fin d → ℝ) Y]
    [CompactSpace Y] [TopologicalSpace X] [T2Space X] [ChartedSpace (Fin x → ℝ) X]
    [CompactSpace X]
    (oY : TauCeti.HomologicalOrientation Y (Fin d → ℝ) d)
    (oX : TauCeti.HomologicalOrientation X (Fin x → ℝ) x)
    (j : TopCat.of Y ⟶ TopCat.of X) (s : ℕ) (hs : d + s = x) (v : OrdinaryCohomologyRing Y ℂ) :
    (DirectSum.toModule ℂ ℕ (OrdinaryCohomologyRing X ℂ) fun k =>
        (DirectSum.lof ℂ ℕ _ (k + s)).comp
          (bettiOrientedGysinPushforward ℂ d x Y X oY oX j k (k + s) (by omega))) v =
      ∑ m ∈ v.support, DirectSum.of _ (m + s)
        (bettiOrientedGysinPushforward ℂ d x Y X oY oX j m (m + s) (by omega) (v m)) := by
  refine (congrArg _ (DirectSum.sum_support_of v)).symm.trans ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← DirectSum.lof_eq_of ℂ ℕ (fun j => ((TopCat.of Y).singularCohomology
    (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j : Type)) k (v k), DirectSum.toModule_lof,
    LinearMap.comp_apply, DirectSum.lof_eq_of]

/-- The projection formula for the total Gysin map. -/
theorem gysinTotal_mul_pullback
    {d x : ℕ} {Y X : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (Fin d → ℝ) Y]
    [CompactSpace Y] [TopologicalSpace X] [T2Space X] [ChartedSpace (Fin x → ℝ) X]
    [CompactSpace X]
    (oY : TauCeti.HomologicalOrientation Y (Fin d → ℝ) d)
    (oX : TauCeti.HomologicalOrientation X (Fin x → ℝ) x)
    (j : TopCat.of Y ⟶ TopCat.of X) (s : ℕ) (hs : d + s = x)
    (v : OrdinaryCohomologyRing Y ℂ) (b : OrdinaryCohomologyRing X ℂ) :
    let gys : OrdinaryCohomologyRing Y ℂ →ₗ[ℂ] OrdinaryCohomologyRing X ℂ :=
      DirectSum.toModule ℂ ℕ _ fun k =>
        (DirectSum.lof ℂ ℕ _ (k + s)).comp
          (bettiOrientedGysinPushforward ℂ d x Y X oY oX j k (k + s) (by omega))
    gys (v * ordinaryCohomologyPullback ℂ j.hom b) = gys v * b := by
  intro gys
  refine (gysinTotal_eq_sum oY oX j s hs _).trans ?_
  refine (bettiOrientedGysinPushforward_ring_mul_pullback oY oX j s hs v b).trans ?_
  exact congrArg (· * b) (gysinTotal_eq_sum oY oX j s hs v).symm

end HodgeAtoms
