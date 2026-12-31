module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.base_map_taylor.super_poly_series_coeff_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.base_map_taylor.super_poly_series_coeff_map.api
public import Mathlib.LinearAlgebra.DirectSum.Finsupp
public import Mathlib.LinearAlgebra.Finsupp.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.Polynomial.Basic

public noncomputable section

open scoped TensorProduct

namespace HodgeAtoms

/-- Coefficientwise existence and uniqueness for `superPolySeriesCoeffMap`: over finite
basis index types for `V` and for the exterior algebra, every family of values
`v k e : V ⊗ exterior` which is zero for almost all `k` at each fixed `e` comes from a
unique element of `V ⊗ (MvPowerSeries even (Polynomial) ⊗ exterior)`. -/
theorem superPolySeriesCoeffMap_existsUnique {R : Type*} [CommRing R]
    {V : Type*} [AddCommGroup V] [Module R V] {ι : Type*} (w : ι → ℤ)
    {ιV ιΩ : Type*} [Fintype ιV] [Fintype ιΩ]
    (bV : Module.Basis ιV R V)
    (bΩ : Module.Basis ιΩ R (ExteriorAlgebra R ({α : ι // Odd (w α)} →₀ R)))
    (v : ℕ → ({α : ι // Even (w α)} →₀ ℕ) →
      V ⊗[R] ExteriorAlgebra R ({α : ι // Odd (w α)} →₀ R))
    (hv : ∀ e, {k : ℕ | v k e ≠ 0}.Finite) :
    ∃! t : V ⊗[R] (MvPowerSeries {α : ι // Even (w α)} (Polynomial R) ⊗[R]
        ExteriorAlgebra R ({α : ι // Odd (w α)} →₀ R)),
      ∀ (k : ℕ) (e : {α : ι // Even (w α)} →₀ ℕ),
        superPolySeriesCoeffMap R V w k e t = v k e := by
  classical
  -- The component identification `Φ` and its value on pure tensors.
  let Φ : V ⊗[R] (MvPowerSeries {α : ι // Even (w α)} (Polynomial R) ⊗[R]
        ExteriorAlgebra R ({α : ι // Odd (w α)} →₀ R)) ≃ₗ[R]
      (ιV → ιΩ → MvPowerSeries {α : ι // Even (w α)} (Polynomial R)) :=
    ((TensorProduct.congr bV.repr (LinearEquiv.refl R _)).trans
      ((TensorProduct.finsuppLeft R R R _ ιV).trans
        (Finsupp.mapRange.linearEquiv (TensorProduct.lid R _)))).trans
      ((Finsupp.mapRange.linearEquiv
        ((TensorProduct.comm R _ _).trans
          ((TensorProduct.congr bΩ.repr (LinearEquiv.refl R _)).trans
            ((TensorProduct.finsuppLeft R R R _ ιΩ).trans
              (Finsupp.mapRange.linearEquiv (TensorProduct.lid R _)))))).trans
        ((Finsupp.linearEquivFunOnFinite R _ ιV).trans
          (LinearEquiv.piCongrRight fun _ => Finsupp.linearEquivFunOnFinite R _ ιΩ)))
  have hΦtmul : ∀ (vv : V) (f : MvPowerSeries {α : ι // Even (w α)} (Polynomial R))
      (ω : ExteriorAlgebra R ({α : ι // Odd (w α)} →₀ R)) (i : ιV) (j : ιΩ),
      Φ (vv ⊗ₜ[R] (f ⊗ₜ[R] ω)) i j = (bV.repr vv i * bΩ.repr ω j) • f := by
    intro vv f ω i j
    simp [Φ, TensorProduct.congr_tmul, smul_smul]
  -- The coefficient formula for `superPolySeriesCoeffMap` in terms of `Φ`.
  have hformula : ∀ (t : V ⊗[R] (MvPowerSeries {α : ι // Even (w α)} (Polynomial R) ⊗[R]
        ExteriorAlgebra R ({α : ι // Odd (w α)} →₀ R))) (k : ℕ)
      (e : {α : ι // Even (w α)} →₀ ℕ),
      superPolySeriesCoeffMap R V w k e t =
        ∑ i, ∑ j, ((MvPowerSeries.coeff e (Φ t i j)).coeff k) • (bV i ⊗ₜ[R] bΩ j) := by
    intro t k e
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul vv u =>
      induction u using TensorProduct.induction_on with
      | zero => simp [hΦtmul]
      | tmul f ω =>
        rw [superPolySeriesCoeffMap_tmul]
        have hcoeff : ∀ i j, ((MvPowerSeries.coeff e (Φ (vv ⊗ₜ[R] (f ⊗ₜ[R] ω)) i j)).coeff k) =
            (bV.repr vv i * bΩ.repr ω j) * ((MvPowerSeries.coeff e f).coeff k) := by
          intro i j
          rw [hΦtmul]
          show ((bV.repr vv i * bΩ.repr ω j) • (MvPowerSeries.coeff e f)).coeff k = _
          rw [Polynomial.coeff_smul, smul_eq_mul]
        rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by
          rw [hcoeff i j]))]
        have hsumV : (∑ i, bV.repr vv i • bV i) = vv := bV.sum_repr vv
        have hsumΩ : (∑ j, bΩ.repr ω j • bΩ j) = ω := bΩ.sum_repr ω
        have hωsum : (∑ j, (bΩ.repr ω j * ((MvPowerSeries.coeff e f).coeff k)) • bΩ j) =
            ((MvPowerSeries.coeff e f).coeff k) • ω := by
          rw [Finset.sum_congr rfl (fun j _ => by
            rw [smul_smul, mul_comm] :
            ∀ j ∈ Finset.univ, (bΩ.repr ω j * ((MvPowerSeries.coeff e f).coeff k)) • bΩ j =
              ((MvPowerSeries.coeff e f).coeff k) • (bΩ.repr ω j • bΩ j)),
            ← Finset.smul_sum, hsumΩ]
        calc vv ⊗ₜ[R] (((MvPowerSeries.coeff e f).coeff k) • ω)
            = (∑ i, bV.repr vv i • bV i) ⊗ₜ[R]
              (∑ j, (bΩ.repr ω j * ((MvPowerSeries.coeff e f).coeff k)) • bΩ j) := by
              rw [hsumV, hωsum]
          _ = ∑ i, ∑ j, ((bV.repr vv i * bΩ.repr ω j) *
              ((MvPowerSeries.coeff e f).coeff k)) • (bV i ⊗ₜ[R] bΩ j) := by
              rw [TensorProduct.sum_tmul]
              apply Finset.sum_congr rfl
              intro i _
              rw [TensorProduct.smul_tmul, TensorProduct.tmul_smul, TensorProduct.tmul_sum, Finset.smul_sum]
              apply Finset.sum_congr rfl
              intro j _
              rw [TensorProduct.tmul_smul, smul_smul, mul_assoc]
      | add u₁ u₂ hu₁ hu₂ => simp [TensorProduct.tmul_add, map_add, hu₁, hu₂, Finset.sum_add_distrib, add_smul]
    | add x y hx hy => simp [map_add, hx, hy, Finset.sum_add_distrib, add_smul]
  -- Joint injectivity of the coefficient maps.
  have hinj : ∀ t : V ⊗[R] (MvPowerSeries {α : ι // Even (w α)} (Polynomial R) ⊗[R]
        ExteriorAlgebra R ({α : ι // Odd (w α)} →₀ R)),
      (∀ (k : ℕ) (e : {α : ι // Even (w α)} →₀ ℕ),
        superPolySeriesCoeffMap R V w k e t = 0) → t = 0 := by
    intro t ht
    have hcoeff : ∀ (i : ιV) (j : ιΩ) (k : ℕ) (e : {α : ι // Even (w α)} →₀ ℕ),
        ((MvPowerSeries.coeff e (Φ t i j)).coeff k) = 0 := by
      intro i j k e
      have h := ht k e
      rw [hformula t k e] at h
      have h2 := congrArg (fun z => (bV.tensorProduct bΩ).repr z (i, j)) h
      simp only [map_zero, Finsupp.zero_apply] at h2
      simp only [map_sum, Finsupp.finsetSum_apply, ← Module.Basis.tensorProduct_apply,
        Module.Basis.repr_self, map_smul, Finsupp.smul_apply, Finsupp.single_apply,
        smul_eq_mul, Prod.mk.injEq, ite_and, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true] at h2
      simpa [Finset.sum_ite_eq, Finset.sum_ite_eq'] using h2
    have hΦ0 : Φ t = 0 := by
      funext i j
      apply MvPowerSeries.ext
      intro e
      have h1 : MvPowerSeries.coeff e (Φ t i j) = 0 := by
        apply Polynomial.ext
        intro k
        rw [hcoeff i j k e]
        simp
      rw [h1]
      simp
    exact Φ.injective (by rw [hΦ0, map_zero])
  -- The component power series of the element with prescribed coefficients.
  let F : ιV → ιΩ → MvPowerSeries {α : ι // Even (w α)} (Polynomial R) := fun i j e =>
    ∑ k ∈ (hv e).toFinset, Polynomial.C ((bV.tensorProduct bΩ).repr (v k e) (i, j)) * Polynomial.X ^ k
  have hFcoeff : ∀ (i : ιV) (j : ιΩ) (k : ℕ) (e : {α : ι // Even (w α)} →₀ ℕ),
      ((MvPowerSeries.coeff e (F i j)).coeff k) = (bV.tensorProduct bΩ).repr (v k e) (i, j) := by
    intro i j k e
    show (∑ k' ∈ (hv e).toFinset,
      Polynomial.C ((bV.tensorProduct bΩ).repr (v k' e) (i, j)) * Polynomial.X ^ k').coeff k =
        (bV.tensorProduct bΩ).repr (v k e) (i, j)
    by_cases hk : k ∈ (hv e).toFinset
    · simp [Polynomial.coeff_sum, Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq, hk]
    · have hv0 : v k e = 0 := by
        by_contra hc
        exact hk ((Set.Finite.mem_toFinset (hv e)).mpr hc)
      simp [Polynomial.coeff_sum, Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq, hk, hv0]
  have htEq : ∀ (k : ℕ) (e : {α : ι // Even (w α)} →₀ ℕ),
      superPolySeriesCoeffMap R V w k e (Φ.symm F) = v k e := by
    intro k e
    rw [hformula (Φ.symm F) k e]
    simp only [LinearEquiv.apply_symm_apply]
    rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by
      rw [hFcoeff i j k e]))]
    rw [← Fintype.sum_prod_type (fun p : ιV × ιΩ => (bV.tensorProduct bΩ).repr (v k e) p • (bV p.1 ⊗ₜ[R] bΩ p.2))]
    rw [Finset.sum_congr rfl (fun p _ => by rw [← Module.Basis.tensorProduct_apply])]
    exact (bV.tensorProduct bΩ).sum_repr (v k e)
  refine ⟨Φ.symm F, htEq, ?_⟩
  intro y hy
  have h0 : y - Φ.symm F = 0 := by
    apply hinj
    intro k e
    rw [map_sub, hy k e, htEq k e, sub_self]
  exact sub_eq_zero.mp h0

end HodgeAtoms
