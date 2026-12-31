module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_series_value
public import Mathlib.Topology.Algebra.InfiniteSum.Module
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Data.Matrix.Mul
public import HodgeAtoms.Nodes.«def».iritani.novikov_super_substitution
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_series_linear_subst
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_series_linear_subst.linear_subst_coeff
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.coefficients
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_matrix_equivariance.value_sum
import Mathlib.Algebra.BigOperators.Ring.Finset

public section
namespace HodgeAtoms

set_option quotPrecheck false
local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- Evaluation of a covariant coordinate family intertwines a bulk-free
substitution inducing the same linear change of variables. -/
theorem IsBulkSeriesValue.coordinate_action
    {T : Type} [Ring T] [Algebra ℂ T] [TopologicalSpace T] [T2Space T]
    [ContinuousAdd T] [ContinuousConstSMul ℂ T]
    {C : Type} [AddCommMonoid C] {d : {k : ℕ // 0 < k} → ℕ}
    {z a : T} {Q : C → T} {b : {k : ℕ // 0 < k} → T}
    {ops : LaurentConeBulkOperators T C d z a Q b}
    {lc : C → ℤ → ℤ → T → ℂ} (hlc : ∀ c k ζ, IsLinearMap ℂ (lc c k ζ))
    (hext : ∀ u v : T, (∀ k, ops.bulkDerivative k u = 0) → (∀ k, ops.bulkDerivative k v = 0) →
      (∀ c k ζ, lc c k ζ u = lc c k ζ v) → u = v)
    {K D : Type} [Fintype K] [LinearOrder K] [AddCommMonoid D]
    {p : K → ZMod 2} {e : D →+ ℝ} {curve : D → C} {β : K → T}
    (hcomm : ∀ i j, β i * β j = (if p i = 1 ∧ p j = 1 then (-1 : ℂ) else 1) • (β j * β i))
    (hsq : ∀ i, p i = 1 → β i * β i = 0)
    (U : Matrix K K ℂ) {σ : T →ₐ[ℂ] T} {b' : {k : ℕ // 0 < k} → T}
    (hσ : IsBulkFreeSubstitution ops σ b') (hcont : Continuous σ)
    (hβ : ∀ i, σ (β i) = ∑ j, U i j • β j)
    (x : K → 𝒮(p,e,LaurentSeries ℂ)) (y : K → T)
    (hy : ∀ i, IsBulkSeriesValue ops lc curve β
        (fun d m k ζ => if ζ = 0 then (((x i).coeff d).coeff m).coeff k else 0) (y i)) :
    let scalar (x : LaurentSeries ℂ) : 𝒮(p,e,LaurentSeries ℂ) := TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.C p _ x)
    let gen (i : K) : 𝒮(p,e,LaurentSeries ℂ) :=
      TauCeti.NovikovSeries.single 0 (TauCeti.SuperMvPowerSeries.X p _ i)
    let lin (i : K) := ∑ j, scalar (HahnSeries.C (U i j)) * gen j
    (∀ i, NovikovSuperSubstitution p e lin (x i)
      (∑ j, scalar (HahnSeries.C (U i j)) * x j)) →
    ∀ i, σ (y i) = ∑ j, U i j • y j := by
  intro scalar gen lin hs i
  have h₁ := (hy i).map hσ hcont
  rw [funext hβ] at h₁
  have h₂ := IsBulkSeriesValue.linearCombination hlc (U i) hy
  refine IsBulkSeriesValue.eq_of_linear_subst hlc hext hcomm hsq ?_ h₁ h₂
  intro d m k ζ
  by_cases h : ζ = 0
  · simp only [h, ite_true]
    refine Eq.trans ?_ (novikovSuperSubstitution_lin_coeff p e U (hs i) d m k)
    unfold scalar
    rw [TauCeti.NovikovSeries.coeff_sum, superCoeff_sum, HahnSeries.coeff_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [TauCeti.NovikovSeries.coeff_single_zero_mul, TauCeti.SuperMvPowerSeries.coeff_C_mul,
      HahnSeries.C_apply, HahnSeries.coeff_single_mul, sub_zero]
  · simp [h]

end HodgeAtoms
