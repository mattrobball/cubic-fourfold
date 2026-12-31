module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_series_value
public import Mathlib.Topology.Algebra.InfiniteSum.Module
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Data.Matrix.Mul
public import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution
public import Mathlib.Algebra.Polynomial.Laurent
import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_matrix_equivariance.odd_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_matrix_equivariance.conj_coeff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_series_linear_subst
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_series_linear_subst.linear_subst_coeff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_matrix_equivariance.value_sum
import Mathlib.Algebra.BigOperators.Ring.Finset

public section
namespace HodgeAtoms

set_option quotPrecheck false
local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- Row signs of a loop matrix depend only on the row block and the odd
degree of the bulk monomial. Undoing the signs in the input to evaluation
therefore gives ordinary conjugation of the evaluated entries. -/
theorem IsBulkSeriesValue.matrix_action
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
    (hU : ∀ i j, U i j ≠ 0 → p i = p j)
    (V : Matrix K K ℂ) (sign : K → ℕ → ℂ)
    (hsign : ∀ i r, U i r ≠ 0 → sign i = sign r)
    (x : Matrix K K (𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ)))) (y : K → K → T)
    (hy : ∀ i j, IsBulkSeriesValue ops lc curve β
      (fun d m k ζ => sign i (TauCeti.oddDegree p m) *
        ((((x i j).coeff d).coeff m).coeff k).coeff ζ) (y i j)) :
    let scalar (x : LaurentSeries ℂ) : 𝒮(p,e,LaurentSeries ℂ) := TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.C p _ x)
    let gen (i : K) : 𝒮(p,e,LaurentSeries ℂ) :=
      TauCeti.NovikovSeries.single 0 (TauCeti.SuperMvPowerSeries.X p _ i)
    let lin (i : K) := ∑ j, scalar (HahnSeries.C (U i j)) * gen j
    let lift (w : ℂ) : 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ)) :=
      TauCeti.NovikovSeries.single 0
        (TauCeti.SuperMvPowerSeries.C p _ (HahnSeries.C (LaurentPolynomial.C w)))
    (∀ i j, IsLoopBulkSubstitution p e lin (x i j) ((U.map lift * x * V.map lift) i j)) →
    ∀ i j, σ (y i j) = ∑ l, V l j • ∑ r, U i r • y r l := by
  intro scalar gen lin lift hs i j
  have h₁ := (hy i j).map hσ hcont
  rw [funext hβ] at h₁
  have h₂ := IsBulkSeriesValue.linearCombination hlc (fun l => V l j)
    (fun l => IsBulkSeriesValue.linearCombination hlc (U i) (fun r => hy r l))
  refine IsBulkSeriesValue.eq_of_linear_subst hlc hext hcomm hsq ?_ h₁ h₂
  intro d m k ζ
  obtain ⟨az, bz, hc, hab⟩ := (isLoopBulkSubstitution_iff _ _ _ _ _).mp (hs i j) ζ
  trans sign i (TauCeti.oddDegree p m) * (((bz.coeff d).coeff m).coeff k)
  · rw [(hc d m k).2, descendantMatrix_conj_coeff U V x i j d m k ζ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    conv_rhs => rw [mul_left_comm (sign i _), Finset.mul_sum (a := sign i (TauCeti.oddDegree p m))]
    refine congrArg (fun c => V l j * c) (Finset.sum_congr rfl fun r _ => ?_)
    by_cases hr : U i r = 0
    · simp [hr]
    · rw [hsign i r hr, mul_left_comm]
  · rw [novikovSuperSubstitution_lin_coeff p e U hab, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    let c := ((((n.support.sort).map fun r =>
      (∑ t, U r t • TauCeti.SuperMvPowerSeries.X p (AlgHom.id ℂ ℂ) t) ^ n r).prod).coeff m)
    rw [(hc d n k).1, mul_left_comm]
    by_cases hn : c = 0
    · simp only [show ((((n.support.sort).map fun r =>
        (∑ t, U r t • TauCeti.SuperMvPowerSeries.X p (AlgHom.id ℂ ℂ) t) ^ n r).prod).coeff m) = 0
        from hn, zero_mul]
    · rw [orderedMonomial_linear_preserves_oddDegree p U hU n m hn]

end HodgeAtoms
