module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_series_value
public import Mathlib.Topology.Algebra.InfiniteSum.Module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_series_value.api
import Mathlib.Algebra.BigOperators.Ring.Finset

public section
namespace HodgeAtoms

/-- Finite linear combinations of values can be computed by taking the same
linear combination on each curve, bulk and Laurent coefficient. -/
theorem IsBulkSeriesValue.linearCombination
    {T : Type} [Ring T] [Algebra ℂ T] [TopologicalSpace T]
    [ContinuousAdd T] [ContinuousConstSMul ℂ T]
    {C : Type} [AddCommMonoid C] {d : {k : ℕ // 0 < k} → ℕ}
    {z a : T} {Q : C → T} {b : {k : ℕ // 0 < k} → T}
    {ops : LaurentConeBulkOperators T C d z a Q b}
    {lc : C → ℤ → ℤ → T → ℂ} (hlc : ∀ c k ζ, IsLinearMap ℂ (lc c k ζ))
    {K D : Type} [LinearOrder K] {curve : D → C} {β : K → T}
    {J : Type} [Fintype J] (u : J → ℂ)
    {x : J → D → (K →₀ ℕ) → ℤ → ℤ → ℂ} {y : J → T}
    (h : ∀ j, IsBulkSeriesValue ops lc curve β (x j) (y j)) :
    IsBulkSeriesValue ops lc curve β
      (fun d m k ζ => ∑ j, u j * x j d m k ζ) (∑ j, u j • y j) := by
  classical
  have hex := fun j => (isBulkSeriesValue_iff ops lc curve β (x j) (y j)).mp (h j)
  let w (j : J) := (hex j).choose
  have hw (j : J) := (hex j).choose_spec
  refine (isBulkSeriesValue_iff _ _ _ _ _ _).mpr ⟨fun t => ∑ j, u j • w j t, ?_, ?_, ?_⟩
  · intro t k
    rw [map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [map_smul, show ops.bulkDerivative k (w j t) = 0 from (hw j).1 t k, smul_zero]
  · intro t c k ζ
    let L : T →ₗ[ℂ] ℂ := (hlc c k ζ).mk'
    change L (∑ j, u j • w j t) = _
    rw [map_sum]
    have hc (j : J) : L (w j t) =
        if c = curve t.1 then x j t.1 t.2 k ζ else 0 := (hw j).2.1 t c k ζ
    by_cases he : c = curve t.1 <;> simp [map_smul, hc, he]
  · let F (j : J) (t : D × (K →₀ ℕ)) :=
      u j • (w j t * ((t.2.support.sort).map fun i => β i ^ t.2 i).prod)
    have hs (j : J) : HasSum (F j) (u j • y j) :=
      HasSum.const_smul (u j) (hw j).2.2
    refine (hasSum_sum (f := F) (a := fun j => u j • y j) (s := Finset.univ)
      (fun j _ => hs j)).congr_fun ?_
    intro t
    simp only [F, Finset.sum_mul, Algebra.smul_mul_assoc]

end HodgeAtoms
