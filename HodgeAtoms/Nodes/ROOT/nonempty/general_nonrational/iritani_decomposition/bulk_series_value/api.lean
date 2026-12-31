module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_series_value
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_series_value
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Data.Finset.Sort

public section

namespace HodgeAtoms

/-- Unfolding equation for `IsBulkSeriesValue`: `y` is the value at `β` of the signed series
with coefficients `x` iff there exists a bulk-free family `lam` indexed by `D × (K →₀ ℕ)` whose
`lc`-coefficients match `x` along `curve` and whose ordered monomial sum converges to `y`. -/
theorem isBulkSeriesValue_iff {T : Type} [Ring T] [Algebra ℂ T] [TopologicalSpace T]
    {C : Type} [AddCommMonoid C] {d : {k : ℕ // 0 < k} → ℕ}
    {z a : T} {Q : C → T} {b : {k : ℕ // 0 < k} → T}
    (ops : LaurentConeBulkOperators T C d z a Q b)
    (lc : C → ℤ → ℤ → T → ℂ) {K D : Type} [LinearOrder K] (curve : D → C) (β : K → T)
    (x : D → (K →₀ ℕ) → ℤ → ℤ → ℂ) (y : T) :
    IsBulkSeriesValue ops lc curve β x y ↔
      ∃ lam : D × (K →₀ ℕ) → T,
        (∀ t k, ops.bulkDerivative k (lam t) = 0) ∧
        (∀ t c k ζ, lc c k ζ (lam t) = @ite ℂ (c = curve t.1) (Classical.propDecidable _)
          (x t.1 t.2 k ζ) 0) ∧
        HasSum (fun t => lam t * ((t.2.support.sort).map fun i => β i ^ t.2 i).prod) y := by
  rfl

end HodgeAtoms
