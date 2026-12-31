module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Data.Finset.Sort

public section

namespace HodgeAtoms

/-- `y` is the value of the signed series with coefficients `x d m k ζ` at bulk arguments
`β`. -/
def IsBulkSeriesValue {T : Type} [Ring T] [Algebra ℂ T] [TopologicalSpace T]
    {C : Type} [AddCommMonoid C] {d : {k : ℕ // 0 < k} → ℕ}
    {z a : T} {Q : C → T} {b : {k : ℕ // 0 < k} → T}
    (ops : LaurentConeBulkOperators T C d z a Q b)
    (lc : C → ℤ → ℤ → T → ℂ) {K D : Type} [LinearOrder K] (curve : D → C) (β : K → T)
    (x : D → (K →₀ ℕ) → ℤ → ℤ → ℂ) (y : T) : Prop :=
  ∃ lam : D × (K →₀ ℕ) → T,
    (∀ t k, ops.bulkDerivative k (lam t) = 0) ∧
    (∀ t c k ζ, lc c k ζ (lam t) = @ite ℂ (c = curve t.1) (Classical.propDecidable _)
      (x t.1 t.2 k ζ) 0) ∧
    HasSum (fun t => lam t * ((t.2.support.sort).map fun i => β i ^ t.2 i).prod) y

theorem IsBulkSeriesValue.map {T : Type} [Ring T] [Algebra ℂ T] [TopologicalSpace T]
    {C : Type} [AddCommMonoid C] {d : {k : ℕ // 0 < k} → ℕ}
    {z a : T} {Q : C → T} {b : {k : ℕ // 0 < k} → T}
    {ops : LaurentConeBulkOperators T C d z a Q b}
    {lc : C → ℤ → ℤ → T → ℂ} {K D : Type} [LinearOrder K] {curve : D → C} {β : K → T}
    {x : D → (K →₀ ℕ) → ℤ → ℤ → ℂ} {y : T} (h : IsBulkSeriesValue ops lc curve β x y)
    {σ : T →ₐ[ℂ] T} {b' : {k : ℕ // 0 < k} → T} (hσ : IsBulkFreeSubstitution ops σ b')
    (hc : Continuous σ) :
    IsBulkSeriesValue ops lc curve (fun i => σ (β i)) x (σ y) := by
  obtain ⟨lam, h0, h1, h2⟩ := h
  refine ⟨lam, h0, h1, ?_⟩
  have h3 := h2.map σ.toRingHom.toAddMonoidHom hc
  convert h3 using 1
  funext t
  simp [hσ.2 _ (h0 t), map_list_prod, List.map_map, Function.comp_def]

end HodgeAtoms
