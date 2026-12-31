module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.formula.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.rational_integration
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison.betti_hc_cochain_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.dual_basis

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum

namespace HodgeAtoms

/-- A nonzero descendant with individually homogeneous entries has the
specified total degree, without having to present the tuple as a dependent sum. -/
theorem descendantCorrelators_one_degree_sum
    (Y : SmoothProjectiveComplexVariety) (n : ℕ) (b : Fin n → ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    let H : ℕ → Type := fun r =>
      ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℚ ℚ) ℚ
        (ModuleCat.of ℚ ℚ) r)
    ∀ (x : Fin n → ⨁ r : ℕ, H r) (e : Fin n → ℕ),
      (∀ i, ∃ a : H (e i), x i = DirectSum.of H (e i) a) →
      (descendantCorrelators Y n b).1 β x ≠ 0 →
      ((∑ i, e i : ℕ) : ℤ) = 2 * descendantCycleDim Y n b β := by
  intro H x e hx h
  choose a ha using hx
  rw [funext ha] at h
  exact of_not_not fun hne => h
    (descendantCorrelators_one_eq_zero_of_homogeneous_degree Y n b β e a hne)

/-- Prepending a homogeneous entry prepends its degree. -/
theorem homogeneous_fin_cons {H : ℕ → Type} [∀ r, AddCommMonoid (H r)] {n : ℕ}
    {x : Fin n → ⨁ r, H r} {e : Fin n → ℕ}
    (hx : ∀ i, ∃ a : H (e i), x i = DirectSum.of H (e i) a)
    {k : ℕ} (y : H k) :
    ∀ i : Fin (n+1), ∃ a : H (Fin.cons (α := fun _ => ℕ) k e i),
      Fin.cons (α := fun _ => ⨁ r, H r) (DirectSum.of H k y) x i =
        DirectSum.of H (Fin.cons (α := fun _ => ℕ) k e i) a := by
  intro i
  cases i using Fin.cases with
  | zero => exact ⟨y, rfl⟩
  | succ j => exact hx j

/-- Appending a homogeneous entry appends its degree. -/
theorem homogeneous_fin_snoc {H : ℕ → Type} [∀ r, AddCommMonoid (H r)] {n : ℕ}
    {x : Fin n → ⨁ r, H r} {e : Fin n → ℕ}
    (hx : ∀ i, ∃ a : H (e i), x i = DirectSum.of H (e i) a)
    {k : ℕ} (y : H k) :
    ∀ i : Fin (n+1), ∃ a : H (Fin.snoc (α := fun _ => ℕ) e k i),
      Fin.snoc (α := fun _ => ⨁ r, H r) x (DirectSum.of H k y) i =
        DirectSum.of H (Fin.snoc (α := fun _ => ℕ) e k i) a := by
  intro i
  let P := fun (d : ℕ) (z : ⨁ r, H r) => ∃ a : H d, z = DirectSum.of H d a
  change P (Fin.snoc (α := fun _ => ℕ) e k i) (Fin.snoc (α := fun _ => ⨁ r, H r) x (DirectSum.of H k y) i)
  cases i using Fin.lastCases with
  | last => simp only [Fin.snoc_last]; exact ⟨y, rfl⟩
  | cast j => simp only [Fin.snoc_castSucc]; exact hx j

end HodgeAtoms
