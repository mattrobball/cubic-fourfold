module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient
import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.degree.api

public section

open CategoryTheory

namespace HodgeAtoms

/-- If all capped virtual dimensions at level s are negative, even the coefficients
at another level vanish throughout the comparison range of level s. -/
theorem finiteBorelDescendantCoefficient_of_negative_virtual_dimension
    {D β : Type*} [Zero D] {n : ℕ} (d : D) (classes : Finset β)
    (numerical : β → D) (represented : β → Prop)
    (support : ∀ c, c ∈ classes ↔ represented c ∧ numerical c = d)
    {Y B : TopCat} {t : ℕ} (stage : FiniteBorelDescendantStage classes n t (2 * t) Y B)
    (insertions : Fin n → DirectSum ℕ (fun j => ↥(Y.singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j))) (k : Fin n → ℕ) {s q : ℕ}
    (hneg : ∀ c : classes, stage.v c + s < ∑ i, (k i : ℤ)) (hq : q ≤ 2 * s) :
    finiteBorelDescendantCoefficient d classes numerical represented support stage insertions k q =
      0 := by
  apply finiteBorelDescendantCoefficient_component_eq_zero
  intro c e _ he
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at he
  have hsum : 0 ≤ ∑ i, (e i : ℤ) := Finset.sum_nonneg fun i _ => by omega
  specialize hneg c
  omega

end HodgeAtoms
