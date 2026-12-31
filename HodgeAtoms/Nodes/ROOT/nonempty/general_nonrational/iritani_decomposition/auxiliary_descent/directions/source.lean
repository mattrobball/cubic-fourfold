module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.directions.pullbacks.api

public section

open scoped TensorProduct

namespace HodgeAtoms

/-- On a substitution by bulk generators, the auxiliary curve connection reduces
to z times coefficient differentiation. -/
theorem parameterPullbackOperators_curve_source
    {H : Type} [AddCommGroup H] [Module ℂ H] {J : Type} [Fintype J]
    (T : AlgCat.{0} ℂ) [TopologicalSpace T] {C : Type} [AddCommMonoid C]
    (d : {k : ℕ // 0 < k} → ℕ) {z a : T} {Q : C → T} {b : {k : ℕ // 0 < k} → T}
    (ops : LaurentConeBulkOperators T C d z a Q b)
    (basis : J → H) (u : J → T)
    (star : (T ⊗[ℂ] H) →+ (T ⊗[ℂ] H) →+ (T ⊗[ℂ] H))
    {Ξ : Type} (κ : Ξ → H) (χ : Ξ → C →+ ℂ) (w : Ξ → ℂ)
    (ξ : Ξ) (hκ : κ ξ = 0) (hw : w ξ = 0)
    (j : J → {k : ℕ // 0 < k}) (hu : u = fun i => b (j i)) :
    ∀ f, (parameterPullbackOperators T d ops basis u star κ χ w).2 ξ f =
      LinearMap.lTensor H (LinearMap.mulLeft ℂ z)
        (LinearMap.lTensor H (ops.curveDerivation (χ ξ) 0) f) := by
  intro f
  rw [parameterPullbackOperators_curve_of_zero T d ops basis u star κ χ w ξ hκ hw f]
  have hz : LinearMap.lTensor H (ops.curveDerivation (χ ξ) 0)
      (∑ l, basis l ⊗ₜ[ℂ] u l) = 0 := by
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro l _
    rw [hu, LinearMap.lTensor_tmul, ops.curveDerivation_b, TensorProduct.tmul_zero]
  rw [hz, map_zero, map_zero, AddMonoidHom.zero_apply, map_zero, add_zero]

end HodgeAtoms
