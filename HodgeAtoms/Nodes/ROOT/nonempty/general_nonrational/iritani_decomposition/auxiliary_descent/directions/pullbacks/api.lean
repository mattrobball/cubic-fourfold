module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback

public section

open scoped TensorProduct

namespace HodgeAtoms

/-- In a direction with zero Kirwan class and zero Laurent weight the curve
operator has only the differentiated parameter as its multiplication term. -/
theorem parameterPullbackOperators_curve_of_zero
    {H : Type} [AddCommGroup H] [Module ℂ H] {J : Type} [Fintype J]
    (T : AlgCat.{0} ℂ) [TopologicalSpace T] {C : Type} [AddCommMonoid C]
    (d : {k : ℕ // 0 < k} → ℕ) {z a : T} {Q : C → T} {b : {k : ℕ // 0 < k} → T}
    (ops : LaurentConeBulkOperators T C d z a Q b)
    (basis : J → H) (u : J → T)
    (star : (T ⊗[ℂ] H) →+ (T ⊗[ℂ] H) →+ (T ⊗[ℂ] H))
    {Ξ : Type} (κ : Ξ → H) (χ : Ξ → C →+ ℂ) (w : Ξ → ℂ)
    (ξ : Ξ) (hκ : κ ξ = 0) (hw : w ξ = 0) :
    let swap := TensorProduct.comm ℂ H T
    let du := LinearMap.lTensor H (ops.curveDerivation (χ ξ) 0)
    let uVec := ∑ l, basis l ⊗ₜ[ℂ] u l
    ∀ f, (parameterPullbackOperators T d ops basis u star κ χ w).2 ξ f =
      LinearMap.lTensor H (LinearMap.mulLeft ℂ z) (du f) +
        swap.symm (star (swap (du uVec)) (swap f)) := by
  intro swap du uVec f
  simp only [parameterPullbackOperators, hκ, hw, TensorProduct.zero_tmul, zero_add,
    LinearMap.lTensor_comp_apply, du, uVec, swap]

end HodgeAtoms
