module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_operators

open scoped DirectSum TensorProduct

namespace HodgeAtoms

/-- The Euler field at parameters `u`, as a vector with the cohomology factor first. -/
public noncomputable def pullbackEulerField
    {H : Type*} [AddCommGroup H] [Module ℂ H] {J : Type*} [Fintype J]
    (T : AlgCat ℂ) (c₁ : H) (basis : J → H) (deg : J → ℕ) (u : J → T) :
    H ⊗[ℂ] T :=
  c₁ ⊗ₜ[ℂ] (1 : T) + ∑ l, basis l ⊗ₜ[ℂ] ((1 - (deg l : ℂ) / 2) • u l)

/-- The cohomology-first tensor formula for the Euler field at the parameters `u`. -/
public theorem pullbackEulerField_def
    {H : Type*} [AddCommGroup H] [Module ℂ H] {J : Type*} [Fintype J]
    (T : AlgCat ℂ) (c₁ : H) (basis : J → H) (deg : J → ℕ) (u : J → T) :
    pullbackEulerField T c₁ basis deg u =
      c₁ ⊗ₜ[ℂ] (1 : T) + ∑ l, basis l ⊗ₜ[ℂ] ((1 - (deg l : ℂ) / 2) • u l) := by
  rfl

@[expose] public section

/-- The `z∂_z` operator of the quantum connection pulled back along a degree-two parameter map
`u = ∑ l, basis l ⊗ u l`, with the formal factor `z⁻¹` removed as in `quantumDModule` and
`parameterPullbackOperators`: on `H ⊗ T` with `H = ⨁ n, V n` (cohomology graded by degree),
`z∇_{z∂_z} f = z (z∂_z f + μ f) - E(u) ⋆ f + (z∂_z u) ⋆ f`, where `z∂_z` acts on coefficients
(`ops.zEuler`), `μ` multiplies the degree-`n` part by `n/2 - dim/2`, `⋆` is the evaluated
quantum product at `u`, and `E(u) = c₁ + ∑ l, (1 - deg l / 2) u^l basis l` is the Euler vector
field at `u` (`c₁` the first Chern class of the tangent bundle, `deg l` the degree of
`basis l`). The last term is the chain-rule contribution of a `z`-dependent parameter; it
vanishes when every `u l` is independent of `z`, as for the maps `τ(τ̃)`, `ς_j(τ̃)` in the
cited formulas. The coefficient data are complex (`T : AlgCat.{0} ℂ`), the setting of the
cited complex quantum cohomology; see the node file. -/
@[blueprint "pullback_z_connection"]
noncomputable def pullbackZConnection
    {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module ℂ (V n)]
    {J : Type} [Fintype J]
    (T : AlgCat.{0} ℂ) [TopologicalSpace T] {C : Type} [AddCommMonoid C]
    (d : {k : ℕ // 0 < k} → ℕ) {z a : T} {Q : C → T} {b : {k : ℕ // 0 < k} → T}
    (ops : LaurentConeBulkOperators T C d z a Q b)
    (dim : ℕ) (c₁ : ⨁ n, V n) (basis : J → ⨁ n, V n) (deg : J → ℕ) (u : J → T)
    (star : (T ⊗[ℂ] (⨁ n, V n)) →+ (T ⊗[ℂ] (⨁ n, V n)) →+ (T ⊗[ℂ] (⨁ n, V n))) :
    (⨁ n, V n) ⊗[ℂ] T → (⨁ n, V n) ⊗[ℂ] T :=
  let H := ⨁ n, V n
  let swap : H ⊗[ℂ] T ≃ₗ[ℂ] T ⊗[ℂ] H := TensorProduct.comm ℂ H T
  let starU (x y : H ⊗[ℂ] T) : H ⊗[ℂ] T := swap.symm (star (swap x) (swap y))
  let μ : H →ₗ[ℂ] H := DirectSum.toModule ℂ ℕ H
    (fun n => ((n : ℂ) / 2 - (dim : ℂ) / 2) • DirectSum.lof ℂ ℕ V n)
  let euler := pullbackEulerField T c₁ basis deg u
  let uVec : H ⊗[ℂ] T := ∑ l, basis l ⊗ₜ[ℂ] u l
  fun f => LinearMap.lTensor H (LinearMap.mulLeft ℂ z ∘ₗ ops.zEuler) f +
    TensorProduct.map μ (LinearMap.mulLeft ℂ z) f - starU euler f +
    starU (LinearMap.lTensor H ops.zEuler uVec) f

end

end HodgeAtoms
