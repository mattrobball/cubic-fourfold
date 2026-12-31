module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_operators

public section

open scoped TensorProduct

namespace HodgeAtoms

/-- The initial (Jacobian) columns of a descended parameter substitution `u` over a
coefficient algebra `T` with operators `ops`: the column of `u^l` is the family of
bulk derivatives `∂_k(u^l)` (`k ≥ 1`), placed in the `l`-th basis direction
`basis l ⊗ ∂_k(u^l)` of `H ⊗ T`. These are the entries that occur, summed over `l`, as
the chain-rule term `(∂_k u) ⋆` in the pulled-back bulk connection of
`parameterPullbackOperators`, and they are formed coefficientwise from `ops` and `u`
in whatever coefficient ring `u` takes values, so restriction along a coefficient map
preserves them entry by entry. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_connection_formulas.initial_columns"]
noncomputable def descendedInitialColumns
    {H : Type} [AddCommGroup H] [Module ℂ H] {J : Type} [Fintype J]
    (T : AlgCat.{0} ℂ) [TopologicalSpace T] {C : Type} [AddCommMonoid C]
    (d : {k : ℕ // 0 < k} → ℕ) {z a : T} {Q : C → T} {b : {k : ℕ // 0 < k} → T}
    (ops : LaurentConeBulkOperators T C d z a Q b) (basis : J → H) (u : J → T) :
    J → {k : ℕ // 0 < k} → H ⊗[ℂ] T :=
  fun l k => basis l ⊗ₜ[ℂ] ops.bulkDerivative k (u l)

end HodgeAtoms
