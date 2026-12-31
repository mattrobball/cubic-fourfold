module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.cone_bulk_substitution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_operators

@[expose] public section

namespace HodgeAtoms

/-- A substitution of the bulk coordinates only: a continuous `ℂ`-algebra endomorphism `σ` of an
algebra `T` with coefficient operators `ops` (for `T` the master algebra `𝔸`) that sends `b_k` to
`b' k`, fixes `z`, `a`, every `Q_c`, and fixes every element killed by all the bulk derivatives
`∂_{b_k}` of `ops` (the bulk-free part `ℂ[z]((a))[[Q_W]]`, which contains the Laurent scalars). -/
@[blueprint "bulk_free_substitution"]
def IsBulkFreeSubstitution {T : Type} [Ring T] [Algebra ℂ T] [TopologicalSpace T]
    {C : Type} [AddCommMonoid C] {d : {k : ℕ // 0 < k} → ℕ}
    {z a : T} {Q : C → T} {b : {k : ℕ // 0 < k} → T}
    (ops : LaurentConeBulkOperators T C d z a Q b) (σ : T →ₐ[ℂ] T)
    (b' : {k : ℕ // 0 < k} → T) : Prop :=
  IsConeBulkSubstitution (R := ℂ) z a Q b σ z a Q b' ∧
    ∀ x : T, (∀ k, ops.bulkDerivative k x = 0) → σ x = x

end HodgeAtoms
