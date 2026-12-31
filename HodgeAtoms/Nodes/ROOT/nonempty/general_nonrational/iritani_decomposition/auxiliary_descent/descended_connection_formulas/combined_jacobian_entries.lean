module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_operators

public section

namespace HodgeAtoms

/-- The combined Jacobian entries of a base substitution `uX` and one center substitution
`uZ j` per branch `j ∈ Fin (r-1)` over a
coefficient algebra `T` with operators `ops`: the row indexed by an `X`-coordinate `l`
has entry `ops.bulkDerivative k (uX l)` in bulk column `k`, and the row indexed by a
branch-coordinate pair `(j, l)` has entry `ops.bulkDerivative k (uZ j l)`. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_connection_formulas.combined_jacobian_entries"]
noncomputable def descendedCombinedJacobianEntries
    (T : AlgCat.{0} ℂ) [TopologicalSpace T] {C : Type} [AddCommMonoid C]
    (d : {k : ℕ // 0 < k} → ℕ) {z a : T} {Q : C → T} {b : {k : ℕ // 0 < k} → T}
    (ops : LaurentConeBulkOperators T C d z a Q b)
    {LX LZ : ℕ} (r : ℕ) (uX : Fin (LX + 1) → T) (uZ : Fin (r - 1) → Fin (LZ + 1) → T) :
    (Fin (LX + 1) ⊕ (Fin (r - 1) × Fin (LZ + 1))) → {k : ℕ // 0 < k} → T :=
  fun row k => match row with
    | Sum.inl l => ops.bulkDerivative k (uX l)
    | Sum.inr (j, l) => ops.bulkDerivative k (uZ j l)

end HodgeAtoms
