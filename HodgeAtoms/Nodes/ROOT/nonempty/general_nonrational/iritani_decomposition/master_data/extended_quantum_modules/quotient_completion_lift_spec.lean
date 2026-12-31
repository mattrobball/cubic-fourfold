module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.quotient_completion_lift_continuous
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.quotient_completion_lift_derivation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.quotient_completion_lift_extends
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_topology

public section

namespace HodgeAtoms

open scoped DirectSum

@[blueprint "lift_quotient_completion_map_spec"]
theorem liftQuotientCompletionMap_spec
    {R : Type*} [CommRing R] {P : Type*} [Ring P] [Algebra R P]
    {G : ℤ → Submodule R P}
    {K : ∀ w : ℤ, ℕ → Submodule R (G w)} {J : ℕ → Ideal P}
    {alg_mem : ∀ a : R, algebraMap R P a ∈ G 0}
    {hmul : ∀ a b (x : G a) (y : G b), (x : P) * (y : P) ∈ G (a + b)}
    (qdata : QuotientComponentProductData G K J alg_mem hmul)
    (f : P →ₗ[R] P)
    (hf_grad : ∀ w x, x ∈ G w → f x ∈ G w)
    (hf_J : ∀ n x, x ∈ J n → f x ∈ J n) :
    ∃ Z : degreewiseBulkCoordinateCompletion qdata →ₗ[R]
        degreewiseBulkCoordinateCompletion qdata,
      @Continuous
        (degreewiseBulkCoordinateCompletion qdata)
        (degreewiseBulkCoordinateCompletion qdata)
        (degreewiseCompletionTopology qdata)
        (degreewiseCompletionTopology qdata) Z ∧
        (f 1 = 0 → Z 1 = 0) ∧
        ((∀ x y : P, f (x * y) = f x * y + x * f y) →
          ∀ x y, Z (x * y) = Z x * y + x * Z y) ∧
        (∀ x, Z (degreewiseCompletionCanonicalMap qdata x) =
          degreewiseCompletionCanonicalMap qdata (f x)) := by
  have hK_eq : ∀ w n, K w n = ((J n).restrictScalars R).comap (G w).subtype := by
    intro w n
    ext x
    simp [qdata.kernel_iff w n x]
  let Z := liftQuotientCompletionMap qdata hK_eq f hf_grad hf_J
  have hcan : ∀ x, Z (degreewiseCompletionCanonicalMap qdata x) =
      degreewiseCompletionCanonicalMap qdata (f x) :=
    liftQuotientCompletionMap_extends qdata hK_eq f hf_grad hf_J
  refine ⟨Z, liftQuotientCompletionMap_continuous qdata hK_eq f hf_grad hf_J,
    ?_, ?_, hcan⟩
  · intro hf_one
    simpa [Z, map_one, hf_one] using hcan 1
  · intro hf_mul
    exact liftQuotientCompletionMap_derivation qdata hK_eq f hf_grad hf_J hf_mul

end HodgeAtoms
