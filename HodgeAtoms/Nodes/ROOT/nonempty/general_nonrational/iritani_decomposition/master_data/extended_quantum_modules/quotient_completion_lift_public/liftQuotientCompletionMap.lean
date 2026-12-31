module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion

@[expose] public section

open scoped DirectSum
open CategoryTheory

namespace HodgeAtoms

/-- Lift an endomorphism preserving grading pieces and filtration kernels to the degreewise
quotient completion. -/
@[blueprint "HodgeAtoms.liftQuotientCompletionMap"]
noncomputable def liftQuotientCompletionMap
    {R : Type*} [CommRing R] {P : Type*} [Ring P] [Algebra R P]
    {G : ℤ → Submodule R P}
    {K : ∀ w : ℤ, ℕ → Submodule R (G w)} {J : ℕ → Ideal P}
    {alg_mem : ∀ a : R, algebraMap R P a ∈ G 0}
    {hmul : ∀ a b (x : G a) (y : G b), (x : P) * (y : P) ∈ G (a + b)}
    (qdata : QuotientComponentProductData G K J alg_mem hmul)
    (hK_eq : ∀ w n, K w n = ((J n).restrictScalars R).comap (G w).subtype)
    (f : P →ₗ[R] P)
    (hf_grad : ∀ w x, x ∈ G w → f x ∈ G w)
    (hf_J : ∀ n x, x ∈ J n → f x ∈ J n) :
    degreewiseBulkCoordinateCompletion qdata →ₗ[R] degreewiseBulkCoordinateCompletion qdata :=
  DirectSum.lmap fun w =>
    TauCeti.ModuleTower.limQuotientsMap
      (qdata.kernel_antitone w) (qdata.kernel_antitone w)
      (f.restrict (hf_grad w)) fun n =>
        ⟨n, fun x hx => by
          rw [hK_eq w n] at hx ⊢
          exact hf_J n x.1 hx⟩



end HodgeAtoms
