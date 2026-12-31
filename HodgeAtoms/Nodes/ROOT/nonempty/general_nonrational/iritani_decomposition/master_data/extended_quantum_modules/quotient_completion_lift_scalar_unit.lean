module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.quotient_completion_lift_extends
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.quotient_completion_lift_public.liftQuotientCompletionMap

public section

namespace HodgeAtoms

@[blueprint "lift_quotient_completion_map_scalar_unit"]
theorem liftQuotientCompletionMap_scalar_unit
    {R : Type*} [CommRing R] {P : Type*} [Ring P] [Algebra R P]
    {G : ℤ → Submodule R P}
    {K : ∀ w : ℤ, ℕ → Submodule R (G w)} {J : ℕ → Ideal P}
    {alg_mem : ∀ a : R, algebraMap R P a ∈ G 0}
    {hmul : ∀ a b (x : G a) (y : G b), (x : P) * (y : P) ∈ G (a + b)}
    (qdata : QuotientComponentProductData G K J alg_mem hmul)
    (hK_eq : ∀ w n, K w n = ((J n).restrictScalars R).comap (G w).subtype)
    (f : P →ₐ[R] P)
    (hf_grad : ∀ w x, x ∈ G w → f x ∈ G w)
    (hf_J : ∀ n x, x ∈ J n → f x ∈ J n) :
    (∀ r : R,
      liftQuotientCompletionMap qdata hK_eq f.toLinearMap hf_grad hf_J
          (algebraMap R (degreewiseBulkCoordinateCompletion qdata) r) =
        algebraMap R (degreewiseBulkCoordinateCompletion qdata) r) ∧
      liftQuotientCompletionMap qdata hK_eq f.toLinearMap hf_grad hf_J 1 = 1 := by
  have hext := liftQuotientCompletionMap_extends qdata hK_eq f.toLinearMap hf_grad hf_J
  constructor
  · intro r
    calc
      liftQuotientCompletionMap qdata hK_eq f.toLinearMap hf_grad hf_J
          (algebraMap R (degreewiseBulkCoordinateCompletion qdata) r) =
        liftQuotientCompletionMap qdata hK_eq f.toLinearMap hf_grad hf_J
          (degreewiseCompletionCanonicalMap qdata (algebraMap R P r)) :=
        congrArg _
          (AlgHom.commutes (degreewiseCompletionCanonicalMap qdata) r).symm
      _ = degreewiseCompletionCanonicalMap qdata
            (f.toLinearMap (algebraMap R P r)) := hext _
      _ = degreewiseCompletionCanonicalMap qdata (algebraMap R P r) :=
        congrArg _ (AlgHom.commutes f r)
      _ = algebraMap R (degreewiseBulkCoordinateCompletion qdata) r :=
        AlgHom.commutes (degreewiseCompletionCanonicalMap qdata) r
  · calc
      liftQuotientCompletionMap qdata hK_eq f.toLinearMap hf_grad hf_J 1 =
        liftQuotientCompletionMap qdata hK_eq f.toLinearMap hf_grad hf_J
          (degreewiseCompletionCanonicalMap qdata 1) :=
        congrArg _ (map_one (degreewiseCompletionCanonicalMap qdata)).symm
      _ = degreewiseCompletionCanonicalMap qdata (f.toLinearMap 1) := hext 1
      _ = degreewiseCompletionCanonicalMap qdata 1 :=
        congrArg _ (map_one f)
      _ = 1 := map_one (degreewiseCompletionCanonicalMap qdata)

end HodgeAtoms
