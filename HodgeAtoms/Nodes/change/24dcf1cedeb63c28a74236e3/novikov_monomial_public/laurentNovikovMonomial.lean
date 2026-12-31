module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».novikov_monomial_public.single_mem_laurentNovikovDegreePiece

public noncomputable section

open scoped TensorProduct DirectSum

namespace HodgeAtoms.EquivariantLoop

open NativeFilteredGradedModuleCompletion

variable (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
  (d : {a : ℕ // 0 < a} → ℕ)
  {M : Type} [AddCommMonoid M] (degM : M →+ ℤ) (energy : M →+ ℝ)
  {ι : Type} (degι : ι → ℤ)




/-- The Laurent monomial `x Q^m z^k`, represented as the Laurent-series variable `z⁻¹`. -/
@[blueprint "laurent_novikov_monomial"]
def laurentNovikovMonomial (m : M) (k : ℤ) :
    borelBulkCompletion Y d →ₗ[ℂ] gradedLaurentNovikovCompletion Y d degM energy :=
  DirectSum.toModule ℂ ℤ _ (fun w =>
      (of (laurentNovikovDegreePiece Y d degM)
          (laurentNovikovEnergyFiltration Y d energy)
          (laurentNovikovEnergyFiltration_antitone Y d energy) (w + degM m + 2 * k)) ∘ₗ
        LinearMap.codRestrict
          (laurentNovikovDegreePiece Y d degM (w + degM m + 2 * k))
          ((Finsupp.lsingle m ∘ₗ HahnSeries.single.linearMap (R := ℂ) (-k)) ∘ₗ
            (coefficientPiece Y d w).subtype)
          (fun a => by
            change Finsupp.single m (HahnSeries.single (-k) a.1) ∈
              laurentNovikovDegreePiece Y d degM (w + degM m + 2 * k)
            simpa [neg_mul, sub_neg_eq_add] using
              single_mem_laurentNovikovDegreePiece Y d degM w m (-k) a a.2)) ∘ₗ
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap (coefficientPiece Y d))
      (piece_isInternal (borelBulkDegreePiece Y d) (borelBulkFiltration Y d)
        (borelBulkFiltration_antitone Y d))).symm.toLinearMap

end HodgeAtoms.EquivariantLoop
