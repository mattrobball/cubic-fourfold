module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».novikov_convolution

@[expose] public noncomputable section

open scoped TensorProduct DirectSum

namespace HodgeAtoms.EquivariantLoop

open NativeFilteredGradedModuleCompletion

variable (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
  (d : {a : ℕ // 0 < a} → ℕ)
  {M : Type} [AddCommMonoid M] (degM : M →+ ℤ) (energy : M →+ ℝ)
  {ι : Type} (degι : ι → ℤ)



/-- A Laurent monomial with homogeneous coefficient is homogeneous. -/
theorem single_mem_laurentNovikovDegreePiece (w : ℤ) (m : M) (n : ℤ)
    (x : borelBulkCompletion Y d) (hx : x ∈ coefficientPiece Y d w) :
    Finsupp.single m (HahnSeries.single n x) ∈
      laurentNovikovDegreePiece Y d degM (w + degM m - 2 * n) := by
  classical
  rw [mem_laurentNovikovDegreePiece_iff]
  intro m' n'
  by_cases hm : m = m'
  · subst m'
    by_cases hn : n = n'
    · subst n'
      rw [Finsupp.single_eq_same, HahnSeries.coeff_single, if_pos rfl]
      change x ∈ coefficientPiece Y d
        (w + degM m - 2 * n - degM m + 2 * n)
      convert hx using 1
      abel
    · rw [Finsupp.single_eq_same, HahnSeries.coeff_single, if_neg (Ne.symm hn)]
      exact Submodule.zero_mem _
  · rw [Finsupp.single_apply, if_neg hm, HahnSeries.coeff_zero]
    exact Submodule.zero_mem _


end HodgeAtoms.EquivariantLoop
