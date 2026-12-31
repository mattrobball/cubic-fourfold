module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.f3571694dd239b4fd8351573.coefficient_filtration_public.coefficientFiltration
import all HodgeAtoms.Nodes.change.f3571694dd239b4fd8351573.coefficient_filtration_public.coefficientFiltration

@[expose] public noncomputable section

open scoped TensorProduct DirectSum

namespace HodgeAtoms.FormalLoop

variable (V : ℕ → Type) [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]
  (d : {a : ℕ // 0 < a} → ℕ)



/-- The bulk filtration is descending. -/
theorem coefficientFiltration_antitone : Antitone (coefficientFiltration V d) :=
  antitone_nat_of_succ_le fun n => Submodule.map₂_le_map₂_right
    (Submodule.restrictScalars_mono ℂ (coneBulkSuperFiltration_succ_le ℂ d n))

/-- The coefficient filtration is spanned by tensors with the filtered bulk ideal. -/
theorem coefficientFiltration_eq_map₂ (n : ℕ) :
    coefficientFiltration V d n =
      Submodule.map₂ (TensorProduct.mk ℂ (⨁ j, V j) (ConeBulkSuperPoly ℂ d)) ⊤
        ((coneBulkSuperFiltration ℂ d n).restrictScalars ℂ) := by
  rfl

end HodgeAtoms.FormalLoop
