module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations.homogeneous_module_completion
public import HodgeAtoms.Nodes.change.f3571694dd239b4fd8351573.coefficient_filtration_public.coefficientFiltration
import HodgeAtoms.Nodes.change.fb337426221b6cb685b96360.descendant_coordinates_public.coordinateIndex.api
public import HodgeAtoms.Nodes.change.fb337426221b6cb685b96360.descendant_coordinates_public.displacementTerm
public import HodgeAtoms.Nodes.change.fb337426221b6cb685b96360.formal_loop_module
public import TauCeti.GroupTheory.Finiteness

@[expose] public noncomputable section

open scoped TensorProduct DirectSum

namespace HodgeAtoms.FormalLoop

open NativeFilteredGradedModuleCompletion

variable (V : ℕ → Type) [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]


variable {V} (co : DescendantCoordinates V)


variable {M : Type} [AddCommMonoid M] (degM : M →+ ℤ) (energy : M →+ ℝ) (level : ℤ → ℕ)








/-- All but finitely many terms of the universal displacement lie in a given filtration step. -/
theorem displacementTerm_finite (n : ℕ) :
    {a | displacementTerm (M := M) co a ∉
      loopFiltration (coefficientFiltration V co.weight) energy level n}.Finite := by
  classical
  have hfin : {a : {a : ℕ // 0 < a} | a.1 ≤ n + 1}.Finite :=
    Set.Finite.preimage (Subtype.val_injective.injOn) (Set.finite_Iic (n + 1))
  refine hfin.subset fun a ha => ?_
  by_contra hna
  refine ha fun m i _ _ => ?_
  have hmem := coordinate_mem_filtration co.weight a n (not_le.1 hna)
  unfold displacementTerm
  by_cases hm : (0 : M) = m
  · subst hm
    rw [Finsupp.single_eq_same]
    by_cases hi : (co.power a : ℤ) = i
    · subst hi
      rw [Finsupp.single_eq_same]
      exact Submodule.apply_mem_map₂ (TensorProduct.mk ℂ (⨁ j, V j) (ConeBulkSuperPoly ℂ co.weight))
        Submodule.mem_top hmem
    · rw [Finsupp.single_eq_of_ne' hi]
      exact Submodule.zero_mem _
  · rw [Finsupp.single_eq_of_ne' hm]
    exact Submodule.zero_mem _



end HodgeAtoms.FormalLoop
