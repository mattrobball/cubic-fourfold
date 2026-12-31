module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations.homogeneous_module_completion
public import HodgeAtoms.Nodes.change.fb337426221b6cb685b96360.bulk_coefficient_public.BulkIndex
public import HodgeAtoms.Nodes.change.fb337426221b6cb685b96360.descendant_coordinates
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Finiteness.Prod
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.Homotopy.Contractible
public import TauCeti.Topology.Algebra.ProperAction.Basic

@[expose] public noncomputable section

open scoped TensorProduct DirectSum

namespace HodgeAtoms.FormalLoop

open NativeFilteredGradedModuleCompletion

variable (V : ℕ → Type) [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]


variable {V} (co : DescendantCoordinates V)


variable {M : Type} [AddCommMonoid M] (degM : M →+ ℤ) (energy : M →+ ℝ) (level : ℤ → ℕ)



/-- The label of the monomial `t_a`. -/
def coordinateIndex (d : {a : ℕ // 0 < a} → ℕ) (a : {a : ℕ // 0 < a}) : BulkIndex d :=
  if h : Even (d a) then (Finsupp.single ⟨a, h⟩ 1, ∅)
  else (0, {⟨a, Nat.not_even_iff_odd.1 h⟩})








end HodgeAtoms.FormalLoop
