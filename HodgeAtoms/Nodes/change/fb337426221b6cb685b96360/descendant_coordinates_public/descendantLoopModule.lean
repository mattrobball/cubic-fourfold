module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.f3571694dd239b4fd8351573.coefficient_filtration
public import HodgeAtoms.Nodes.change.f3571694dd239b4fd8351573.coefficient_filtration_public.coefficientFiltration.api
public import HodgeAtoms.Nodes.change.fb337426221b6cb685b96360.descendant_coordinates_public.weight
public import HodgeAtoms.Nodes.change.fb337426221b6cb685b96360.formal_loop_module_public.formalLoopModule
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import TauCeti.GroupTheory.Finiteness

@[expose] public noncomputable section

open scoped TensorProduct DirectSum

namespace HodgeAtoms.FormalLoop

open NativeFilteredGradedModuleCompletion

variable (V : ℕ → Type) [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]


variable {V} (co : DescendantCoordinates V)


variable {M : Type} [AddCommMonoid M] (degM : M →+ ℤ) (energy : M →+ ℝ) (level : ℤ → ℕ)

/-- The loop space over the descendant coordinate ring: the formal loop module with coefficients
in `E ⊗ ℂ[t]`, where the coordinate `t_a` has degree `2` minus the degree of its insertion. -/
@[blueprint "descendant_loop_module"]
abbrev descendantLoopModule : ModuleCat.{0} ℂ :=
  formalLoopModule (coefficientDegreePiece V co.weight) (coefficientFiltration V co.weight)
    (coefficientFiltration_antitone V co.weight) degM energy (fun k : ℤ => 2 * k) level










end HodgeAtoms.FormalLoop
