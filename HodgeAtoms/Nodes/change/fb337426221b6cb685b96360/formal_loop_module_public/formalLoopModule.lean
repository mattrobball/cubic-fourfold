module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.Finsupp.Pi
public import Mathlib.Basic.Real.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations.homogeneous_module_completion
public import HodgeAtoms.Nodes.change.f3571694dd239b4fd8351573.loop_polynomials_public.loopDegreePiece
public import HodgeAtoms.Nodes.change.fb337426221b6cb685b96360.formal_loop_module_public.loopFiltration_antitone

@[expose] public noncomputable section

namespace HodgeAtoms.FormalLoop

universe u

variable {𝕜 : Type u} [CommRing 𝕜] {C : Type u} [AddCommGroup C] [Module 𝕜 C]
  (G : ℤ → Submodule 𝕜 C) (F : ℕ → Submodule 𝕜 C) (hF : Antitone F)
  {M : Type u} [AddCommMonoid M] (degM : M →+ ℤ) (energy : M →+ ℝ)
  {ι : Type u} (degι : ι → ℤ) (level : ι → ℕ)



/-- The graded completion of the loops that are polynomial in `Q` and the variables `x_i`:
the direct sum over total degrees of the inverse limits of the homogeneous pieces modulo the joint
filtration. -/
@[blueprint "formal_loop_module"]
def formalLoopModule : ModuleCat.{u} 𝕜 :=
  NativeFilteredGradedModuleCompletion.completion (loopDegreePiece G degM degι)
    (loopFiltration F energy level) (loopFiltration_antitone F hF energy level)


end HodgeAtoms.FormalLoop
