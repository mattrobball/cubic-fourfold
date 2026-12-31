module

public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_tensor
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_unit

public noncomputable section

open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The `m`-fold tensor power of a Cartesian finite locally free module on a stack. -/
def stackLineNatPow {Z : StackInGroupoids.{u}} (L : StackFiniteLocallyFreeModule Z) :
    ℕ → StackFiniteLocallyFreeModule Z
  | 0 => stackFiniteLocallyFree_unit Z
  | m + 1 => stackFiniteLocallyFree_tensor (stackLineNatPow L m) L

end HodgeAtoms.Stack
