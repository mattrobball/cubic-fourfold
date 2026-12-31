module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_pullbackMap

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Pulling back the identity gives the identity. -/
theorem stackFiniteLocallyFree_pullbackMap_id {W Z : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom W Z) (M : StackFiniteLocallyFreeModule Z) :
    stackFiniteLocallyFree_pullbackMap p (𝟙 M.carrier) =
      𝟙 (stackFiniteLocallyFree_pullback p M).carrier := by
  apply SheafOfModules.Hom.ext
  rw [stackFiniteLocallyFree_pullbackMap_val]
  rfl

end HodgeAtoms.Stack
