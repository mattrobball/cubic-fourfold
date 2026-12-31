module

public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.substackFunctionField
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen_properties
import all HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.substackFunctionField

public section

open AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- The substack function field is the function field of its selected coarse dense affine open. -/
theorem substackFunctionField_def {S : Scheme.{u}} [S.IsSeparated] [CompactSpace S]
    [IsLocallyNoetherian S] (X : StackOver S) (W : IntegralClosedSubstack X) :
    let V := (selectedCoarseDenseAffineOpen X W).2.2.1
    letI : IsIntegral V := (selectedCoarseDenseAffineOpen_properties X W).2.2
    substackFunctionField X W = V.functionField := by
  change substackFunctionField X W = (let c := selectedCoarseDenseAffineOpen X W
    letI : IsIntegral c.2.2.1 := c.2.2.2.2.2.2.2.2.1.2.2
    c.2.2.1.functionField)
  unfold substackFunctionField
  generalize selectedCoarseDenseAffineOpen X W = c
  rcases c with ⟨M, π, V, j, hDM, hSep, hFT, hCoarse, hV, hOpen⟩
  rfl

end HodgeAtoms.Stack
