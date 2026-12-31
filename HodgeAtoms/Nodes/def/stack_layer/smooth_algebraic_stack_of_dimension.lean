module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_over
public import HodgeAtoms.Nodes.«def».stack_layer.dimension_at_geometric_point

/-! # Smooth algebraic stacks of dimension `d` over a scheme

A stack `𝒳` over a scheme `S` (any scheme, any universe) is a smooth algebraic stack of dimension
`d` over `S` when its underlying stack in groupoids is algebraic, it is smooth over `S`, and it has
dimension `d` at every geometric point (Stacks Project, tags 026O, 075U, 0DRE).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- `𝒳` is a smooth algebraic stack of dimension `d` over `S`: its underlying stack in groupoids is
an algebraic stack, `𝒳` is smooth over `S`, and `dim_x(𝒳) = d` at every geometric point `x`. -/
@[blueprint "def.stack_layer.smooth_algebraic_stack_of_dimension"]
def SmoothAlgebraicStackOfDimension {S : Scheme.{u}} (𝒳 : StackOver S) (d : ℤ) : Prop :=
  IsAlgebraicStack 𝒳.X ∧ IsSmoothOver 𝒳 ∧ ∀ x : GeometricPoint 𝒳.X, HasDimensionAt 𝒳 x d

end HodgeAtoms.Stack
