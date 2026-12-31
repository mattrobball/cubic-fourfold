module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category
import Mathlib.CategoryTheory.Limits.Shapes.Diagonal
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.chart_fibre_presheaf_relative_diagonal_representable
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.chart_fibre_presheaf_representable_diagonal_from_relative_diagonal

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- A morphism relatively representable by algebraic spaces to a presheaf with representable
diagonal has source with representable diagonal. -/
@[blueprint "chart_fibre_presheaf_representable_diagonal_from_map"]
theorem representableDiagonal_of_relativelyRepresentable_map {F G : SchemePresheaf.{u}}
    (f : F ⟶ G) (hf : AlgSpace.toPresheaf.relativelyRepresentable f)
    (hG : RepresentableDiagonal G) : RepresentableDiagonal F := by
  exact representableDiagonal_of_representableRelativeDiagonal f
    (relativeDiagonal_representable_of_relativelyRepresentable_map f hf) hG

end HodgeAtoms.Stack
