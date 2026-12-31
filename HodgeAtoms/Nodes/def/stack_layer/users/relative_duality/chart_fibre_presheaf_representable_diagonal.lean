module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.chart_fibre_presheaf_fst_representable
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.chart_fibre_presheaf_representable_diagonal_from_map
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_presheaf_public.chartFibrePresheaf

/-! # The fibre product of two charts has representable diagonal -/

@[expose] public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- For charts `(V₁, v₁)`, `(V₂, v₂)` of a Deligne--Mumford stack `X`, the fibre product
presheaf `T ↦ {(x₁, x₂, e : v₁(x₁) ≅ v₂(x₂))}` has diagonal representable by schemes. -/
@[blueprint "def.stack_layer.users.relative_duality.chart_fibre_presheaf_representable_diagonal"]
theorem chartFibrePresheaf_representableDiagonal (X : StackInGroupoids.{u}) (hX : IsDeligneMumford X)
    (U₁ U₂ : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    RepresentableDiagonal (chartFibrePresheaf U₁ U₂) := by
  have hU₁ : RepresentableDiagonal U₁.V.obj := U₁.V.property.representableDiagonal
  have hFst : AlgSpace.toPresheaf.relativelyRepresentable
      (chartFibreFst U₁ U₂) := chartFibreFst_relativelyRepresentable X hX U₁ U₂
  exact representableDiagonal_of_relativelyRepresentable_map
    (chartFibreFst U₁ U₂) hFst hU₁

end HodgeAtoms.Stack
