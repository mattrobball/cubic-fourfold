module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_presheaf_is_sheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_presheaf_representable_diagonal
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_presheaf_exists_etale_atlas
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_presheaf_public.chartFibrePresheaf

/-! # The fibre product of two charts of a Deligne--Mumford stack is an algebraic space -/

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- For charts `(V₁, v₁)`, `(V₂, v₂)` of a Deligne--Mumford stack `X`, the fibre product presheaf
`T ↦ {(x₁, x₂, e : v₁(x₁) ≅ v₂(x₂))}` is an algebraic space. -/
@[blueprint "def.stack_layer.users.relative_duality.chart_fibre_is_algebraic_space"]
theorem chartFibrePresheaf_isAlgebraicSpace (X : StackInGroupoids.{u}) (hX : IsDeligneMumford X)
    (U₁ U₂ : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    IsAlgebraicSpace (chartFibrePresheaf U₁ U₂) := by
  exact { isSheaf := chartFibrePresheaf_isSheaf X hX U₁ U₂
          representableDiagonal := chartFibrePresheaf_representableDiagonal X hX U₁ U₂
          exists_etaleAtlas := chartFibrePresheaf_exists_etaleAtlas X hX U₁ U₂ }

end HodgeAtoms.Stack
