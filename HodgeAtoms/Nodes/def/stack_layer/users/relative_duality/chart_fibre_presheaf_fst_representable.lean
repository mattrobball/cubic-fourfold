module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_fst_scheme_basechange
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.relative_representable_by_alg_space_of_scheme_tests
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_product_public.chartFibreFst

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- The first projection from the fibre product of two étale charts of a Deligne--Mumford stack
is relatively representable by algebraic spaces. -/
@[blueprint "chart_fibre_presheaf_fst_representable"]
theorem chartFibreFst_relativelyRepresentable (X : StackInGroupoids.{u}) (hX : IsDeligneMumford X)
    (U₁ U₂ : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    AlgSpace.toPresheaf.relativelyRepresentable (chartFibreFst U₁ U₂) := by
  exact relativelyRepresentableByAlgSpace_of_schemeTests
    (f := chartFibreFst U₁ U₂) (chartFibreFst_schemeBaseChange U₁ U₂)

end HodgeAtoms.Stack
