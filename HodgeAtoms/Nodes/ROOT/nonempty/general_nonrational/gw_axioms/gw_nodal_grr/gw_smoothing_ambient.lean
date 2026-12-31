module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.NodalSchemeChart
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_over
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Basic.Complex.Basic

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry BigOperators

namespace HodgeAtoms.Stack

local notation "Ground" => Spec (CommRingCat.of ℂ)
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

/-- A smoothing ambient for the given family, recording the entire reduced
nonsmooth locus on a surjective étale chart of the base. Regularity concerns
the ambient inclusion. It need not survive the indicated base change. -/
@[blueprint "gw_smoothing_ambient"]
structure GWSmoothingAmbient {C M : StackOver Ground} (π : StackOver.Hom C M) where
  total : StackOver Ground
  base : StackOver Ground
  nodes : StackOver Ground
  totalDM : IsSeparatedDMFiniteType total
  baseDM : IsSeparatedDMFiniteType base
  nodesDM : IsSeparatedDMFiniteType nodes
  smoothTotal : IsSmoothOver total
  smoothBase : IsSmoothOver base
  smoothNodes : IsSmoothOver nodes
  family : StackOver.Hom total base
  toTotal : StackOver.Hom C total
  toBase : StackOver.Hom M base
  cartesian : IsTwoCartesian toTotal.left π.left family.left toBase.left
  inc : StackOver.Hom nodes total
  regular : IsStackRegularClosedImmersionOfCodimension 2 inc.left
  chart : NodalSchemeChart family.left
  etale : IsRepresentableWith (HoldsViaSome @Etale) chart.toBase
  covers : IsRepresentableWith (HoldsViaSome @Surjective) chart.toBase
  locus : Scheme.{0}
  inclusion : locus ⟶ chart.curve
  closed : AlgebraicGeometry.IsClosedImmersion inclusion
  toNodes : StackInGroupoids.Hom (schemeStack locus) nodes.X
  nodeSquare : IsTwoCartesian toNodes (schemeStackMap inclusion) inc.left chart.toCurve
  fp : LocallyOfFinitePresentation chart.family
  singular : Set.range inclusion =
    (show Set chart.curve from @Scheme.Hom.smoothLocus _ _ chart.family fp)ᶜ

end HodgeAtoms.Stack
