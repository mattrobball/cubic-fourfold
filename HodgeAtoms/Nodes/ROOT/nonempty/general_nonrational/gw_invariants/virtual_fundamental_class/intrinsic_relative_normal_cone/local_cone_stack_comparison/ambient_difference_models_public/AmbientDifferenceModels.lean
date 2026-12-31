module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ambient_difference_models

public noncomputable section

open CategoryTheory Bicategory Pseudofunctor AlgebraicGeometry Limits Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

local notation "SS" X:arg => StackInGroupoids.toSchPseudofunctor (schemeStack X)
local notation "PB" f:arg => Scheme.Modules.pullback f


/-- The two relative cotangent models, their conormal differentials and the differential maps
of the two ambient comparisons. -/
structure AmbientDifferenceModels {S : StackInGroupoids.{0}} {P P' U U' : Scheme.{0}}
    (p : SS P ⟶ S.toSchPseudofunctor) (p' : SS P' ⟶ S.toSchPseudofunctor)
    (i : U ⟶ P) (i' : U' ⟶ P') (h : U' ⟶ U)
    [IsClosedImmersion i] [IsClosedImmersion i'] where
  Ω : P.Modules
  Ω' : P'.Modules
  chartIso : RelativeAmbientCotangentCharts p Ω
  chartIso' : RelativeAmbientCotangentCharts p' Ω'
  d : i.conormal.obj ⟶ (PB i).obj Ω
  d' : i'.conormal.obj ⟶ (PB i').obj Ω'
  diff₀ : (PB h).obj ((PB i).obj Ω) ⟶ (PB i').obj Ω'
  diff₁ : (PB h).obj ((PB i).obj Ω) ⟶ (PB i').obj Ω'

end HodgeAtoms.Stack
