module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.chart_etale_object_data
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_functor
import Mathlib.Algebra.Category.ModuleCat.Presheaf.OfCommRing

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open PresheafOfModulesOfCommRing

universe u

namespace HodgeAtoms.Stack


variable {X Y : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X Y}
  {hX : IsDeligneMumford X} {hY : IsDeligneMumford Y}

/-- A source scheme chart, a target scheme chart, and the map and specified
2-isomorphism relating them to the stack morphism. Equivalently, the source
chart maps étale to the base change of the stack along the target chart. -/
structure RelativeDifferentialChart where
  source : SchemeChartEtaleObjectData X.toSchPseudofunctor
  target : SchemeChartEtaleObjectData Y.toSchPseudofunctor
  square : ((sectionPairFunctor f hY hX).obj target.object).obj.obj (op source.object)










end HodgeAtoms.Stack
