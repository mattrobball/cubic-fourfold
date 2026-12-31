module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.test_fibres
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack

@[expose] public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The universal prestable curve over the small-hom marked-curve pseudofunctor. -/
structure UniversalPrestableCurve (n : ℕ) where
  /-- The pseudofunctor of families with an extra section, its projection and its markings. -/
  data : MarkedCurveSectionData.{u} n
  /-- Fppf descent for families equipped with an extra section. -/
  isStack : data.curve.IsStack Scheme.fppfTopology
  /-- The total stack has representable diagonal and a smooth atlas. -/
  isArtin : IsAlgebraicStack ⟨data.curve, data.isGroupoid, isStack⟩
  /-- The pullback to a family recovers its total space and its markings. -/
  fibres : HasUniversalPrestableFibres data







end HodgeAtoms.Stack
