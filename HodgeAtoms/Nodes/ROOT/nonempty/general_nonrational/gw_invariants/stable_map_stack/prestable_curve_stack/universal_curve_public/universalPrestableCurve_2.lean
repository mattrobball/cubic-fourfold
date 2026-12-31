module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.section_artin
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve_public.UniversalPrestableCurve

@[expose] public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u


/-- The universal genus-zero prestable curve with its `n` marked sections, on all schemes.
An object over a scheme is a marked family with any section of its total space.
The pullback to the scheme of a test family is represented by that family's total
space, with proper, flat and locally finitely presented projection. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve"]
def universalPrestableCurve (n : ℕ) : UniversalPrestableCurve.{u} n where
  data := markedCurveSectionData n
  isStack := (markedCurveSectionData_isArtin n).choose
  isArtin := (markedCurveSectionData_isArtin n).choose_spec
  fibres := private markedCurveSectionData_hasUniversalFibres n






end HodgeAtoms.Stack
