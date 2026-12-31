module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.flat_slice_ringed_scheme_site
public import Mathlib.CategoryTheory.Comma.Over.Basic

public section

open CategoryTheory AlgebraicGeometry Opposite

namespace HodgeAtoms.Stack

universe v u w

variable {S : Scheme.{0}} (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})

/-- The functor `Over U ⥤ Over W` used for the chart slice: the small universe copy
`U` of a Grothendieck point, posted into the total category of `F`, sliced
forward, and landing over the left of the base of `U`. -/
@[blueprint "csa_site_p"]
abbrev skelP (U : AsSmall.{1} F.CoGrothendieck) :
    Over U ⥤ Over ((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).obj U).base.left :=
  Over.post ((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _) ⋙
      Pseudofunctor.CoGrothendieck.forget F) ⋙ Over.iteratedSliceForward _

end HodgeAtoms.Stack
