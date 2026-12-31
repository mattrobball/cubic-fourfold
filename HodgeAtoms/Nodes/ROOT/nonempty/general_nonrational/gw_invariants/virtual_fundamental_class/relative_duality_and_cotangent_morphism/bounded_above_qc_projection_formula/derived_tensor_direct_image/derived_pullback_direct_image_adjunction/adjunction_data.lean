module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_derived_adjunction_formula_predicate
public import Mathlib.CategoryTheory.Functor.Derived.RightDerived
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1

/-!
The derived adjunction package for a morphism of small ringed topoi.
The canonical ordinary module adjunction is `modulePullbackDirectImageAdjunction`.
`derivedAdj` is `ringedToposTotalLeftPullback` left adjoint to `unboundedTotalDirectImage`.
`derivedFromOrdinary` identifies that adjunction with the canonical ordinary one: flat-term K-flat
resolutions compute the left derived pullback, K-injective replacements compute the right
derived direct image, and the unit, counit, and hom bijection are the images of the
ordinary unit, counit, and hom bijection. No derived adjunction is assumed.
-/

@[expose] public noncomputable section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

universe w

namespace CategoryTheory.Sheaf

variable {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
variable (φ : RingedToposMorphism R S)
variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
attribute [local instance] _root_.Child1

/-- For a morphism `φ` of small ringed topoi, this package is the derived adjunction of
`ringedToposTotalLeftPullback` left adjoint to `unboundedTotalDirectImage`, together with
the resolution formulas identifying it with the canonical ordinary module adjunction
`modulePullbackDirectImageAdjunction` of `modulePullback` left adjoint to
`moduleDirectImage`. The derived
hom bijection, unit, and counit are the images of that ordinary adjunction along
flat-term K-flat resolutions of the source and K-injective replacements of the target,
they are independent of those choices, and both triangle identities hold. No adjunction
of the derived functors is a hypothesis. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.adjunction_data"]
structure DerivedPullbackDirectImageAdjunctionData where
  derivedAdj : ringedToposTotalLeftPullback R S φ ⊣ unboundedTotalDirectImage φ
  /-- The resolution formulas relating the canonical ordinary adjunction
  `modulePullbackDirectImageAdjunction` and the derived adjunction. -/
  derivedFromOrdinary :
    RingedToposDerivedAdjunctionResolutionFormulas R S φ
      (modulePullbackDirectImageAdjunction R S φ) derivedAdj

end CategoryTheory.Sheaf
