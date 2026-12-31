module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.adjunction_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_derived_adjunction.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_derived_adjunction_resolution_formulas

public noncomputable section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

variable {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
variable (φ : RingedToposMorphism R S)
variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]

/-- For a morphism `φ` of small ringed topoi, choose unbounded derived categories
of module sheaves in the universe of the sites.

The package contains the adjunction `ringedToposDerivedAdjunction` of
`ringedToposTotalLeftPullback` and `unboundedTotalDirectImage`, which is Mathlib's
`Adjunction.derived` applied to the canonical ordinary module adjunction
`modulePullbackDirectImageAdjunction`.
By `ringedToposDerivedAdjunction_unique` it is the only adjunction whose unit satisfies the
comparison square with the ordinary unit.
The derived hom bijection, unit, and counit are obtained from the ordinary adjunction
using any flat-term K-flat source resolution and K-injective target replacement.
The derived unit and counit satisfy both triangle identities. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction"]
def derivedPullbackDirectImageAdjunction :
    DerivedPullbackDirectImageAdjunctionData R S φ :=
  let ordinary : modulePullback R S φ ⊣ moduleDirectImage φ :=
    modulePullbackDirectImageAdjunction R S φ
  { derivedAdj := ringedToposDerivedAdjunction R S φ ordinary
    derivedFromOrdinary := ringedToposDerivedAdjunctionResolutionFormulas R S φ ordinary _
      (ringedToposDerivedAdjunction_squares R S φ ordinary) }

end CategoryTheory.Sheaf
