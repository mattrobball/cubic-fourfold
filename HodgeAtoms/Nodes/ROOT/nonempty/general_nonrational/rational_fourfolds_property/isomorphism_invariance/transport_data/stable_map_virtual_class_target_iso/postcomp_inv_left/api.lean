module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.target_postcomp_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.degree_postcomp_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.integral_homology_map_iso
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.target_postcomp_morphism
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api.strong_transformation.api

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicTopology.Singular
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms

open Stack

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- The underlying stack morphism of `stableMapPostcompMorphismInv` is the slice extension of
`markedMapPostcompDegreeSlice` for the inverse target isomorphism. -/
theorem stableMapPostcompMorphismInv_left
    (Y Y' : SmoothProjectiveComplexVariety) (e : Y.scheme ≅ Y'.scheme)
    (he : e.hom ≫ Y'.structureMap = Y.structureMap) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
    [(degreeStableMapProperty Y n β).IsClosedUnderMapObj]
    [(degreeStableMapProperty Y' n
      (IntegralKronecker.integralHomologyMap 2
        (complexAnalytification.map (Over.homMk e.hom he : Y.over ⟶ Y'.over)) β)).IsClosedUnderMapObj] :
    let β' : IntegralSingularHomology 2 (ComplexPoint Y'.over) :=
      IntegralKronecker.integralHomologyMap 2
        (complexAnalytification.map (Over.homMk e.hom he : Y.over ⟶ Y'.over)) β
    let hβback : β = IntegralKronecker.integralHomologyMap 2
      (complexAnalytification.map
        (Over.homMk e.symm.hom (schemeIso_inv_comp_structureMap e he) :
          Y'.over ⟶ Y.over)) β' :=
      integralHomologyMap_inv_comp_targetIso Y Y' e he β
    (stableMapPostcompMorphismInv Y Y' e he n β).left =
      (sliceExtensionMap (markedMapPostcompDegreeSlice Y' Y e.symm
        (schemeIso_inv_comp_structureMap e he) n β' β hβback) :
        StackInGroupoids.Hom (stableMapDMRealization Y' n β').X
          (stableMapDMRealization Y n β).X) := by
  intro β' hβback
  unfold stableMapPostcompMorphismInv stableMapPostcompMorphismOfIso
  exact StackOver.ofSliceMap_left
    (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y' n β')
    (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n β)
    (HilbertGraph.homologicalDegreeComponent_isStack.{0} Y' n β')
    (HilbertGraph.homologicalDegreeComponent_isStack.{0} Y n β)
    (markedMapPostcompDegreeSlice Y' Y e.symm
      (schemeIso_inv_comp_structureMap e he) n β' β hβback)

end HodgeAtoms
