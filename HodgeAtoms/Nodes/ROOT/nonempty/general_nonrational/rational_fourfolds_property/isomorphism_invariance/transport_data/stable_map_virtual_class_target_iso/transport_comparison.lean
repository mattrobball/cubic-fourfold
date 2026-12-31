module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.target_postcomp_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.target_postcomp_forgetful.strong_iso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.paste_inclusion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.cartesian_slice_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.stack_contraction

public section

open CategoryTheory Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicTopology AlgebraicTopology.Singular
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms

open Stack

/-- Inverse postcomposition transports both comparisons for the map to prestable curves. -/
theorem stableMapPostcompSlice_transport_comparison
    (Y Y' : SmoothProjectiveComplexVariety) (e : Y.scheme ≅ Y'.scheme)
    (he : e.hom ≫ Y'.structureMap = Y.structureMap) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
    (β' : IntegralSingularHomology 2 (ComplexPoint Y'.over))
    (hβback : β = IntegralKronecker.integralHomologyMap 2
      (complexAnalytification.map
        (Over.homMk e.symm.hom (schemeIso_inv_comp_structureMap e he) :
          Y'.over ⟶ Y.over)) β') :
    let S := Spec (.of ℂ)
    letI := degreeStableMapProperty_isClosed Y n β
    letI := degreeStableMapProperty_isClosed Y' n β'
    let M := (degreeStableMapProperty Y n β).fullsubcategory
    let M' := (degreeStableMapProperty Y' n β').fullsubcategory
    let B := prestableCurveStack n S
    let R := (Over.forget S).op.toPseudofunctor
    let g := markedMapPostcompDegreeSlice Y' Y e.symm
      (schemeIso_inv_comp_structureMap e he) n β' β hβback
    ∀ (p₀ : M ⟶ B) (p : sliceExtension M ⟶ sliceExtension B)
      (iM : M ⟶ R.comp (sliceExtension M)) (iB : B ⟶ R.comp (sliceExtension B)),
      IsSliceInclusion.{1, 0, 0, 1} M iM →
      (liftStrongTrans.{1} p₀ ≫ markedCurveStackLiftToFamilies n S ≅
        degreeForgetfulMorphism Y n β) →
      (iM ≫ R.whiskerLeft p ≅ p₀ ≫ iB) →
      ∃ iM' : M' ⟶ R.comp (sliceExtension M'),
        IsSliceInclusion.{1, 0, 0, 1} M' iM' ∧
        Nonempty (liftStrongTrans.{1} (g ≫ p₀) ≫ markedCurveStackLiftToFamilies n S ≅
          degreeForgetfulMorphism Y' n β') ∧
        Nonempty (iM' ≫ R.whiskerLeft (sliceExtensionMap g ≫ p) ≅ (g ≫ p₀) ≫ iB) := by
  intro S M M' B R g p₀ p iM iB hi mp ip
  obtain ⟨iM', hi'⟩ := exists_isSliceInclusion M'
  refine ⟨iM', hi', ?_, sliceExtensionMap_paste_inclusion g p₀ p iM' iM iB hi' hi ip⟩
  obtain ⟨a⟩ := liftStrongTrans_vcomp_iso.{1} g p₀
  let L := markedCurveStackLiftToFamilies n S
  exact ⟨whiskerRightIso a L ≪≫
    associator (liftStrongTrans.{1} g) (liftStrongTrans.{1} p₀) L ≪≫
    whiskerLeftIso (liftStrongTrans.{1} g) mp ≪≫
    stableMapPostcompSlice_forgetful_iso Y Y' e he n β β' hβback⟩

end HodgeAtoms
