module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.target_postcomp_morphism.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeForgetfulMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.tautological_curve_public.tautologicalCurve
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.target_postcomp_morphism
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.postcomp_slice_basic
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.postcomp_slice_coherence
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.postcomp_fullsubcategory
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism_public.forgetfulMorphismOn
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans

noncomputable section

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicTopology AlgebraicTopology.Singular
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

open HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Forgetting the target after postcomposition with a target isomorphism agrees with the
forgetful morphism on the postcomposed target, componentwise on functors. -/
theorem forgetful_postcomp_app_functor_eq
    (Y Y' : SmoothProjectiveComplexVariety) (e : Y.scheme ≅ Y'.scheme)
    (he : e.hom ≫ Y'.structureMap = Y.structureMap) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
    (β' : IntegralSingularHomology 2 (ComplexPoint Y'.over))
    (hβback : β = IntegralKronecker.integralHomologyMap 2
      (complexAnalytification.map
        (Over.homMk e.symm.hom (schemeIso_inv_comp_structureMap e he) :
          Y'.over ⟶ Y.over)) β')
    (T : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ) :
    letI : (degreeStableMapProperty Y n β).IsClosedUnderMapObj :=
      degreeStableMapProperty_isClosed Y n β
    letI : (degreeStableMapProperty Y' n β').IsClosedUnderMapObj :=
      degreeStableMapProperty_isClosed Y' n β'
    ((liftStrongTrans.{1}
        (markedMapPostcompDegreeSlice Y' Y e.symm
          (schemeIso_inv_comp_structureMap e he) n β' β hβback) ≫
      degreeForgetfulMorphism Y n β).app T).toFunctor =
      ((degreeForgetfulMorphism Y' n β').app T).toFunctor := by
  letI : (degreeStableMapProperty Y n β).IsClosedUnderMapObj :=
    degreeStableMapProperty_isClosed Y n β
  letI : (degreeStableMapProperty Y' n β').IsClosedUnderMapObj :=
    degreeStableMapProperty_isClosed Y' n β'
  apply CategoryTheory.Functor.hext
  · intro x
    rfl
  · intro x y f
    exact HEq.rfl

theorem forgetful_postcomp_app_eq
    (Y Y' : SmoothProjectiveComplexVariety) (e : Y.scheme ≅ Y'.scheme)
    (he : e.hom ≫ Y'.structureMap = Y.structureMap) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
    (β' : IntegralSingularHomology 2 (ComplexPoint Y'.over))
    (hβback : β = IntegralKronecker.integralHomologyMap 2
      (complexAnalytification.map
        (Over.homMk e.symm.hom (schemeIso_inv_comp_structureMap e he) :
          Y'.over ⟶ Y.over)) β')
    (T : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ) :
    letI : (degreeStableMapProperty Y n β).IsClosedUnderMapObj :=
      degreeStableMapProperty_isClosed Y n β
    letI : (degreeStableMapProperty Y' n β').IsClosedUnderMapObj :=
      degreeStableMapProperty_isClosed Y' n β'
    ((liftStrongTrans.{1}
        (markedMapPostcompDegreeSlice Y' Y e.symm
          (schemeIso_inv_comp_structureMap e he) n β' β hβback) ≫
      degreeForgetfulMorphism Y n β).app T) =
      ((degreeForgetfulMorphism Y' n β').app T) := by
  letI : (degreeStableMapProperty Y n β).IsClosedUnderMapObj :=
    degreeStableMapProperty_isClosed Y n β
  letI : (degreeStableMapProperty Y' n β').IsClosedUnderMapObj :=
    degreeStableMapProperty_isClosed Y' n β'
  apply CategoryTheory.Cat.Hom.ext
  exact forgetful_postcomp_app_functor_eq Y Y' e he n β β' hβback T

set_option backward.isDefEq.respectTransparency false in
noncomputable def forgetful_postcomp_app_iso
    (Y Y' : SmoothProjectiveComplexVariety) (e : Y.scheme ≅ Y'.scheme)
    (he : e.hom ≫ Y'.structureMap = Y.structureMap) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
    (β' : IntegralSingularHomology 2 (ComplexPoint Y'.over))
    (hβback : β = IntegralKronecker.integralHomologyMap 2
      (complexAnalytification.map
        (Over.homMk e.symm.hom (schemeIso_inv_comp_structureMap e he) :
          Y'.over ⟶ Y.over)) β')
    (T : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ) :
    letI : (degreeStableMapProperty Y n β).IsClosedUnderMapObj :=
      degreeStableMapProperty_isClosed Y n β
    letI : (degreeStableMapProperty Y' n β').IsClosedUnderMapObj :=
      degreeStableMapProperty_isClosed Y' n β'
    ((liftStrongTrans.{1}
        (markedMapPostcompDegreeSlice Y' Y e.symm
          (schemeIso_inv_comp_structureMap e he) n β' β hβback) ≫
      degreeForgetfulMorphism Y n β).app T) ≅
      ((degreeForgetfulMorphism Y' n β').app T) := by
  letI : (degreeStableMapProperty Y n β).IsClosedUnderMapObj :=
    degreeStableMapProperty_isClosed Y n β
  letI : (degreeStableMapProperty Y' n β').IsClosedUnderMapObj :=
    degreeStableMapProperty_isClosed Y' n β'
  apply CategoryTheory.Cat.Hom.isoMk
  apply CategoryTheory.NatIso.ofComponents (fun X => Iso.refl _)

end HodgeAtoms

end

end