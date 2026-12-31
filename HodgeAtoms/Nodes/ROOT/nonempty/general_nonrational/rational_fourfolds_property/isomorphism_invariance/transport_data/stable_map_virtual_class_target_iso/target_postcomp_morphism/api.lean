module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.target_postcomp_morphism
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.target_postcomp_morphism
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.postcomp_slice_basic
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.postcomp_slice_coherence
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.postcomp_fullsubcategory
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.postcomp_slice_basic.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.postcomp_slice_coherence.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.postcomp_fullsubcategory.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.degree_postcomp_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.integral_homology_map_iso
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api.strong_transformation.api
import TauCeti.AlgebraicGeometry.Curves.StableMaps.Category
import TauCeti.CategoryTheory.Core
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

noncomputable section

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicTopology AlgebraicTopology.Singular
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

open HodgeAtoms.Stack

/-- On underlying objects, the degree-restricted slice transformation is postcomposition with
the target isomorphism. -/
theorem markedMapPostcompDegreeSlice_app_obj_obj
    (Y Y' : SmoothProjectiveComplexVariety) (e : Y.scheme ≅ Y'.scheme)
    (he : e.hom ≫ Y'.structureMap = Y.structureMap) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
    (β' : IntegralSingularHomology 2 (ComplexPoint Y'.over))
    (hβ' : β' = IntegralKronecker.integralHomologyMap 2
      (complexAnalytification.map (Over.homMk e.hom he : Y.over ⟶ Y'.over)) β)
    (T : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ)
    (M : Pseudofunctor.ObjectProperty.Obj (degreeStableMapProperty Y n β) T) :
    (((markedMapPostcompDegreeSlice Y Y' e he n β β' hβ').app T).toFunctor.obj M).obj =
      (markedMapPostcompApp Y.structureMap Y'.structureMap e he n T.as.unop).obj M.obj := by
  letI : (degreeStableMapProperty Y n β).IsClosedUnderMapObj :=
    degreeStableMapProperty_isClosed Y n β
  letI : (degreeStableMapProperty Y' n β').IsClosedUnderMapObj :=
    degreeStableMapProperty_isClosed Y' n β'
  unfold markedMapPostcompDegreeSlice
  dsimp only
  have h := congrArg (fun F : (degreeStableMapProperty Y' n β').Obj T => F.obj)
    (Pseudofunctor.ObjectProperty.restrictStrongTrans_app_obj
      (degreeStableMapProperty Y n β) (degreeStableMapProperty Y' n β')
      (markedMapPostcompSlice Y.structureMap Y'.structureMap e he n)
      (fun {T M} hM => markedMapPostcompDegreeProperty Y Y' e he n β β' hβ' M hM)
      T M)
  simpa only [markedMapPostcompSlice_app_obj] using h

/-- Action of the target-postcomposition morphism on objects of the stable-map stack. -/
theorem stableMapPostcompMorphism_app_obj
    (Y Y' : SmoothProjectiveComplexVariety) (e : Y.scheme ≅ Y'.scheme)
    (he : e.hom ≫ Y'.structureMap = Y.structureMap) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
    (S : Scheme.{0})
    (x : (stableMapDMRealization Y n β).X.toSchPseudofunctor.obj ⟨op S⟩) :
    ((stableMapPostcompMorphism Y Y' e he n β).left.app ⟨op S⟩).toFunctor.obj x =
      ⟨⟨x.1.base,
        ((markedMapPostcompDegreeSlice Y Y' e he n β
            (IntegralKronecker.integralHomologyMap 2
              (complexAnalytification.map (Over.homMk e.hom he : Y.over ⟶ Y'.over)) β)
            rfl).app ⟨op x.1.base⟩).toFunctor.obj x.1.fiber⟩, x.2⟩ := by
  unfold stableMapPostcompMorphism
  unfold stableMapPostcompMorphismOfIso
  dsimp only
  exact StackOver.ofSliceMap_app_obj
    (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n β)
    (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y' n
      (IntegralKronecker.integralHomologyMap 2
        (complexAnalytification.map (Over.homMk e.hom he : Y.over ⟶ Y'.over)) β))
    (HilbertGraph.homologicalDegreeComponent_isStack.{0} Y n β)
    (HilbertGraph.homologicalDegreeComponent_isStack.{0} Y' n
      (IntegralKronecker.integralHomologyMap 2
        (complexAnalytification.map (Over.homMk e.hom he : Y.over ⟶ Y'.over)) β))
    (markedMapPostcompDegreeSlice Y Y' e he n β
      (IntegralKronecker.integralHomologyMap 2
        (complexAnalytification.map (Over.homMk e.hom he : Y.over ⟶ Y'.over)) β) rfl)
    S x

/-- Action of the inverse target-postcomposition morphism on objects of the stable-map stack. -/
theorem stableMapPostcompMorphismInv_app_obj
    (Y Y' : SmoothProjectiveComplexVariety) (e : Y.scheme ≅ Y'.scheme)
    (he : e.hom ≫ Y'.structureMap = Y.structureMap) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
    (S : Scheme.{0})
    (x : (stableMapDMRealization Y' n
        (IntegralKronecker.integralHomologyMap 2
          (complexAnalytification.map (Over.homMk e.hom he : Y.over ⟶ Y'.over)) β)).X.toSchPseudofunctor.obj
      ⟨op S⟩) :
    ((stableMapPostcompMorphismInv Y Y' e he n β).left.app ⟨op S⟩).toFunctor.obj x =
      ⟨⟨x.1.base,
        ((markedMapPostcompDegreeSlice Y' Y e.symm
            (schemeIso_inv_comp_structureMap e he) n
            (IntegralKronecker.integralHomologyMap 2
              (complexAnalytification.map
                (Over.homMk e.hom he : Y.over ⟶ Y'.over)) β)
            β
            (integralHomologyMap_inv_comp_targetIso Y Y' e he β)).app
              ⟨op x.1.base⟩).toFunctor.obj x.1.fiber⟩, x.2⟩ := by
  unfold stableMapPostcompMorphismInv
  unfold stableMapPostcompMorphismOfIso
  dsimp only
  exact StackOver.ofSliceMap_app_obj
    (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y' n
      (IntegralKronecker.integralHomologyMap 2
        (complexAnalytification.map (Over.homMk e.hom he : Y.over ⟶ Y'.over)) β))
    (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n β)
    (HilbertGraph.homologicalDegreeComponent_isStack.{0} Y' n
      (IntegralKronecker.integralHomologyMap 2
        (complexAnalytification.map (Over.homMk e.hom he : Y.over ⟶ Y'.over)) β))
    (HilbertGraph.homologicalDegreeComponent_isStack.{0} Y n β)
    (markedMapPostcompDegreeSlice Y' Y e.symm
      (schemeIso_inv_comp_structureMap e he) n
      (IntegralKronecker.integralHomologyMap 2
        (complexAnalytification.map
          (Over.homMk e.hom he : Y.over ⟶ Y'.over)) β)
      β (integralHomologyMap_inv_comp_targetIso Y Y' e he β))
    S x

/-- On the base map, target postcomposition leaves the slice object unchanged. -/
theorem stableMapPostcompMorphism_app_obj_base
    (Y Y' : SmoothProjectiveComplexVariety) (e : Y.scheme ≅ Y'.scheme)
    (he : e.hom ≫ Y'.structureMap = Y.structureMap) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
    (S : Scheme.{0})
    (x : (stableMapDMRealization Y n β).X.toSchPseudofunctor.obj ⟨op S⟩) :
    (((stableMapPostcompMorphism Y Y' e he n β).left.app ⟨op S⟩).toFunctor.obj x).1.base =
      x.1.base := by
  rw [stableMapPostcompMorphism_app_obj]

/-- On the fibre object, target postcomposition acts by target postcomposition on marked maps. -/
theorem stableMapPostcompMorphism_app_obj_fiber_obj
    (Y Y' : SmoothProjectiveComplexVariety) (e : Y.scheme ≅ Y'.scheme)
    (he : e.hom ≫ Y'.structureMap = Y.structureMap) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
    (S : Scheme.{0})
    (x : (stableMapDMRealization Y n β).X.toSchPseudofunctor.obj ⟨op S⟩) :
    HEq (((stableMapPostcompMorphism Y Y' e he n β).left.app ⟨op S⟩).toFunctor.obj x).1.fiber.obj
      ((markedMapPostcompApp Y.structureMap Y'.structureMap e he n x.1.base).obj x.1.fiber.obj) := by
  rw [stableMapPostcompMorphism_app_obj]
  exact heq_of_eq (markedMapPostcompDegreeSlice_app_obj_obj Y Y' e he n β
    (IntegralKronecker.integralHomologyMap 2
      (complexAnalytification.map (Over.homMk e.hom he : Y.over ⟶ Y'.over)) β)
    rfl ⟨op x.1.base⟩ x.1.fiber)

/-- On the base map, inverse target postcomposition leaves the slice object unchanged. -/
theorem stableMapPostcompMorphismInv_app_obj_base
    (Y Y' : SmoothProjectiveComplexVariety) (e : Y.scheme ≅ Y'.scheme)
    (he : e.hom ≫ Y'.structureMap = Y.structureMap) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
    (S : Scheme.{0})
    (x : (stableMapDMRealization Y' n
        (IntegralKronecker.integralHomologyMap 2
          (complexAnalytification.map (Over.homMk e.hom he : Y.over ⟶ Y'.over)) β)).X.toSchPseudofunctor.obj
      ⟨op S⟩) :
    (((stableMapPostcompMorphismInv Y Y' e he n β).left.app ⟨op S⟩).toFunctor.obj x).1.base =
      x.1.base := by
  rw [stableMapPostcompMorphismInv_app_obj]

/-- On the fibre object, inverse target postcomposition acts by inverse target postcomposition
on marked maps. -/
theorem stableMapPostcompMorphismInv_app_obj_fiber_obj
    (Y Y' : SmoothProjectiveComplexVariety) (e : Y.scheme ≅ Y'.scheme)
    (he : e.hom ≫ Y'.structureMap = Y.structureMap) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
    (S : Scheme.{0})
    (x : (stableMapDMRealization Y' n
        (IntegralKronecker.integralHomologyMap 2
          (complexAnalytification.map (Over.homMk e.hom he : Y.over ⟶ Y'.over)) β)).X.toSchPseudofunctor.obj
      ⟨op S⟩) :
    HEq (((stableMapPostcompMorphismInv Y Y' e he n β).left.app ⟨op S⟩).toFunctor.obj x).1.fiber.obj
      ((markedMapPostcompApp Y'.structureMap Y.structureMap e.symm
        (schemeIso_inv_comp_structureMap e he) n x.1.base).obj x.1.fiber.obj) := by
  rw [stableMapPostcompMorphismInv_app_obj]
  exact heq_of_eq (markedMapPostcompDegreeSlice_app_obj_obj Y' Y e.symm
    (schemeIso_inv_comp_structureMap e he) n
    (IntegralKronecker.integralHomologyMap 2
      (complexAnalytification.map (Over.homMk e.hom he : Y.over ⟶ Y'.over)) β)
    β (integralHomologyMap_inv_comp_targetIso Y Y' e he β)
    ⟨op x.1.base⟩ x.1.fiber)

set_option backward.isDefEq.respectTransparency false in
/-- Target postcomposition followed by inverse target postcomposition is the identity on objects
of the stable-map stack. -/
theorem stableMapPostcompMorphism_comp_inv_obj
    (Y Y' : SmoothProjectiveComplexVariety) (e : Y.scheme ≅ Y'.scheme)
    (he : e.hom ≫ Y'.structureMap = Y.structureMap) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
    (S : Scheme.{0})
    (x : (stableMapDMRealization Y n β).X.toSchPseudofunctor.obj ⟨op S⟩) :
    ((stableMapPostcompMorphismInv Y Y' e he n β).left.app ⟨op S⟩).toFunctor.obj
      (((stableMapPostcompMorphism Y Y' e he n β).left.app ⟨op S⟩).toFunctor.obj x) = x := by
  simp only [stableMapPostcompMorphismInv_app_obj, stableMapPostcompMorphism_app_obj]
  apply Subtype.ext
  refine Pseudofunctor.CoGrothendieck.ext rfl ?_
  apply heq_of_eq
  apply ObjectProperty.FullSubcategory.ext
  rw [markedMapPostcompDegreeSlice_app_obj_obj, markedMapPostcompDegreeSlice_app_obj_obj]
  exact markedMapPostcompApp_obj_comp_inv Y.structureMap Y'.structureMap e he
    (schemeIso_inv_comp_structureMap e he) n x.1.base x.1.fiber.obj

set_option backward.isDefEq.respectTransparency false in
/-- Inverse target postcomposition followed by target postcomposition is the identity on objects
of the stable-map stack. -/
theorem stableMapPostcompMorphism_inv_comp_obj
    (Y Y' : SmoothProjectiveComplexVariety) (e : Y.scheme ≅ Y'.scheme)
    (he : e.hom ≫ Y'.structureMap = Y.structureMap) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
    (S : Scheme.{0})
    (x : (stableMapDMRealization Y' n
        (IntegralKronecker.integralHomologyMap 2
          (complexAnalytification.map (Over.homMk e.hom he : Y.over ⟶ Y'.over)) β)).X.toSchPseudofunctor.obj
      ⟨op S⟩) :
    ((stableMapPostcompMorphism Y Y' e he n β).left.app ⟨op S⟩).toFunctor.obj
      (((stableMapPostcompMorphismInv Y Y' e he n β).left.app ⟨op S⟩).toFunctor.obj x) = x := by
  simp only [stableMapPostcompMorphism_app_obj, stableMapPostcompMorphismInv_app_obj]
  apply Subtype.ext
  refine Pseudofunctor.CoGrothendieck.ext rfl ?_
  apply heq_of_eq
  apply ObjectProperty.FullSubcategory.ext
  rw [markedMapPostcompDegreeSlice_app_obj_obj, markedMapPostcompDegreeSlice_app_obj_obj]
  exact markedMapPostcompApp_inv_comp_obj Y.structureMap Y'.structureMap e he
    (schemeIso_inv_comp_structureMap e he) n x.1.base x.1.fiber.obj

end HodgeAtoms

end

end
