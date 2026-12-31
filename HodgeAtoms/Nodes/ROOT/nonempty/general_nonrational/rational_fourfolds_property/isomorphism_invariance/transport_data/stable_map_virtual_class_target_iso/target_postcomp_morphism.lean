module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.postcomp_slice_basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.postcomp_slice_coherence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.postcomp_fullsubcategory
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.postcomp_fullsubcategory.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.postcomp_slice_coherence.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.degree_postcomp_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.integral_homology_map_iso
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api.strong_transformation.api

noncomputable section

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicTopology AlgebraicTopology.Singular
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

open HodgeAtoms.Stack

/-- The postcomposition target map of `e` and that of `e.symm` compose to the identity. -/
theorem markedMapPostcompTarget_comp_inv
    {Y Y' : Scheme.{0}} (sY : Y ⟶ Spec (.of ℂ)) (sY' : Y' ⟶ Spec (.of ℂ))
    (e : Y ≅ Y') (he : e.hom ≫ sY' = sY)
    (heInv : e.symm.hom ≫ sY = sY')
    (U : Over (Spec (.of ℂ))) :
    markedMapPostcompTarget sY sY' e he U ≫
      markedMapPostcompTarget sY' sY e.symm heInv U =
      𝟙 (pullback sY U.hom) := by
  apply Limits.pullback.hom_ext
  · simp only [Category.id_comp]
    calc
      (markedMapPostcompTarget sY sY' e he U ≫
          markedMapPostcompTarget sY' sY e.symm heInv U) ≫ pullback.fst sY U.hom
          = markedMapPostcompTarget sY sY' e he U ≫
              pullback.fst sY' U.hom ≫ e.symm.hom := by
            rw [Category.assoc, markedMapPostcompTarget_fst sY' sY e.symm heInv U]
      _ = (markedMapPostcompTarget sY sY' e he U ≫ pullback.fst sY' U.hom) ≫
              e.symm.hom := (Category.assoc _ _ _).symm
      _ = (pullback.fst sY U.hom ≫ e.hom) ≫ e.symm.hom := by
            rw [markedMapPostcompTarget_fst sY sY' e he U]
      _ = pullback.fst sY U.hom ≫ (e.hom ≫ e.symm.hom) := Category.assoc _ _ _
      _ = pullback.fst sY U.hom := by
            rw [Iso.symm_hom, e.hom_inv_id, Category.comp_id]
  · simp only [Category.assoc, Category.id_comp, markedMapPostcompTarget_snd]

/-- The postcomposition target map of `e.symm` and that of `e` compose to the identity. -/
theorem markedMapPostcompTarget_inv_comp
    {Y Y' : Scheme.{0}} (sY : Y ⟶ Spec (.of ℂ)) (sY' : Y' ⟶ Spec (.of ℂ))
    (e : Y ≅ Y') (he : e.hom ≫ sY' = sY)
    (heInv : e.symm.hom ≫ sY = sY')
    (U : Over (Spec (.of ℂ))) :
    markedMapPostcompTarget sY' sY e.symm heInv U ≫
      markedMapPostcompTarget sY sY' e he U =
      𝟙 (pullback sY' U.hom) := by
  apply Limits.pullback.hom_ext
  · simp only [Category.id_comp]
    calc
      (markedMapPostcompTarget sY' sY e.symm heInv U ≫
          markedMapPostcompTarget sY sY' e he U) ≫ pullback.fst sY' U.hom
          = markedMapPostcompTarget sY' sY e.symm heInv U ≫
              pullback.fst sY U.hom ≫ e.hom := by
            rw [Category.assoc, markedMapPostcompTarget_fst sY sY' e he U]
      _ = (markedMapPostcompTarget sY' sY e.symm heInv U ≫ pullback.fst sY U.hom) ≫
              e.hom := (Category.assoc _ _ _).symm
      _ = (pullback.fst sY' U.hom ≫ e.symm.hom) ≫ e.hom := by
            rw [markedMapPostcompTarget_fst sY' sY e.symm heInv U]
      _ = pullback.fst sY' U.hom ≫ (e.symm.hom ≫ e.hom) := Category.assoc _ _ _
      _ = pullback.fst sY' U.hom := by
            rw [Iso.symm_hom, e.inv_hom_id, Category.comp_id]
  · simp only [Category.assoc, Category.id_comp, markedMapPostcompTarget_snd]

/-- Postcomposition with `e` followed by postcomposition with `e.symm` is the identity on
marked maps over any slice object. -/
theorem markedMapPostcompApp_obj_comp_inv
    {Y Y' : Scheme.{0}} (sY : Y ⟶ Spec (.of ℂ)) (sY' : Y' ⟶ Spec (.of ℂ))
    (e : Y ≅ Y') (he : e.hom ≫ sY' = sY)
    (heInv : e.symm.hom ≫ sY = sY')
    (n : ℕ) (U : Over (Spec (.of ℂ)))
    (η : MarkedMapObject sY U.hom n) :
    (markedMapPostcompApp sY' sY e.symm heInv n U).obj
      ((markedMapPostcompApp sY sY' e he n U).obj η) = η := by
  apply core_eq_of_of_eq
  apply ObjectProperty.FullSubcategory.ext
  rw [markedMapPostcompApp_obj_of_obj, markedMapPostcompApp_obj_of_obj]
  dsimp only [PrestableMap.postcompFunctor]
  rw [PrestableMap.postcomp_postcomp]
  simp only [markedMapPostcompTarget_comp_inv sY sY' e he heInv U,
    PrestableMap.postcomp_id]

/-- Postcomposition with `e.symm` followed by postcomposition with `e` is the identity on
marked maps over any slice object. -/
theorem markedMapPostcompApp_inv_comp_obj
    {Y Y' : Scheme.{0}} (sY : Y ⟶ Spec (.of ℂ)) (sY' : Y' ⟶ Spec (.of ℂ))
    (e : Y ≅ Y') (he : e.hom ≫ sY' = sY)
    (heInv : e.symm.hom ≫ sY = sY')
    (n : ℕ) (U : Over (Spec (.of ℂ)))
    (η : MarkedMapObject sY' U.hom n) :
    (markedMapPostcompApp sY sY' e he n U).obj
      ((markedMapPostcompApp sY' sY e.symm heInv n U).obj η) = η := by
  apply core_eq_of_of_eq
  apply ObjectProperty.FullSubcategory.ext
  rw [markedMapPostcompApp_obj_of_obj, markedMapPostcompApp_obj_of_obj]
  dsimp only [PrestableMap.postcompFunctor]
  rw [PrestableMap.postcomp_postcomp]
  simp only [markedMapPostcompTarget_inv_comp sY sY' e he heInv U,
    PrestableMap.postcomp_id]

/-- The inverse of a structure isomorphism preserves the structure map to `Spec ℂ`. -/
theorem schemeIso_inv_comp_structureMap
    {Y Y' : SmoothProjectiveComplexVariety} (e : Y.scheme ≅ Y'.scheme)
    (he : e.hom ≫ Y'.structureMap = Y.structureMap) :
    e.symm.hom ≫ Y.structureMap = Y'.structureMap := by
  rw [← he, ← Category.assoc, Iso.symm_hom, e.inv_hom_id, Category.id_comp]

/-- Pushing a curve class along a target isomorphism and then back along its inverse returns
the original class. -/
theorem integralHomologyMap_inv_comp_targetIso
    (Y Y' : SmoothProjectiveComplexVariety) (e : Y.scheme ≅ Y'.scheme)
    (he : e.hom ≫ Y'.structureMap = Y.structureMap)
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    let eO : Y.over ⟶ Y'.over := Over.homMk e.hom he
    let heInv : e.symm.hom ≫ Y.structureMap = Y'.structureMap :=
      schemeIso_inv_comp_structureMap e he
    let eOInv : Y'.over ⟶ Y.over := Over.homMk e.symm.hom heInv
    let β' : IntegralSingularHomology 2 (ComplexPoint Y'.over) :=
      IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map eO) β
    β = IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map eOInv) β' := by
  intro eO heInv eOInv β'
  symm
  let eO_iso : Y.over ≅ Y'.over := Over.isoMk e he
  have heq : eO_iso.hom = eO := by
    apply Over.OverMorphism.ext
    simp only [eO_iso, Over.isoMk_hom_left]
    rfl
  have heqInv : eO_iso.inv = eOInv := by
    apply Over.OverMorphism.ext
    simp only [eO_iso, eOInv, Over.isoMk_inv_left]
    rfl
  let f := complexAnalytification.mapIso eO_iso
  have hhom : f.hom = complexAnalytification.map eO := by
    rw [CategoryTheory.Functor.mapIso_hom, heq]
  have hinv : f.inv = complexAnalytification.map eOInv := by
    rw [CategoryTheory.Functor.mapIso_inv, heqInv]
  have h := IntegralKronecker.integralHomologyMap_inv_hom_apply f β
  rw [hinv, hhom] at h
  exact h

/-- Postcomposition with a target isomorphism preserves the fixed-degree stable-map locus,
sending a degree-`β` marked map to a degree-`e_* β` marked map. -/
theorem markedMapPostcompDegreeProperty
    (Y Y' : SmoothProjectiveComplexVariety) (e : Y.scheme ≅ Y'.scheme)
    (he : e.hom ≫ Y'.structureMap = Y.structureMap) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
    (β' : IntegralSingularHomology 2 (ComplexPoint Y'.over))
    (hβ' : β' = IntegralKronecker.integralHomologyMap 2
      (complexAnalytification.map (Over.homMk e.hom he : Y.over ⟶ Y'.over)) β)
    {T : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ}
    (M : (markedMapSlicePseudofunctor Y.structureMap n).obj T)
    (hM : (degreeStableMapProperty Y n β).prop T M) :
    (degreeStableMapProperty Y' n β').prop T
      (((markedMapPostcompSlice Y.structureMap Y'.structureMap e he n).app T).toFunctor.obj M) := by
  rw [hβ']
  exact degreeStableMapProperty_postcomp_iso Y Y' e he n β M hM

/-- The strong transformation on fixed-degree full subcategories induced by a target
isomorphism and a proof identifying the target homology class. -/
noncomputable def markedMapPostcompDegreeSlice
    (Y Y' : SmoothProjectiveComplexVariety) (e : Y.scheme ≅ Y'.scheme)
    (he : e.hom ≫ Y'.structureMap = Y.structureMap) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
    (β' : IntegralSingularHomology 2 (ComplexPoint Y'.over))
    (hβ' : β' = IntegralKronecker.integralHomologyMap 2
      (complexAnalytification.map (Over.homMk e.hom he : Y.over ⟶ Y'.over)) β) :
    letI : (degreeStableMapProperty Y n β).IsClosedUnderMapObj :=
      degreeStableMapProperty_isClosed Y n β
    letI : (degreeStableMapProperty Y' n β').IsClosedUnderMapObj :=
      degreeStableMapProperty_isClosed Y' n β'
    (degreeStableMapProperty Y n β).fullsubcategory ⟶
      (degreeStableMapProperty Y' n β').fullsubcategory := by
  letI : (degreeStableMapProperty Y n β).IsClosedUnderMapObj :=
    degreeStableMapProperty_isClosed Y n β
  letI : (degreeStableMapProperty Y' n β').IsClosedUnderMapObj :=
    degreeStableMapProperty_isClosed Y' n β'
  exact Pseudofunctor.ObjectProperty.restrictStrongTrans
    (degreeStableMapProperty Y n β) (degreeStableMapProperty Y' n β')
    (markedMapPostcompSlice Y.structureMap Y'.structureMap e he n)
    (fun {T M} hM => markedMapPostcompDegreeProperty Y Y' e he n β β' hβ' M hM)

/-- The stack morphism from `stableMapDMRealization Y n β` to `stableMapDMRealization Y' n β'`
induced by a target isomorphism `e` and a proof that `β'` is the homology pushforward of `β`. -/
noncomputable def stableMapPostcompMorphismOfIso
    (Y Y' : SmoothProjectiveComplexVariety) (e : Y.scheme ≅ Y'.scheme)
    (he : e.hom ≫ Y'.structureMap = Y.structureMap) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
    (β' : IntegralSingularHomology 2 (ComplexPoint Y'.over))
    (hβ' : β' = IntegralKronecker.integralHomologyMap 2
      (complexAnalytification.map (Over.homMk e.hom he : Y.over ⟶ Y'.over)) β) :
    StackOver.Hom (stableMapDMRealization Y n β) (stableMapDMRealization Y' n β') := by
  exact StackOver.ofSliceMap
    (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n β)
    (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y' n β')
    (HilbertGraph.homologicalDegreeComponent_isStack.{0} Y n β)
    (HilbertGraph.homologicalDegreeComponent_isStack.{0} Y' n β')
    (markedMapPostcompDegreeSlice Y Y' e he n β β' hβ')

/-- Target postcomposition morphism on stable-map stacks induced by a target isomorphism. -/
noncomputable def stableMapPostcompMorphism
    (Y Y' : SmoothProjectiveComplexVariety) (e : Y.scheme ≅ Y'.scheme)
    (he : e.hom ≫ Y'.structureMap = Y.structureMap) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    StackOver.Hom (stableMapDMRealization Y n β)
      (stableMapDMRealization Y' n
        (IntegralKronecker.integralHomologyMap 2
          (complexAnalytification.map (Over.homMk e.hom he : Y.over ⟶ Y'.over)) β)) :=
  stableMapPostcompMorphismOfIso Y Y' e he n β _ rfl

/-- Inverse target postcomposition morphism on stable-map stacks induced by a target
isomorphism. -/
noncomputable def stableMapPostcompMorphismInv
    (Y Y' : SmoothProjectiveComplexVariety) (e : Y.scheme ≅ Y'.scheme)
    (he : e.hom ≫ Y'.structureMap = Y.structureMap) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    StackOver.Hom
      (stableMapDMRealization Y' n
        (IntegralKronecker.integralHomologyMap 2
          (complexAnalytification.map (Over.homMk e.hom he : Y.over ⟶ Y'.over)) β))
      (stableMapDMRealization Y n β) := by
  let heInv : e.symm.hom ≫ Y.structureMap = Y'.structureMap :=
    schemeIso_inv_comp_structureMap e he
  let β' : IntegralSingularHomology 2 (ComplexPoint Y'.over) :=
    IntegralKronecker.integralHomologyMap 2
      (complexAnalytification.map (Over.homMk e.hom he : Y.over ⟶ Y'.over)) β
  have hβback : β = IntegralKronecker.integralHomologyMap 2
      (complexAnalytification.map
        (Over.homMk e.symm.hom heInv : Y'.over ⟶ Y.over)) β' := by
    exact integralHomologyMap_inv_comp_targetIso Y Y' e he β
  exact stableMapPostcompMorphismOfIso Y' Y e.symm heInv n β' β hβback

end HodgeAtoms

end

end
