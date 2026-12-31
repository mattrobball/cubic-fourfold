module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.target_postcomp_morphism.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.postcomp_fullsubcategory.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.target_postcomp_morphism
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.postcomp_fullsubcategory
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.postcomp_slice_basic
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.postcomp_slice_coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.postcomp_slice_basic.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.postcomp_slice_coherence.api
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

/-- Postcomposition with a target isomorphism is fully faithful on marked maps over a slice. -/
noncomputable def markedMapPostcompApp_fullyFaithful
    {Y Y' : Scheme.{0}} (sY : Y ⟶ Spec (.of ℂ)) (sY' : Y' ⟶ Spec (.of ℂ))
    (e : Y ≅ Y') (he : e.hom ≫ sY' = sY) (n : ℕ)
    (U : Over (Spec (.of ℂ))) :
    (markedMapPostcompApp sY sY' e he n U).FullyFaithful := by
  let θ := markedMapPostcompTarget sY sY' e he U
  let hθ := markedMapPostcompTarget_snd sY sY' e he U
  haveI : IsIso θ := markedMapPostcompTarget_isIso sY sY' e he U
  haveI hEquiv : (PrestableMap.postcompFunctor (n := n) θ hθ).IsEquivalence :=
    inferInstance
  have hPost : (PrestableMap.postcompFunctor (n := n) θ hθ).FullyFaithful := by
    haveI := hEquiv.faithful
    haveI := hEquiv.full
    exact Functor.FullyFaithful.ofFullyFaithful _
  let Ps : CategoryTheory.ObjectProperty
      (PrestableMap (pullback.snd sY U.hom) n) :=
    fun F => GenusZero F.curve.toBase
  let Pt : CategoryTheory.ObjectProperty
      (PrestableMap (pullback.snd sY' U.hom) n) :=
    fun F => GenusZero F.curve.toBase
  have hcomp : (Ps.ι ⋙ PrestableMap.postcompFunctor (n := n) θ hθ).FullyFaithful :=
    Ps.fullyFaithfulι.comp hPost
  have hF : ∀ X : Ps.FullSubcategory,
      Pt ((Ps.ι ⋙ PrestableMap.postcompFunctor (n := n) θ hθ).obj X) := by
    intro X
    change GenusZero
      (((Ps.ι ⋙ PrestableMap.postcompFunctor (n := n) θ hθ).obj X).curve.toBase)
    have hcurve :
        ((Ps.ι ⋙ PrestableMap.postcompFunctor (n := n) θ hθ).obj X).curve =
          X.obj.curve :=
      PrestableMap.postcompFunctor_obj_curve θ hθ X.obj
    rw [hcurve]
    exact X.property
  have hlift :
      (Pt.lift (Ps.ι ⋙ PrestableMap.postcompFunctor (n := n) θ hθ) hF ⋙
        Pt.ι).FullyFaithful := by
    rw [CategoryTheory.ObjectProperty.lift_comp_ι]
    exact hcomp
  have hG :
      (Pt.lift (Ps.ι ⋙ PrestableMap.postcompFunctor (n := n) θ hθ) hF).FullyFaithful :=
    Functor.FullyFaithful.ofCompFaithful (G := Pt.ι) hlift
  unfold markedMapPostcompApp
  exact Functor.FullyFaithful.core hG

/-- On every slice, the degree-restricted postcomposition transformation is an equivalence. -/
theorem markedMapPostcompDegreeSlice_app_isEquivalence
    (Y Y' : SmoothProjectiveComplexVariety) (e : Y.scheme ≅ Y'.scheme)
    (he : e.hom ≫ Y'.structureMap = Y.structureMap) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
    (β' : IntegralSingularHomology 2 (ComplexPoint Y'.over))
    (hβ' : β' = IntegralKronecker.integralHomologyMap 2
      (complexAnalytification.map (Over.homMk e.hom he : Y.over ⟶ Y'.over)) β)
    (hβback : β = IntegralKronecker.integralHomologyMap 2
      (complexAnalytification.map
        (Over.homMk e.symm.hom (schemeIso_inv_comp_structureMap e he) : Y'.over ⟶ Y.over)) β')
    (U : Over (Spec (.of ℂ))) :
    ((markedMapPostcompDegreeSlice Y Y' e he n β β' hβ').app ⟨op U⟩).toFunctor.IsEquivalence := by
  letI : (degreeStableMapProperty Y n β).IsClosedUnderMapObj :=
    degreeStableMapProperty_isClosed Y n β
  letI : (degreeStableMapProperty Y' n β').IsClosedUnderMapObj :=
    degreeStableMapProperty_isClosed Y' n β'
  unfold markedMapPostcompDegreeSlice
  refine Pseudofunctor.ObjectProperty.restrictApp_isEquivalence
    (degreeStableMapProperty Y n β) (degreeStableMapProperty Y' n β')
    (markedMapPostcompSlice Y.structureMap Y'.structureMap e he n)
    (fun {T M} hM => markedMapPostcompDegreeProperty Y Y' e he n β β' hβ' M hM)
    (markedMapPostcompSlice Y'.structureMap Y.structureMap e.symm
      (schemeIso_inv_comp_structureMap e he) n)
    (fun {T M} hM => markedMapPostcompDegreeProperty Y' Y e.symm
      (schemeIso_inv_comp_structureMap e he) n β' β hβback M hM)
    ⟨op U⟩ ?_ ?_
  · dsimp only [markedMapPostcompSlice]
    exact markedMapPostcompApp_fullyFaithful Y.structureMap Y'.structureMap e he n U
  · intro N
    rw [markedMapPostcompSlice_app_obj, markedMapPostcompSlice_app_obj]
    exact markedMapPostcompApp_inv_comp_obj Y.structureMap Y'.structureMap e he
      (schemeIso_inv_comp_structureMap e he) n U N

/-- On every scheme, target postcomposition induces an equivalence of fibre groupoids. -/
theorem stableMapPostcompMorphism_isEquivalence
    (Y Y' : SmoothProjectiveComplexVariety) (e : Y.scheme ≅ Y'.scheme)
    (he : e.hom ≫ Y'.structureMap = Y.structureMap) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
    (S : Scheme.{0}) :
    ((stableMapPostcompMorphism Y Y' e he n β).left.app ⟨op S⟩).toFunctor.IsEquivalence := by
  have hFib : (stableMapPostcompMorphism Y Y' e he n β).left.IsFiberwiseEquiv := by
    unfold stableMapPostcompMorphism
    unfold stableMapPostcompMorphismOfIso
    refine StackOver.ofSliceMap_isFiberwiseEquiv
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
          (complexAnalytification.map (Over.homMk e.hom he : Y.over ⟶ Y'.over)) β)
        rfl) ?_
    intro U
    exact markedMapPostcompDegreeSlice_app_isEquivalence Y Y' e he n β
      (IntegralKronecker.integralHomologyMap 2
        (complexAnalytification.map (Over.homMk e.hom he : Y.over ⟶ Y'.over)) β)
      rfl (integralHomologyMap_inv_comp_targetIso Y Y' e he β) U
  exact (TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mp hFib S

end HodgeAtoms

end

end
