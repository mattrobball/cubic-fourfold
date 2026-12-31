module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.has_normalization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.slice_evaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.target_postcomp_eval
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.comp.incl.api
import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action.api.degreeEvaluationOver_left
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api.strong_transformation.api
public section

set_option autoImplicit false
open CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false
local notation "R*(" f "," hS "," hX ")" =>
  unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hS hX)
local notation "SDM" T:max =>
  algebraicSpace_isDeligneMumford (Spaces.AlgSpace.ofScheme.obj T)
local notation "fst(" p "," q ")" => TauCeti.Stack.twoFiberProduct.fst.{1, 0} p q
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "value(" Y "," n "," β "," i ")" => Pseudofunctor.StrongTrans.vcomp
  (Over.Hom.left (evaluationProductMorphism Y n β))
  (schemeStackMap (WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i))

open Opposite
local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)
local notation "base" => Spec (CommRingCat.of ℂ)


local notation "cmp" => @CategoryStruct.comp (Over (schemeStack base)) inferInstance _ _ _
local notation "ev(" W "," m "," β "," i "," l ")" =>
  Pseudofunctor.StrongTrans.vcomp value(W,m,β,l) (schemeStackMap (Over.Hom.left i))

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "real(" X "," Y "," n "," β "," p ")" =>
  StackOver.ofSliceMap (X).property.1 (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n β)
    (X).property.2 (HilbertGraph.homologicalDegreeComponent_isStack.{0} Y n β) p

/-- The value at a mark of a map to stable maps given on the slice is the marked section of
its family followed by the map of the family and the map of targets. -/
theorem bigJFixed_real_value (Y W : SmoothProjectiveComplexVariety) (i : W.over ⟶ Y.over)
    (n : ℕ) (β : H₂(W)) (l : Fin n) (X : FppfSliceStack base) :
    letI := degreeStableMapProperty_isClosed W n β
    ∀ (p : X.val ⟶ (degreeStableMapProperty W n β).fullsubcategory)
      (T : Scheme.{0}) (s : T ⟶ base) (ξ : X.val.obj ⟨op (Over.mk s)⟩),
    let η := (p.app ⟨op (Over.mk s)⟩).toFunctor.obj ξ
    pt (yoneda.obj Y.scheme) (fib[(real(X,W,n,β,p)).left.vcomp ev(W,n,β,i,l),⟨op T⟩].obj
        ((inclFibre (F := X.val) T s).obj ξ)) =
      η.obj.of.obj.curve.marking l ≫ η.obj.of.obj.map ≫ pullback.fst W.structureMap s ≫
        i.left := by
  intro p T s ξ η
  have h1 : fib[(real(X,W,n,β,p)).left,⟨op T⟩].obj ((inclFibre (F := X.val) T s).obj ξ) =
      (inclFibre T s).obj η := by
    rw [StackOver.ofSliceMap_left]
    exact sliceMap_obj_inclFibre_eq p T s ξ
  have h2 := evaluationProductMorphism_onFamily W n β T s η
  have h3 : (schemePowerLift W.over n
      (fun j => degreeEvaluationOver W n β (Over.mk s) j η)).left ≫
      WidePullback.π (fun _ : Fin n => W.over.hom) l =
      (degreeEvaluationOver W n β (Over.mk s) l η).left :=
    congrArg (fun f => f.left) (schemePowerLift_proj W.over n
      (fun j => degreeEvaluationOver W n β (Over.mk s) j η) l)
  have h4 := degreeEvaluationOver_left W n β (Over.mk s) l η
  have h5 : pt (yoneda.obj Y.scheme) (fib[(real(X,W,n,β,p)).left.vcomp ev(W,n,β,i,l),⟨op T⟩].obj
        ((inclFibre (F := X.val) T s).obj ξ)) =
      pt (yoneda.obj (schemePower W.over n).left)
        (fib[(evaluationProductMorphism W n β).left,⟨op T⟩].obj
          (fib[(real(X,W,n,β,p)).left,⟨op T⟩].obj ((inclFibre (F := X.val) T s).obj ξ))) ≫
        WidePullback.π (fun _ : Fin n => W.over.hom) l ≫ i.left :=
    (pt_schemeStackMap_apply i.left _).trans
      ((congrArg (fun f => f ≫ i.left) (pt_schemeStackMap_apply
        (WidePullback.π (fun _ : Fin n => W.over.hom) l) _)).trans (Category.assoc _ _ _))
  rw [h5, h1, h2]
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun f => f ≫ i.left) (h3.trans h4)).trans (by simp only [Category.assoc]; rfl))

end HodgeAtoms.Stack
