module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action.api.degreeEvaluationOver_left
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator_public.evaluationProductMorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_slice
import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Finset
import Mathlib.Data.Finset.Functor
import Mathlib.Data.Finset.Grade
import Mathlib.Data.Finset.Interval
import Mathlib.Topology.List

public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped DirectSum Pseudofunctor.StrongTrans

namespace HodgeAtoms

local notation "Cell(" X "," Z ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor X) (G := StackInGroupoids.toSchPseudofunctor Z)) f g

/-- The family description identifies the composite with evaluation with the small diagonal. -/
@[blueprint "degree_zero_three_point_constant_family_eval_diagonal_of_family"]
theorem degreeZero_threePoint_constantFamily_eval_diagonal_of_family
    (Y : SmoothProjectiveComplexVariety) :
    let S := Spec (CommRingCat.of ℂ)
    let YStack : StackOver S := ⟨schemeStack Y.scheme, schemeStackMap Y.structureMap⟩
    let M₃ := stableMapDMRealization Y 3 0
    let Yn₃ := schemePower Y.over 3
    let Yn₃Stack : StackOver S := ⟨schemeStack Yn₃.left, schemeStackMap Yn₃.hom⟩
    let ev₃ : StackOver.Hom M₃ Yn₃Stack := evaluationProductMorphism Y 3 0
    let diagonal := schemePowerLift Y.over 3 (fun _ => 𝟙 Y.over)
    let diagonalStack : StackOver.Hom YStack Yn₃Stack :=
      StackOver.Hom.mk' (schemeStackMap diagonal.left) (fun _ _ => by
        change _ ≫ diagonal.left ≫ Yn₃.hom = _ ≫ Y.over.hom
        rw [Over.w diagonal])
    let line := ProjectiveSpace.toBase (Fin 2) S
    let coordinates : Fin 3 → Fin 2 → ℂ := ![![1, 0], ![1, 1], ![0, 1]]
    let marks : Fin 3 → (S ⟶ ProjectiveSpace (Fin 2) S) := fun i =>
      ComplexProjectiveSpace.vectorToProjectiveSpace (n := 1) (coordinates i) (by
        intro h
        fin_cases i <;> first
        | simpa [coordinates] using congrFun h (0 : Fin 2)
        | simpa [coordinates] using congrFun h (1 : Fin 2))
    letI := degreeStableMapProperty_isClosed Y 3 0
    let threePointFamilies := (degreeStableMapProperty Y 3 0).fullsubcategory
    ∀ (constant : StackOver.Hom YStack M₃),
      (∀ (T : Over S) (y : T ⟶ Y.over),
        let yPoint : YStack.X.toSchPseudofunctor.obj ⟨op T.left⟩ := ⟨⟨y.left⟩⟩
        let image := ((constant.left.app ⟨op T.left⟩).toFunctor.obj yPoint)
        ∃ ξ : threePointFamilies.obj ⟨op (Over.mk T.hom)⟩,
          (inclFibre (F := threePointFamilies) T.left T.hom).obj ξ = image ∧
          let family := ξ.obj.of.obj
          ∃ e : family.curve.total ≅ pullback line T.hom,
            e.hom ≫ pullback.snd line T.hom = family.curve.toBase ∧
            (∀ i, family.curve.marking i ≫ e.hom ≫ pullback.fst line T.hom = T.hom ≫ marks i) ∧
            family.map ≫ pullback.fst Y.structureMap T.hom =
              e.hom ≫ pullback.snd line T.hom ≫ y.left) →
      Nonempty (Cell(YStack.X, Yn₃Stack.X;
        constant.left.vcomp ev₃.left, diagonalStack.left)) := by
  intro S YStack M₃ Yn₃ Yn₃Stack ev₃ diagonal diagonalStack line coordinates marks
    threePointFamilies constant hFamily
  refine ⟨eqToIso ?_⟩
  apply strongTrans_eq_of_pt
  intro R x
  obtain ⟨⟨y⟩⟩ := x
  let T : Over S := Over.mk (y ≫ Y.structureMap)
  let yOver : T ⟶ Y.over := Over.homMk y rfl
  obtain ⟨ξ, himage, e, hbase, _, hmap⟩ := hFamily T yOver
  have hcoord (i : Fin 3) :
      degreeEvaluationOver Y 3 0 T i ξ = yOver := by
    apply Over.OverMorphism.ext
    rw [degreeEvaluationOver_left, hmap, ← Category.assoc e.hom,
      hbase, ← Category.assoc, ξ.obj.of.obj.curve.marking_comp_toBase]
    exact Category.id_comp yOver.left
  have hdiag : yOver ≫ diagonal =
      schemePowerLift Y.over 3 (fun i => degreeEvaluationOver Y 3 0 T i ξ) := by
    dsimp only [diagonal]
    rw [schemePowerLift_comp]
    simp only [Category.comp_id, hcoord]
  let evalPoint := fun (a : M₃.X.toSchPseudofunctor.obj ⟨op T.left⟩) =>
    pt (yoneda.obj Yn₃.left) ((ev₃.left.app ⟨op T.left⟩).toFunctor.obj a)
  exact (congrArg evalPoint himage.symm).trans
    ((evaluationProductMorphism_onFamily Y 3 0 T.left T.hom ξ).trans
      (congrArg CommaMorphism.left hdiag.symm))

end HodgeAtoms
