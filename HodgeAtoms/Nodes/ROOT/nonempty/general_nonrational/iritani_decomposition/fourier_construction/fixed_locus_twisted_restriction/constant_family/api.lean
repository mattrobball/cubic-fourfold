module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.constant_stage.api
public import HodgeAtoms.Nodes.change.stable_map_fixed_evaluation_preimage
import all HodgeAtoms.Nodes.change.stable_map_fixed_evaluation_preimage
import HodgeAtoms.Nodes.change.stable_map_slice_marked_evaluation
import HodgeAtoms.Nodes.Concepts.torus_fixed_colimit_noetherian_chart.chart_descent
import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_forgetful_maps.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus.of_slice_helpers
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
import HodgeAtoms.Nodes.Concepts.is_geometric_stable_map_borel_stage.degree_zero_three_point_equiv.api

public section
open AlgebraicGeometry CategoryTheory Opposite HodgeAtoms.Stack TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
attribute [local instance] CategoryTheory.uliftCategory
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- Every fixed family has a lift through the actual reparametrized evaluation. -/
theorem bigJFixed_constant_family (Y : SmoothProjectiveComplexVariety)
    (hT : IsSplitTorusOver T) [ModObj (T).X Y.over]
    (U : Over S) (y : U ⟶ Y.over)
    (hy : ∀ (L : Over S) (r : L ⟶ U) (g : L ⟶ (T).X), g • (r ≫ y) = r ≫ y) :
    let X := stableMapEquivariantChowStack Y T hT 3 0 (𝟙 T)
    letI := (torusReparametrizations_isFiltered hT).1
    ∀ R : ReparametrizedHomotopyFixedData X.stack X.action,
      ∃ z : R.stackOver.X.toSchPseudofunctor.obj ⟨op U.left⟩,
        HEq (((R.toOriginalOver.left.vcomp
          (stableMapMarkedEvaluationOver Y T hT 3 0 (𝟙 T) 0).left).app ⟨op U.left⟩).toFunctor.obj z)
          (ULift.up (Discrete.mk y.left) : ULift.{1} (Discrete (U.left ⟶ Y.scheme))) := by
  intro X
  let _ := (torusReparametrizations_isFiltered hT).1
  let _ := degreeStableMapProperty_isClosed Y 3 0
  intro R
  let i := TorusReparametrizations.ofIsogeny (𝟙 T) hT (TauCeti.GroupScheme.isIsogeny_id T)
  obtain ⟨w,hw⟩ := bigJFixed_constant_stage Y hT U y hy R.stages i
  let W := R.stages.diagram.obj ⟨i⟩
  let f := (R.stages.forget.leg i).hom
  let x := (f.app ⟨op U⟩).toFunctor.obj w
  let a := SliceExtension.mk (F := W.val) U.hom w
  let b := SliceExtension.mk (F := X.stack.val) U.hom x
  obtain ⟨cmp,hcmp⟩ := StackOver.ofSliceMap_comparison W.property.1 X.stack.property.1
    W.property.2 X.stack.property.2 f
  have hstage : Nonempty
      ((((R.stages.stageToOriginalOver i).left.app ⟨op U.left⟩).toFunctor.obj a) ≅ b) := by
    rw [R.stages.stageToOriginalOver_eq i]
    exact ofSlice_iso_fiber_of_total_eq W.property.1 X.stack.property.1
      W.property.2 X.stack.property.2 f
      (StackOver.ofSliceMap W.property.1 X.stack.property.1 W.property.2 X.stack.property.2 f)
      cmp hcmp a U.hom x rfl
  obtain ⟨hs⟩ := hstage
  obtain ⟨cell⟩ := R.stageEvaluationIso i
  let z := ((R.stageToColimitOver i).left.app ⟨op U.left⟩).toFunctor.obj a
  refine ⟨z,?_⟩
  let E := ((stableMapMarkedEvaluationOver Y T hT 3 0 (𝟙 T) 0).left.app ⟨op U.left⟩).toFunctor
  let e : X.stack.val ⟶ Pseudofunctor.ofPresheaf.{1} (yoneda.obj Y.over) :=
    stableMapSliceMarkedEvaluation Y 3 0 0
  have h₁ : E.obj (((R.toOriginalOver.left.app ⟨op U.left⟩).toFunctor.obj z)) = E.obj b := by
    have thin {p q : ULift.{1} (Discrete (U.left ⟶ Y.scheme))} (g : p ⟶ q) : p = q := IsDiscrete.eq_of_hom g
    apply thin
    exact E.map ((cell.hom.as.app ⟨op U.left⟩).toNatTrans.app a ≫ hs.hom)
  have h₂ : E.obj b = (ULift.up (Discrete.mk y.left) : ULift.{1} (Discrete (U.left ⟶ Y.scheme))) := by
    refine (eq_of_heq ((sliceStackMapToScheme (X := X.stack) e).property U x)).trans ?_
    apply ULift.ext
    apply Discrete.ext
    exact congrArg Over.Hom.left ((stableMapSliceMarkedEvaluation_obj Y 3 0 0 U x).trans hw)
  exact heq_of_eq (h₁.trans h₂)

end HodgeAtoms
