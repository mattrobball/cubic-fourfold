module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.relabeling_data
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.relabeling_data_public.IsCoherentSliceComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.evaluation_perm_public.schemePowerPerm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.evaluation_perm_public.schemePowerPerm.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator_public.evaluationProductMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeForgetfulMorphism_realization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_slice

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Bicategory
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

universe u w w' v₁ u₁

namespace HodgeAtoms



end HodgeAtoms

namespace HodgeAtoms.Stack


/-- A coherent slice comparison between slice extensions gives, on each test object, the fibre
isomorphism between the two composites. -/
theorem IsCoherentSliceComparison.nonempty_sliceAppIso
    {C : Type u₁} [Category.{v₁} C] {B : C}
    {F G : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{w, w'}}
    (qSlice : F ⟶ G) (qLeft : sliceExtension F ⟶ sliceExtension G)
    (h : IsCoherentSliceComparison rfl rfl qSlice qLeft) (R : C) (g : R ⟶ B) :
    Nonempty (inclFibre (F := F) R g ⋙ (qLeft.app ⟨op R⟩).toFunctor ≅
      (qSlice.app ⟨op (Over.mk g)⟩).toFunctor ⋙ inclFibre (F := G) R g) := by
  obtain ⟨q, _⟩ := h
  exact ⟨q R g⟩


/-- Relabelling and then jointly evaluating equals jointly evaluating and then permuting the
coordinates of `Yⁿ`. -/
theorem markingRelabel_evaluationProduct
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (σ : Equiv.Perm (Fin n)) :
    letI := degreeStableMapProperty_isClosed Y n β
    let P : StackOver (Spec (.of ℂ)) :=
      ⟨schemeStack (schemePower Y.over n).left, schemeStackMap (schemePower Y.over n).hom⟩
    let M := stableMapDMRealization Y n β
    let ev : StackOver.Hom M P := evaluationProductMorphism Y n β
    ∀ (hReindexClosed : ∀ (S : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ)
        (η : (markedMapSlicePseudofunctor Y.structureMap n).obj S),
        (degreeStableMapProperty Y n β).prop S η →
          (degreeStableMapProperty Y n β).prop S
            ⟨⟨η.of.obj.reindex σ.toEmbedding, η.of.property⟩⟩)
      (rSlice : (degreeStableMapProperty Y n β).fullsubcategory ⟶
        (degreeStableMapProperty Y n β).fullsubcategory)
      (_ : ∀ S : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ,
        (rSlice.app S).toFunctor =
          markedMapReindexSliceApp Y.structureMap n (degreeStableMapProperty Y n β)
            σ hReindexClosed S)
      (r : StackOver.Hom M M)
      (_ : IsCoherentSliceComparison
        (degreeForgetfulMorphism_realization Y n β)
        (degreeForgetfulMorphism_realization Y n β) rSlice r.left),
      ∃ perm : StackOver.Hom P P, perm.left = schemeStackMap (schemePowerPerm Y.over n σ).left ∧
        (show M.toOver ⟶ P.toOver from r ≫ ev) = (show M.toOver ⟶ P.toOver from ev ≫ perm) := by
  intro P M ev hReindexClosed rSlice hApp r hCoh
  let _ := degreeStableMapProperty_isClosed Y n β
  let p := schemePowerPerm Y.over n σ
  let perm : StackOver.Hom P P := Over.homMk (schemeStackMap p.left) (by
    change (schemeStackMap p.left).vcomp (schemeStackMap (schemePower Y.over n).hom) =
      schemeStackMap (schemePower Y.over n).hom
    rw [← schemeStackMap_comp_eq, Over.w p])
  refine ⟨perm, rfl, ?_⟩
  apply Over.OverMorphism.ext
  apply strongTrans_eq_of_pt
  intro R x
  let F := (degreeStableMapProperty Y n β).fullsubcategory
  change (totalProj F).Fiber R at x
  rcases x with ⟨⟨T, η⟩, hT⟩
  change T.left = R at hT
  subst R
  rcases T with ⟨L, ⟨⟨⟩⟩, s⟩
  let η' := (rSlice.app ⟨op (Over.mk s)⟩).toFunctor.obj η
  have qIso := (IsCoherentSliceComparison.nonempty_sliceAppIso rSlice r.left hCoh L s).some.app η
  have hEv := hom_eq (yoneda.obj (schemePower Y.over n).left)
    ((ev.left.app ⟨op L⟩).toFunctor.map qIso.hom)
  have hLift :
      (schemePowerLift Y.over n
        (fun i => degreeEvaluationOver Y n β (Over.mk s) i η')).left =
      (schemePowerLift Y.over n
        (fun i => degreeEvaluationOver Y n β (Over.mk s) i η)).left ≫ p.left :=
    congrArg CommaMorphism.left
      (schemePowerLift_relabel Y n β σ hReindexClosed rSlice hApp (Over.mk s) η)
  have comparison :=
    hEv.trans ((evaluationProductMorphism_onFamily Y n β L s η').trans hLift)
  exact comparison.trans (congrArg (· ≫ p.left)
    (evaluationProductMorphism_onFamily Y n β L s η).symm)

end HodgeAtoms.Stack
