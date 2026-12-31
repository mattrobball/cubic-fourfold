module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
public import HodgeAtoms.Nodes.«def».concept.relatively_ample_invertible_sheaf
public import HodgeAtoms.Nodes.«def».stack_layer.proper_stack_hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison
public import Mathlib.AlgebraicGeometry.IdealSheaf.IrreducibleComponent
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Affine
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Points
public import TauCeti.RingTheory.Node.Basic
public import TauCeti.RingTheory.Node.Branches
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.first_mark_slice_contraction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.first_mark_dm_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.relabeling_data_public.IsCoherentSliceComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.component_is_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeStableMapProperty
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.collisionChartMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.collisionChartMap_2
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.extraMarkFiberDescription
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.nodeChartMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.nodeChartMap_2
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.stableMapPolarizationPullbackIso
public import HodgeAtoms.Nodes.«def».concept.stable_map_polarization.data_leaf1
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import Hironaka.AnalyticSpace.KSpace
public import TauCeti.AlgebraicGeometry.Morphisms.Separated
public import TauCeti.CategoryTheory.Sites.Descent.TwoFiberProduct
public import TauCeti.CategoryTheory.FiberedCategory.CoGrothendieck.Map

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Bicategory
open TauCeti TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.etale_invertible_sheaf_effective_descent (invertibleSheafPseudofunctor)
open MonoidalCategory MonoidalClosed
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- The first-marking stabilization slice transformation and universal contraction on the
complex slice, the Deligne-Mumford realization `q : M_{0,n}(Y, β) ⟶ M_{0,n-1}(Y, β)`
identified with the universal curve over `M_{0,n-1}(Y, β)`, and the compatible universal
stabilization contraction `ρ : C' ⟶ C` with the geometric fiber description. This is
`actualStabilization` without the descended diagonal family, its polarization
comparisons, and their coherence laws. -/
@[blueprint "actual_stabilization_core"]
theorem actualStabilizationCore
    (Y : SmoothProjectiveComplexVariety)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (n : ℕ) (hn : 1 ≤ n) (hβn : β ≠ 0 ∨ 4 ≤ n) :
    letI := degreeStableMapProperty_isClosed Y n β
    letI := degreeStableMapProperty_isClosed Y (n - 1) β
    let B := Over (Spec (.of ℂ))
    let Mn := (degreeStableMapProperty Y n β).fullsubcategory
    let Mn1 := (degreeStableMapProperty Y (n - 1) β).fullsubcategory
    let MnLift := Mn.comp catULift.{1}
    let hFG := HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n β
    let hHG := HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y (n - 1) β
    let hFS := HilbertGraph.homologicalDegreeComponent_isStack.{0} Y n β
    let hHS := HilbertGraph.homologicalDegreeComponent_isStack.{0} Y (n - 1) β
    let DMn := StackOver.ofSlice Mn hFG hFS
    let DMn1 := StackOver.ofSlice Mn1 hHG hHS
    let Un := (universalCurveEvaluationsAndForgetting Y n β).1
    let Un1 := (universalCurveEvaluationsAndForgetting Y (n - 1) β).1
    let Fn := (universalCurveEvaluationsAndForgetting Y n β).2.1
    let Fn1 := (universalCurveEvaluationsAndForgetting Y (n - 1) β).2.1
    let σn := (universalCurveEvaluationsAndForgetting Y n β).2.2.1
    let σn1 := (universalCurveEvaluationsAndForgetting Y (n - 1) β).2.2.1
    ∃ (qSlice : Mn ⟶ Mn1)
        (q : StackOver.Hom DMn DMn1)
        (e : MnLift ⟶ Un1.1)
        (ρ : Un.1 ⟶ Un1.1)
        (θe : e ≫ Un1.2 ≅ liftStrongTrans.{1} qSlice)
        (θρ : ρ ≫ Un1.2 ≅ Un.2 ≫ liftStrongTrans.{1} qSlice)
        (rContraction : ∀ (S : B) (η : Mn.obj ⟨op S⟩),
          η.obj.of.obj.curve.total ⟶
            ((qSlice.app ⟨op S⟩).toFunctor.obj η).obj.of.obj.curve.total),
      -- Total-category comparison with the slice transformation, over identity maps on bases.
      (∃ (totalComparison :
            Pseudofunctor.CoGrothendieck.map q.left ⋙
                sliceExtensionTotalComparison Mn1 ≅
              sliceExtensionTotalComparison Mn ⋙
                Pseudofunctor.CoGrothendieck.map qSlice),
        (∀ x,
          (Pseudofunctor.CoGrothendieck.forget Mn1).IsHomLift
            (𝟙 ((sliceExtensionTotalComparison Mn).obj x).base)
            (totalComparison.hom.app x)) ∧
        IsCoherentSliceComparison rfl rfl qSlice q.left) ∧
      -- Identification of `q` with the universal curve over `M_{0,n-1}(Y, β)`,
      -- with `e` sending each family to its stabilization and contracted first section.
      (∀ S : B, (e.app ⟨op S⟩).toFunctor.IsEquivalence) ∧
      Nonempty (e ≅ σn (Fin.cast (by omega) (0 : Fin (n - 1 + 1))) ≫ ρ) ∧
      (∀ i : Fin (n - 1),
        Nonempty (σn (Fin.cast (by omega) i.succ) ≫ ρ ≅ liftStrongTrans.{1} qSlice ≫ σn1 i)) ∧
      (∀ (S : B) (η : Mn.obj ⟨op S⟩),
        let y := (e.app ⟨op S⟩).toFunctor.obj η
        let secY : S.left ⟶ y.fst.obj.of.obj.curve.total :=
          yoneda.preimage (y.snd.val.section_.hom ≫ y.iso.inv.hom.iso.hom.1.left.hom)
        let θeCurve : y.fst.obj.of.obj.curve.total ⟶
            ((qSlice.app ⟨op S⟩).toFunctor.obj η).obj.of.obj.curve.total :=
          ((θe.hom.as.app ⟨op S⟩).toNatTrans.app η).down.hom.iso.hom.hom.curve.hom
        secY ≫ θeCurve =
          η.obj.of.obj.curve.marking (Fin.cast (by omega) (0 : Fin (n - 1 + 1))) ≫
            rContraction S η) ∧
      -- Universal stabilization contraction `ρ : C' ⟶ C` over `q` with `f' = f ∘ ρ`,
      -- whose component on every `T`-point is `rContraction`.
      Nonempty (ρ ≫ Fn1 ≅ Fn) ∧
      (∀ (T : B) (x : Un.1.obj ⟨op T⟩),
        let y := (ρ.app ⟨op T⟩).toFunctor.obj x
        let secX : T.left ⟶ x.fst.obj.of.obj.curve.total :=
          yoneda.preimage (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom)
        let secY : T.left ⟶ y.fst.obj.of.obj.curve.total :=
          yoneda.preimage (y.snd.val.section_.hom ≫ y.iso.inv.hom.iso.hom.1.left.hom)
        let θρCurve : y.fst.obj.of.obj.curve.total ⟶
            ((qSlice.app ⟨op T⟩).toFunctor.obj x.fst).obj.of.obj.curve.total :=
          ((θρ.hom.as.app ⟨op T⟩).toNatTrans.app x).down.hom.iso.hom.hom.curve.hom
        secY ≫ θρCurve = secX ≫ rContraction T x.fst) ∧
      -- Properties of `q`: proper, flat, finitely presented, relative dimension 1, base change.
      IsProperStack q.left ∧
      IsRepresentableWith (HoldsViaSome @Flat) q.left ∧
      IsFlatMorphismDMStacks q.left ∧
      IsRepresentableWith (HoldsViaSome @LocallyOfFinitePresentation) q.left ∧
      IsPureRelativeDimensionDMStacks q.left 1 ∧
      -- Geometric fibers of the universal stabilization contraction `rContraction` (component of `ρ`).
      (∀ (S : B) (η : Mn.obj ⟨op S⟩),
        let ξ := (qSlice.app ⟨op S⟩).toFunctor.obj η
        let F := η.obj.of.obj
        let G := ξ.obj.of.obj
        let r := rContraction S η
        ∃ (hbase : r ≫ G.curve.toBase = F.curve.toBase),
          r ≫ G.map = F.map ∧
          (∀ i : Fin (n - 1),
            F.curve.marking (Fin.cast (by omega) i.succ) ≫ r = G.curve.marking i) ∧
          extraMarkFiberDescription hn F G (Iso.refl _) r hbase
            (F.curve.marking (Fin.cast (by omega) (0 : Fin (n - 1 + 1))) ≫ r)
            (by rw [Category.assoc, hbase, F.curve.marking_comp_toBase])) := by
  intro B Mn Mn1 MnLift hFG hHG hFS hHS DMn DMn1 Un Un1 Fn Fn1 σn σn1
  obtain ⟨qSlice, e, ρ, θe, θρ, rContraction, hEquiv, hFirst, hRemaining,
    hSection, hEvaluation, hCurveSections, hFibers⟩ :=
    firstMarkSliceContraction Y β n hn hβn
  obtain ⟨q, hTotalComparison, hTotalOver, hSliceCoh, hProper, hRepFlat, hFlat, hRepLfp, hDim⟩ :=
    firstMarkDMComparison Y β n qSlice e θe hEquiv
  with_reducible refine ⟨qSlice, q, e, ρ, θe, θρ, rContraction,
    ⟨hTotalComparison, ⟨hTotalOver, hSliceCoh⟩⟩,
    hEquiv, hFirst, hRemaining,
    hSection, hEvaluation, hCurveSections, hProper, hRepFlat, hFlat, hRepLfp, hDim, hFibers⟩

end HodgeAtoms.Stack
