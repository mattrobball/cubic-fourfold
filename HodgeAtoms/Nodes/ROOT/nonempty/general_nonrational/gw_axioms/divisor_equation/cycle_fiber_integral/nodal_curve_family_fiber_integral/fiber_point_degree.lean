module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_to_complex_homology
public import HodgeAtoms.Nodes.«def».chow.flat_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.marked_map_degree_locus
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import TauCeti.AlgebraicGeometry.Morphisms.Syntomic.PureRelativeDimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.mixedKroneckerPairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_slice
public import HodgeAtoms.Nodes.«def».chow.closed_subscheme_cycle
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Mathlib.CategoryTheory.Monoidal.Ring
public import Mathlib.RingTheory.GradedAlgebra.TensorProduct
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public import TauCeti.CategoryTheory.EquivalenceRelation
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.Topology.Algebra.Module.ModuleTopology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.homologyComparison
import HodgeAtoms.Nodes.«def».chow.closed_subscheme_cycle_iso
import HodgeAtoms.Nodes.«def».chow.flat_pullback.api
import HodgeAtoms.Nodes.«def».chow.flat_pullback_fundamental_cycle
import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor.api
import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor.is_prestack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.nodal_curve_family_fiber_integral.fiber_point_degree_marked_fibre_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.nodal_curve_family_fiber_integral.fiber_point_degree_normalized
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.nodal_curve_family_fiber_integral.fiber_point_degree_cycle
import HodgeAtoms.Nodes.«def».stack_layer.users.stable_maps.«stability_iff_finite_automorphisms.glue_total_aut»
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.tree_line_bundle_cohomology_structure_h1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.normalization_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.isReduced_of_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.irreducibleSpace_of_smooth_connectedSpace
import StacksFrontier.AlgebraicGeometry.Chow.GysinConstruction.IntegralComponent
import StacksFrontier.AlgebraicGeometry.ComponentDegreeReduction.IrreducibleComponentStalk
import TauCeti.AlgebraicGeometry.Chow.TopDimension
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import Mathlib.AlgebraicGeometry.IdealSheaf.IrreducibleComponent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.incidence_chow_class.restrict_alpha_caps.dehomog
import HodgeAtoms.Nodes.«def».chow.first_chern_cap_section_indep_public.single_mem_cyclesOfDimension
import TauCeti.AlgebraicGeometry.Chow.DivisorClass
import TauCeti.AlgebraicGeometry.Chow.PointCycle
import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.component_bijection
import HodgeAtoms.Nodes.«def».chow.proper_pushforward_public.map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_hodge_riemann
import HodgeAtoms.Nodes.«def».iritani.borel_point_cocharacter_generator.fixed_point_pushforward.kronecker_pushforward

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open AlgebraicTopology AlgebraicTopology.Singular
open scoped TensorProduct DirectSum

namespace HodgeAtoms.Stack

/-- The fibre square for a marked family over a closed `ℂ`-point: the fibre's target map
is the fibre projection to the curve followed by `φ` and `p₁`, the fibre's structure map
is the second pullback projection, and the flat pullback of `[t₀]` is the cycle `[B]₁`
of the fibre curve `B` in the total curve. -/
private theorem fiberPointFibreSquare
    (Y W : Over (Spec (.of ℂ)))
    (p₁ : W ⟶ Y)
    (n : ℕ)
    (T : Over (Spec (.of ℂ)))
    [IsLocallyNoetherian T.left] [LocallyOfFiniteType T.hom]
    (eta : (markedMapSlicePseudofunctor Y.hom n).obj ⟨op T⟩)
    (φ : Over.mk (eta.of.obj.curve.toBase ≫ T.hom) ⟶ W)
    (hφ₁ : φ ≫ p₁ = Over.homMk
      (eta.of.obj.map ≫ pullback.fst Y.hom T.hom) (by
        change (eta.of.obj.map ≫ pullback.fst Y.hom T.hom) ≫ Y.hom =
          eta.of.obj.curve.toBase ≫ T.hom
        rw [Category.assoc, pullback.condition, ← Category.assoc, eta.of.obj.w]))
    (t₀ : Spec (.of ℂ) ⟶ T.left) (ht₀ : t₀ ≫ T.hom = 𝟙 _)
    [eta.of.obj.curve.total.Over (Spec (.of ℂ))]
    [T.left.Over (Spec (.of ℂ))]
    [LocallyOfFiniteType (eta.of.obj.curve.total ↘ Spec (.of ℂ))]
    [LocallyOfFiniteType (T.left ↘ Spec (.of ℂ))]
    [IsLocallyNoetherian eta.of.obj.curve.total]
    [Scheme.Hom.IsOver eta.of.obj.curve.toBase (Spec (.of ℂ))]
    [AlgebraicGeometry.Flat eta.of.obj.curve.toBase]
    [PureRelativeDimension 1 eta.of.obj.curve.toBase]
    [AlgebraicGeometry.IsClosedImmersion t₀] :
    let s : ComplexPoint T := Over.homMk t₀ ht₀
    let ξB := (((markedMapSlicePseudofunctor Y.hom n).map s.op.toLoc).toFunctor.obj eta)
    letI : AlgebraicGeometry.IsClosedImmersion
        (show ξB.of.obj.curve.total ⟶ eta.of.obj.curve.total
          from pullback.fst eta.of.obj.curve.toBase t₀) :=
      inferInstanceAs (AlgebraicGeometry.IsClosedImmersion
        (pullback.fst eta.of.obj.curve.toBase t₀))
    (ξB.of.obj.map ≫
        pullback.fst Y.hom (Over.mk (𝟙 (Spec (.of ℂ)))).hom =
      pullback.fst eta.of.obj.curve.toBase t₀ ≫ φ.left ≫ p₁.left) ∧
    (ξB.of.obj.curve.toBase =
      pullback.snd eta.of.obj.curve.toBase t₀) ∧
    (LinearMap.lTensor ℚ
        (HodgeAtoms.Chow.ChowGroup.flatPullback ℂ eta.of.obj.curve.toBase 1).toIntLinearMap
        ((1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass
          (HodgeAtoms.Chow.closedSubschemeCycle t₀ ((0 : ℕ) : ℤ))) =
      (1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass
        (HodgeAtoms.Chow.closedSubschemeCycle
          (show ξB.of.obj.curve.total ⟶ eta.of.obj.curve.total
            from pullback.fst eta.of.obj.curve.toBase t₀)
          (((0 : ℕ) : ℤ) + ((1 : ℕ) : ℤ)))) := by
  intro s ξB
  let eta' : MarkedMapObject Y.hom T.hom n := eta
  have hφ₁left : φ.left ≫ p₁.left =
      eta.of.obj.map ≫ pullback.fst Y.hom T.hom := by
    show (φ ≫ p₁).left = _
    rw [hφ₁]
    rfl
  have htarget_pull :
      ((markedMapPull Y.hom n s).obj eta').of.obj.map ≫
          pullback.fst Y.hom (Over.mk (𝟙 (Spec (.of ℂ)))).hom =
        pullback.fst eta.of.obj.curve.toBase t₀ ≫ φ.left ≫ p₁.left := by
    rw [MarkedMapPrestack.pull_map_fst s eta']
    show pullback.fst eta.of.obj.curve.toBase s.left ≫ eta.of.obj.map ≫
          pullback.fst Y.hom T.hom =
        pullback.fst eta.of.obj.curve.toBase s.left ≫ φ.left ≫ p₁.left
    rw [← hφ₁left]
  have htarget :
      (((markedMapSlicePseudofunctor Y.hom n).map s.op.toLoc).toFunctor.obj eta).of.obj.map ≫
          pullback.fst Y.hom (Over.mk (𝟙 (Spec (.of ℂ)))).hom =
        pullback.fst eta.of.obj.curve.toBase t₀ ≫ φ.left ≫ p₁.left := htarget_pull
  have hBtoBase_pull :
      ((markedMapPull Y.hom n s).obj eta').of.obj.curve.toBase =
        pullback.snd eta.of.obj.curve.toBase t₀ :=
    PointedPrestableFamily.pullback_toBase _ _
  have hBtoBase :
      (((markedMapSlicePseudofunctor Y.hom n).map s.op.toLoc).toFunctor.obj
          eta).of.obj.curve.toBase = pullback.snd eta.of.obj.curve.toBase t₀ :=
    hBtoBase_pull
  have hheight : ∀ z : Spec (.of ℂ), ∃ m : ℕ, Order.height z = m ∧
      (m : ℤ) ≤ ((0 : ℕ) : ℤ) := by
    intro z
    refine ⟨0, ?_, by simp⟩
    show Order.height z = 0
    rw [Order.height_eq_zero]
    intro b _
    have hbz : b = z := Subsingleton.elim b z
    exact hbz.ge
  have hflatcycle :
      TauCeti.AlgebraicGeometry.Chow.cyclesPullback ℂ eta.of.obj.curve.toBase 1
          (HodgeAtoms.Chow.closedSubschemeCycle t₀ ((0 : ℕ) : ℤ)) =
        HodgeAtoms.Chow.closedSubschemeCycle
          (pullback.fst eta.of.obj.curve.toBase t₀)
          (((0 : ℕ) : ℤ) + ((1 : ℕ) : ℤ)) :=
    HodgeAtoms.Chow.cyclesFlatPullback_closedSubschemeCycle ℂ eta.of.obj.curve.toBase 1
      t₀ hheight
  have hflatpull :
      HodgeAtoms.Chow.ChowGroup.flatPullback ℂ eta.of.obj.curve.toBase 1
          (TauCeti.AlgebraicGeometry.Chow.cycleClass
            (HodgeAtoms.Chow.closedSubschemeCycle t₀ ((0 : ℕ) : ℤ))) =
        TauCeti.AlgebraicGeometry.Chow.cycleClass
          (HodgeAtoms.Chow.closedSubschemeCycle
            (pullback.fst eta.of.obj.curve.toBase t₀)
            (((0 : ℕ) : ℤ) + ((1 : ℕ) : ℤ))) := by
    rw [HodgeAtoms.Chow.ChowGroup.flatPullback_cycleClass, hflatcycle]
  have hflatrat :
      LinearMap.lTensor ℚ
          (HodgeAtoms.Chow.ChowGroup.flatPullback ℂ eta.of.obj.curve.toBase 1).toIntLinearMap
          ((1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass
            (HodgeAtoms.Chow.closedSubschemeCycle t₀ ((0 : ℕ) : ℤ))) =
        (1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass
          (HodgeAtoms.Chow.closedSubschemeCycle
            (pullback.fst eta.of.obj.curve.toBase t₀)
            (((0 : ℕ) : ℤ) + ((1 : ℕ) : ℤ))) := by
    rw [LinearMap.lTensor_tmul]
    congr 1
  letI : AlgebraicGeometry.IsClosedImmersion
      (show (((markedMapSlicePseudofunctor Y.hom n).map s.op.toLoc).toFunctor.obj
          eta).of.obj.curve.total ⟶ eta.of.obj.curve.total
        from pullback.fst eta.of.obj.curve.toBase t₀) :=
    inferInstanceAs (AlgebraicGeometry.IsClosedImmersion
      (pullback.fst eta.of.obj.curve.toBase t₀))
  have hBcycle :
      HodgeAtoms.Chow.closedSubschemeCycle
          (pullback.fst eta.of.obj.curve.toBase t₀)
          (((0 : ℕ) : ℤ) + ((1 : ℕ) : ℤ)) =
        HodgeAtoms.Chow.closedSubschemeCycle
          (show (((markedMapSlicePseudofunctor Y.hom n).map s.op.toLoc).toFunctor.obj
              eta).of.obj.curve.total ⟶ eta.of.obj.curve.total
            from pullback.fst eta.of.obj.curve.toBase t₀)
          (((0 : ℕ) : ℤ) + ((1 : ℕ) : ℤ)) :=
    HodgeAtoms.Chow.closedSubschemeCycle_eq_of_iso _ _ (Iso.refl _) (Category.id_comp _) _
  refine ⟨htarget, hBtoBase, ?_⟩
  rw [hflatrat, hBcycle]

/-- For an n-marked genus-zero prestable family `η` over `T` and a closed `ℂ`-point `t₀`,
the mixed Kronecker pairing of `D` with the pushforward of the cycle class of
`φ₊(π⁺ [t₀])` equals the pairing of `D` with the complex-coefficient image of the fibre
degree of `η_{t₀}`. -/
private theorem fiberPointCyclePairing
    (Y W : Over (Spec (.of ℂ)))
    [AlgebraicGeometry.IsIntegral W.left] [IsLocallyNoetherian W.left] [IsProjective W.hom]
    (p₁ : W ⟶ Y)
    (n : ℕ)
    (T : Over (Spec (.of ℂ)))
    [IsLocallyNoetherian T.left] [IsProjective T.hom]
    (eta : (markedMapSlicePseudofunctor Y.hom n).obj ⟨op T⟩)
    (φ : Over.mk (eta.of.obj.curve.toBase ≫ T.hom) ⟶ W)
    (hφ₁ : φ ≫ p₁ = Over.homMk
      (eta.of.obj.map ≫ pullback.fst Y.hom T.hom) (by
        change (eta.of.obj.map ≫ pullback.fst Y.hom T.hom) ≫ Y.hom =
          eta.of.obj.curve.toBase ≫ T.hom
        rw [Category.assoc, pullback.condition, ← Category.assoc, eta.of.obj.w]))
    (t₀ : Spec (.of ℂ) ⟶ T.left) (ht₀ : t₀ ≫ T.hom = 𝟙 _)
    (hclosed : AlgebraicGeometry.IsClosedImmersion t₀) :
    let TY : TopCat.{0} := TopCat.of (ComplexPoint Y)
    let TW : TopCat.{0} := TopCat.of (ComplexPoint W)
    let p₁Top : TW ⟶ TY := complexAnalytification.map p₁
    let C : Over (Spec (.of ℂ)) := Over.mk (eta.of.obj.curve.toBase ≫ T.hom)
    let π : C ⟶ T := Over.homMk eta.of.obj.curve.toBase rfl
    letI : T.left.Over (Spec (.of ℂ)) := ⟨T.hom⟩
    letI : W.left.Over (Spec (.of ℂ)) := ⟨W.hom⟩
    letI : C.left.Over (Spec (.of ℂ)) := ⟨C.hom⟩
    letI : LocallyOfFiniteType (T.left ↘ Spec (.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType T.hom)
    letI : LocallyOfFiniteType (W.left ↘ Spec (.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType W.hom)
    letI : PrestableFamily π.left := eta.of.obj.curve.prestableFamily
    letI : IsProper π.left := inferInstance
    letI : LocallyOfFiniteType (C.left ↘ Spec (.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType (π.left ≫ T.hom))
    letI : IsLocallyNoetherian C.left := LocallyOfFiniteType.isLocallyNoetherian π.left
    letI : π.left.IsOver (Spec (.of ℂ)) := ⟨rfl⟩
    letI : SyntomicOfRelativeDimension 1 π.left := PrestableFamily.syntomic π.left
    letI : AlgebraicGeometry.Flat π.left := inferInstance
    letI : PureRelativeDimension 1 π.left := inferInstance
    letI : φ.left.IsOver (Spec (.of ℂ)) := ⟨Over.w φ⟩
    letI : IsProper φ.left := by
      have : IsProper (φ.left ≫ W.hom) := by
        rw [Over.w φ]; exact inferInstanceAs (IsProper (π.left ≫ T.hom))
      exact IsProper.of_comp φ.left W.hom
    letI : AlgebraicGeometry.IsClosedImmersion t₀ := hclosed
    let tPt : TensorProduct ℤ ℚ (TauCeti.AlgebraicGeometry.Chow.ChowGroup T.left ((0 : ℕ) : ℤ)) :=
      (1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass
        (HodgeAtoms.Chow.closedSubschemeCycle t₀ ((0 : ℕ) : ℤ))
    let s : ComplexPoint T := Over.homMk t₀ ht₀
    ∀ (D : TY.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2),
      mixedKroneckerPairing ℂ TY 2 D
          (homologyMap ℚ 2 p₁Top
            (projectiveCycleClass W ((0 + 1 : ℕ) : ℤ)
              (LinearMap.lTensor ℚ (HodgeAtoms.Chow.ChowGroup.map ℂ φ.left).toIntLinearMap
                (LinearMap.lTensor ℚ
                  (HodgeAtoms.Chow.ChowGroup.flatPullback ℂ π.left 1).toIntLinearMap tPt)))) =
        (TY.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) ℂ 2 D).hom
          (HodgeAtoms.integralToComplexHomology (ComplexPoint Y) 2
            (HodgeAtoms.IntegralKronecker.homologyComparison TY 2
              (HodgeAtoms.markedMapFibreDegree Y.left Y.hom n
                (((markedMapSlicePseudofunctor Y.hom n).map s.op.toLoc).toFunctor.obj eta)))) := by
  classical
  intros
  rename_i TY TW p₁Top C π tPt s D
  letI : T.left.Over (Spec (.of ℂ)) := ⟨T.hom⟩
  letI : W.left.Over (Spec (.of ℂ)) := ⟨W.hom⟩
  letI : LocallyOfFiniteType (T.left ↘ Spec (.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType T.hom)
  letI : LocallyOfFiniteType (W.left ↘ Spec (.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType W.hom)
  letI : C.left.Over (Spec (.of ℂ)) := ⟨C.hom⟩
  letI : PrestableFamily π.left := eta.of.obj.curve.prestableFamily
  letI : IsProper π.left := inferInstance
  letI : LocallyOfFiniteType (C.left ↘ Spec (.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType (π.left ≫ T.hom))
  letI : IsLocallyNoetherian C.left := LocallyOfFiniteType.isLocallyNoetherian π.left
  letI : π.left.IsOver (Spec (.of ℂ)) := ⟨rfl⟩
  letI : eta.of.obj.curve.total.Over (Spec (.of ℂ)) :=
    ⟨eta.of.obj.curve.toBase ≫ T.hom⟩
  letI : LocallyOfFiniteType (eta.of.obj.curve.total ↘ Spec (.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType (eta.of.obj.curve.toBase ≫ T.hom))
  letI : IsLocallyNoetherian eta.of.obj.curve.total :=
    LocallyOfFiniteType.isLocallyNoetherian eta.of.obj.curve.toBase
  letI : eta.of.obj.curve.toBase.IsOver (Spec (.of ℂ)) := ⟨rfl⟩
  letI : PrestableFamily eta.of.obj.curve.toBase := eta.of.obj.curve.prestableFamily
  letI : IsProper eta.of.obj.curve.toBase := inferInstance
  letI : SyntomicOfRelativeDimension 1 eta.of.obj.curve.toBase :=
    PrestableFamily.syntomic eta.of.obj.curve.toBase
  letI : AlgebraicGeometry.Flat eta.of.obj.curve.toBase := inferInstance
  letI : PureRelativeDimension 1 eta.of.obj.curve.toBase := inferInstance
  letI : φ.left.IsOver (Spec (.of ℂ)) := ⟨Over.w φ⟩
  letI : IsProper φ.left := by
    have : IsProper (φ.left ≫ W.hom) := by
      rw [Over.w φ]
      exact inferInstanceAs (IsProper (eta.of.obj.curve.toBase ≫ T.hom))
    exact IsProper.of_comp φ.left W.hom
  haveI hqcφ : QuasiCompact φ.left := inferInstance
  letI : AlgebraicGeometry.IsClosedImmersion t₀ := hclosed
  let ηB : MarkedMapObject Y.hom (𝟙 (Spec (.of ℂ))) n :=
    ((markedMapSlicePseudofunctor Y.hom n).map s.op.toLoc).toFunctor.obj eta
  let CB : Over (Spec (.of ℂ)) := Over.mk ηB.of.obj.curve.toBase
  let fOver : CB ⟶ Over.mk Y.hom :=
    Over.homMk (ηB.of.obj.map ≫ pullback.fst Y.hom (𝟙 (Spec (.of ℂ)))) (by
      change (ηB.of.obj.map ≫ pullback.fst Y.hom (𝟙 (Spec (.of ℂ)))) ≫ Y.hom =
        ηB.of.obj.curve.toBase
      rw [Category.assoc, pullback.condition, Category.comp_id, ηB.of.obj.w])
  have hfs := fiberPointFibreSquare Y W p₁ n T eta φ hφ₁ t₀ ht₀
  let j : CB.left ⟶ eta.of.obj.curve.total :=
    pullback.fst eta.of.obj.curve.toBase t₀
  let jO : CB ⟶ C :=
    Over.homMk j (by
      change pullback.fst eta.of.obj.curve.toBase t₀ ≫
          (eta.of.obj.curve.toBase ≫ T.hom) = CB.hom
      rw [← Category.assoc, pullback.condition, Category.assoc, ht₀, Category.comp_id]
      exact (show CB.hom = pullback.snd eta.of.obj.curve.toBase t₀ from hfs.2.1).symm)
  let gN : (∐ fun Z : irreducibleComponents CB.left =>
      Spec (CB.left.residueField Z.property.1.genericPoint)) ⟶ CB.left :=
    Limits.Sigma.desc (fun Z => CB.left.fromSpecResidueField Z.property.1.genericPoint)
  let insts := markedMapFibreNodalAndNormalizationComponents ℂ Y.hom n ηB
  let hqc : QuasiCompact gN := insts.2.2.2.2.1
  let hqs : QuasiSeparated gN := insts.2.2.2.2.2.1
  letI : QuasiCompact gN := hqc
  letI : QuasiSeparated gN := hqs
  let N : Scheme := Scheme.Hom.normalization gN
  let ν : N ⟶ CB.left := Scheme.Hom.fromNormalization gN
  let hNoeth : IsNoetherian N := insts.2.2.2.2.2.2.1 hqc hqs
  letI : IsNoetherian N := hNoeth
  let Dc (Z : irreducibleComponents N) : Over (Spec (.of ℂ)) :=
    Over.mk ((N.irreducibleComponentι Z.1 Z.2 ≫ ν) ≫ ηB.of.obj.curve.toBase)
  let iC (Z : irreducibleComponents N) : Dc Z ⟶ CB :=
    Over.homMk (N.irreducibleComponentι Z.1 Z.2 ≫ ν) rfl
  have hZ (Z : irreducibleComponents N) :
      SmoothOfRelativeDimension 1 (Dc Z).hom ∧ IsProjective (Dc Z).hom ∧
        ConnectedSpace (Dc Z).left :=
    insts.2.2.2.2.2.2.2 hqc hqs hNoeth Z
  letI : Finite (irreducibleComponents N) :=
    finite_irreducibleComponents_of_isNoetherian (X := N)
  let ftyInst : Fintype (irreducibleComponents N) := Fintype.ofFinite _
  letI : Fintype (irreducibleComponents N) := ftyInst
  letI : IsProjective CB.hom := insts.1
  letI : AlgebraicGeometry.IsReduced CB.left := insts.2.2.1
  letI : AlgebraicGeometry.IsNoetherian CB.left :=
    AlgebraicGeometry.isNoetherian_of_isProjective CB
  letI : CB.left.Over (Spec (.of ℂ)) := ⟨CB.hom⟩
  letI : TauCeti.AlgebraicGeometry.PrestableFamily CB.hom := by
    change TauCeti.AlgebraicGeometry.PrestableFamily ηB.of.obj.curve.toBase
    exact ηB.of.obj.curve.prestableFamily
  haveI hLFT_CB : AlgebraicGeometry.LocallyOfFiniteType (CB.left ↘ Spec (.of ℂ)) :=
    inferInstanceAs (AlgebraicGeometry.LocallyOfFiniteType CB.hom)
  haveI hSmoothZ : ∀ Z : irreducibleComponents N,
      SmoothOfRelativeDimension 1 (Dc Z).hom := fun Z => (hZ Z).1
  haveI hProjZ : ∀ Z : irreducibleComponents N, IsProjective (Dc Z).hom :=
    fun Z => (hZ Z).2.1
  haveI hConnZ : ∀ Z : irreducibleComponents N, ConnectedSpace (Dc Z).left :=
    fun Z => (hZ Z).2.2
  haveI hSmoothClassZ : ∀ Z : irreducibleComponents N,
      AlgebraicGeometry.Smooth (Dc Z).hom :=
    fun Z => SmoothOfRelativeDimension.smooth 1 (Dc Z).hom
  haveI hRedZ : ∀ Z : irreducibleComponents N,
      AlgebraicGeometry.IsReduced (Dc Z).left :=
    fun Z => isReduced_of_smooth (Dc Z).hom
  haveI hIrrZ : ∀ Z : irreducibleComponents N,
      IrreducibleSpace (Dc Z).left :=
    fun Z => irreducibleSpace_of_smooth_connectedSpace (Dc Z).hom
  haveI hIntZ : ∀ Z : irreducibleComponents N,
      AlgebraicGeometry.IsIntegral (Dc Z).left :=
    fun Z => isIntegral_of_irreducibleSpace_of_isReduced (Dc Z).left
  haveI hLN_Z : ∀ Z : irreducibleComponents N,
      IsLocallyNoetherian (Dc Z).left :=
    fun Z => LocallyOfFiniteType.isLocallyNoetherian (Dc Z).hom
  haveI hLFT_Z : ∀ Z : irreducibleComponents N,
      AlgebraicGeometry.LocallyOfFiniteType ((Dc Z).left ↘ Spec (.of ℂ)) :=
    fun Z => inferInstanceAs (AlgebraicGeometry.LocallyOfFiniteType (Dc Z).hom)
  haveI hNoethZ : ∀ Z : irreducibleComponents N, IsNoetherian (Dc Z).left := by
    intro Z
    haveI : IsProjective (Dc Z).hom := (hZ Z).2.1
    exact AlgebraicGeometry.isNoetherian_of_isProjective (Dc Z)
  haveI hproperP : ∀ Z : irreducibleComponents N,
      IsProper (Over.Hom.left (iC Z ≫ jO ≫ φ)) := by
    intro Z
    haveI : IsProper (Over.Hom.left (iC Z ≫ jO ≫ φ) ≫ W.hom) := by
      rw [Over.w]
      exact inferInstanceAs (IsProper (Dc Z).hom)
    exact IsProper.of_comp (f := Over.Hom.left (iC Z ≫ jO ≫ φ)) (g := W.hom)
  letI : IsFinite ν :=
    normalization_finite_at_generic_residue_field_coproduct ℂ CB.left CB.hom
  have hgenusB : HodgeAtoms.Stack.GenusZero (CB.left ↘ Spec (.of ℂ)) := by
    change HodgeAtoms.Stack.GenusZero ηB.of.obj.curve.toBase
    exact ηB.of.property
  have hH1 : Subsingleton
      (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
        (SheafOfModules.unit CB.left.ringCatSheaf) 1) :=
    HodgeAtoms.genusZeroCurve_structure_sheaf_h1_vanishing hgenusB
  have htopB : topologicalKrullDim CB.left = 1 :=
    (topologicalKrullDim_eq_one_and_equidimensional_of_prestableFamily CB.hom).1
  have hkrullB : Order.krullDim CB.left ≤ (1 : WithBot ℕ∞) := by
    rw [← Scheme.topologicalKrullDim_eq_orderKrullDim, htopB]
  haveI hjclosed : AlgebraicGeometry.IsClosedImmersion j :=
    inferInstanceAs (AlgebraicGeometry.IsClosedImmersion
      (pullback.fst eta.of.obj.curve.toBase t₀))
  have hflat : LinearMap.lTensor ℚ
        (HodgeAtoms.Chow.ChowGroup.flatPullback ℂ eta.of.obj.curve.toBase 1).toIntLinearMap tPt =
      (1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass
        (HodgeAtoms.Chow.closedSubschemeCycle j (1 : ℤ)) := by
    change LinearMap.lTensor ℚ
        (HodgeAtoms.Chow.ChowGroup.flatPullback ℂ eta.of.obj.curve.toBase 1).toIntLinearMap
        ((1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass
          (HodgeAtoms.Chow.closedSubschemeCycle t₀ ((0 : ℕ) : ℤ))) =
      (1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass
        (HodgeAtoms.Chow.closedSubschemeCycle j (1 : ℤ))
    rw [LinearMap.lTensor_tmul]
    simpa [j] using hfs.2.2
  have hdeg := HodgeAtoms.Stack.fiberPointCyclePairing_markedMapFibreDegree Y n T eta t₀ ht₀
  have hmapZ : ∀ Z : irreducibleComponents N, iC Z ≫ fOver = iC Z ≫ jO ≫ φ ≫ p₁ := by
    intro Z
    apply Over.OverMorphism.ext
    have h1 : ηB.of.obj.map ≫ pullback.fst Y.hom (𝟙 (Spec (.of ℂ))) =
        pullback.fst eta.of.obj.curve.toBase t₀ ≫ φ.left ≫ p₁.left := hfs.1
    have h2 := congrArg (fun m => (N.irreducibleComponentι Z.1 Z.2 ≫ ν) ≫ m) h1
    change (N.irreducibleComponentι Z.1 Z.2 ≫ ν) ≫
        (ηB.of.obj.map ≫ pullback.fst Y.hom (𝟙 (Spec (.of ℂ)))) =
      (N.irreducibleComponentι Z.1 Z.2 ≫ ν) ≫
        (pullback.fst eta.of.obj.curve.toBase t₀ ≫ φ.left ≫ p₁.left)
    exact h2
  have hQC_map : ∀ Z : irreducibleComponents N, QuasiCompact ((iC Z ≫ jO).left) :=
    fun Z => inferInstance
  have hcycle :
      HodgeAtoms.Chow.closedSubschemeCycle j (1 : ℤ) =
        ∑ Z : irreducibleComponents N,
          TauCeti.AlgebraicGeometry.Chow.cyclesMap ℂ
            ((iC Z ≫ jO).left)
            (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (Dc Z).left) (1 : ℤ)) := by
    have h := HodgeAtoms.Stack.normalizationComponents_cycle
      (B := CB) (C := C) (hH1 := hH1) (hkrullB := hkrullB)
      (j := j) (g := gN) (hg := rfl) (hqc := hqc) (hqs := hqs) (hNoeth := hNoeth)
      (hFintypeN := show Fintype (irreducibleComponents (Scheme.Hom.normalization gN)) from ftyInst)
      (hZ := hZ) (hLNc := hLN_Z) (hLFTc := hLFT_Z)
      (fZ := fun Z => iC Z ≫ jO) (hQCf := hQC_map) (hfZ := fun Z => rfl)
    simpa [N, C, Dc] using h
  have hpushZ (Z : irreducibleComponents N) :
      TauCeti.AlgebraicGeometry.Chow.cyclesMap ℂ
          ((iC Z ≫ jO ≫ φ).left)
          (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (Dc Z).left) (1 : ℤ)) =
        TauCeti.AlgebraicGeometry.Chow.cyclesMap ℂ φ.left
          (TauCeti.AlgebraicGeometry.Chow.cyclesMap ℂ ((iC Z ≫ jO).left)
            (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (Dc Z).left) (1 : ℤ))) := by
    let α := HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (Dc Z).left) (1 : ℤ)
    have h1 := congrArg (fun m => m α)
      (TauCeti.AlgebraicGeometry.Chow.cyclesMap_comp ℂ
        (iC Z).left (jO ≫ φ).left (n := (1 : ℤ)))
    have h2 := congrArg (fun m => m (TauCeti.AlgebraicGeometry.Chow.cyclesMap ℂ
        (iC Z).left α))
      (TauCeti.AlgebraicGeometry.Chow.cyclesMap_comp ℂ
        jO.left φ.left (n := (1 : ℤ)))
    have h3 := congrArg (fun m => m α)
      (TauCeti.AlgebraicGeometry.Chow.cyclesMap_comp ℂ
        (iC Z).left jO.left (n := (1 : ℤ)))
    exact h1.trans (h2.trans (congrArg (TauCeti.AlgebraicGeometry.Chow.cyclesMap ℂ φ.left)
      h3.symm))
  have harg :
      LinearMap.lTensor ℚ (HodgeAtoms.Chow.ChowGroup.map ℂ φ.left).toIntLinearMap
        (LinearMap.lTensor ℚ (HodgeAtoms.Chow.ChowGroup.flatPullback ℂ π.left 1).toIntLinearMap tPt) =
      ∑ Z : irreducibleComponents N,
        (1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass
          (TauCeti.AlgebraicGeometry.Chow.cyclesMap ℂ
            ((iC Z ≫ jO ≫ φ).left)
            (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (Dc Z).left) (1 : ℤ))) := by
    rw [show HodgeAtoms.Chow.ChowGroup.flatPullback ℂ π.left 1 =
        HodgeAtoms.Chow.ChowGroup.flatPullback ℂ eta.of.obj.curve.toBase 1 from rfl]
    rw [hflat, LinearMap.lTensor_tmul]
    change (1 : ℚ) ⊗ₜ[ℤ] HodgeAtoms.Chow.ChowGroup.map ℂ φ.left
        (TauCeti.AlgebraicGeometry.Chow.cycleClass
          (HodgeAtoms.Chow.closedSubschemeCycle j (1 : ℤ))) = _
    rw [HodgeAtoms.Chow.ChowGroup.map_cycleClass, hcycle]
    simp only [map_sum, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun Z _ => ?_
    rw [hpushZ Z]
  have hhomcomp : ∀ {A B Cc : TopCat.{0}} (f : A ⟶ B) (g : B ⟶ Cc)
      (x : Homology ℚ A 2),
      homologyMap ℚ 2 (f ≫ g) x =
        homologyMap ℚ 2 g (homologyMap ℚ 2 f x) := by
    intro A B Cc f g x
    have h := AlgebraicTopology.Singular.homologyMap_comp ℚ 2 f g
    exact (congrArg (fun m => m x) h)
  have hRHS_expand :
      (TY.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) ℂ 2 D).hom
        (HodgeAtoms.integralToComplexHomology (ComplexPoint Y) 2
          (HodgeAtoms.IntegralKronecker.homologyComparison TY 2
            (HodgeAtoms.markedMapFibreDegree Y.left Y.hom n ηB))) =
      ∑ Z : irreducibleComponents N,
        (TY.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) ℂ 2 D).hom
          (HodgeAtoms.integralToComplexHomology (ComplexPoint Y) 2
            (homologyMap ℤ 2 (complexAnalytification.map (iC Z ≫ fOver))
              (Classical.choose (@integral_complex_fundamental_class 1 (Dc Z)
                (hZ Z).1 (hZ Z).2.1 (hZ Z).2.2)))) := by
    rw [hdeg, finsum_eq_sum_of_fintype]
    let K := (TY.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) ℂ 2 D).hom
    let I := HodgeAtoms.integralToComplexHomology (ComplexPoint Y) 2
    let F : irreducibleComponents N → Homology ℤ (TopCat.of (ComplexPoint Y)) 2 :=
      fun Z => homologyMap ℤ 2 (complexAnalytification.map (iC Z ≫ fOver))
        (Classical.choose (@integral_complex_fundamental_class 1 (Dc Z)
          (hZ Z).1 (hZ Z).2.1 (hZ Z).2.2))
    change K (I (∑ Z, F Z)) = ∑ Z, K (I (F Z))
    exact (congrArg K (map_sum I F Finset.univ)).trans
      (map_sum K (fun Z => I (F Z)) Finset.univ)
  have hpairZ : ∀ Z : irreducibleComponents N,
      mixedKroneckerPairing ℂ TY 2 D
        (homologyMap ℚ 2 (complexAnalytification.map (iC Z ≫ jO ≫ φ ≫ p₁))
          (@HodgeAtoms.rationalFundamentalClass 1 (Dc Z)
            (hZ Z).1 (hZ Z).2.1 (hZ Z).2.2)) =
      (TY.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) ℂ 2 D).hom
        (HodgeAtoms.integralToComplexHomology (ComplexPoint Y) 2
          (homologyMap ℤ 2 (complexAnalytification.map (iC Z ≫ fOver))
            (Classical.choose (@integral_complex_fundamental_class 1 (Dc Z)
              (hZ Z).1 (hZ Z).2.1 (hZ Z).2.2)))) := by
    intro Z
    set c₀ := Classical.choose
      (@integral_complex_fundamental_class 1 (Dc Z) (hZ Z).1 (hZ Z).2.1 (hZ Z).2.2)
      with hc₀def
    have hc₀ := (Classical.choose_spec
      (@integral_complex_fundamental_class 1 (Dc Z) (hZ Z).1 (hZ Z).2.1
        (hZ Z).2.2)).1
    set g : TopCat.of (ComplexPoint (Dc Z)) ⟶ TY :=
      complexAnalytification.map (iC Z ≫ jO ≫ φ ≫ p₁) with hgdef
    have hpair : mixedKroneckerPairing ℂ TY 2 D
          (homologyMap ℚ 2 (complexAnalytification.map (iC Z ≫ jO ≫ φ ≫ p₁))
            (@HodgeAtoms.rationalFundamentalClass 1 (Dc Z)
              (hZ Z).1 (hZ Z).2.1 (hZ Z).2.2)) =
        mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint (Dc Z))) 2
          (TopCat.singularCohomologyMap g 2 D)
          (@HodgeAtoms.rationalFundamentalClass 1 (Dc Z)
            (hZ Z).1 (hZ Z).2.1 (hZ Z).2.2) :=
      (mixedKroneckerPairing_naturality ℂ g 2 D
        (@HodgeAtoms.rationalFundamentalClass 1 (Dc Z)
          (hZ Z).1 (hZ Z).2.1 (hZ Z).2.2)).symm
    rw [hpair, hmapZ Z]
    exact Eq.trans
      (HodgeAtoms.mixedKroneckerPairing_rationalFundamentalClass_eq_of_intFundamentalClass
        1 (Dc Z) c₀ hc₀ (TopCat.singularCohomologyMap g 2 D))
      (HodgeAtoms.singularKronecker_integralToComplexHomology_naturality g D c₀)
  have hLHS_expand :
      mixedKroneckerPairing ℂ TY 2 D
        (homologyMap ℚ 2 p₁Top
          (HodgeAtoms.projectiveCycleClass W ((0 + 1 : ℕ) : ℤ)
            (LinearMap.lTensor ℚ (HodgeAtoms.Chow.ChowGroup.map ℂ φ.left).toIntLinearMap
              (LinearMap.lTensor ℚ
                (HodgeAtoms.Chow.ChowGroup.flatPullback ℂ π.left 1).toIntLinearMap tPt)))) =
      ∑ Z : irreducibleComponents N,
        mixedKroneckerPairing ℂ TY 2 D
          (homologyMap ℚ 2 (complexAnalytification.map (iC Z ≫ jO ≫ φ ≫ p₁))
            (@HodgeAtoms.rationalFundamentalClass 1 (Dc Z)
              (hZ Z).1 (hZ Z).2.1 (hZ Z).2.2)) := by
    rw [harg]
    have h1 : HodgeAtoms.projectiveCycleClass W ((0 + 1 : ℕ) : ℤ)
        (∑ Z : irreducibleComponents N,
          (1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass
            (TauCeti.AlgebraicGeometry.Chow.cyclesMap ℂ
              ((iC Z ≫ jO ≫ φ).left)
              (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (Dc Z).left) (1 : ℤ)))) =
        ∑ Z : irreducibleComponents N,
          HodgeAtoms.projectiveCycleClass W ((0 + 1 : ℕ) : ℤ)
            ((1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass
              (TauCeti.AlgebraicGeometry.Chow.cyclesMap ℂ
                ((iC Z ≫ jO ≫ φ).left)
                (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (Dc Z).left) (1 : ℤ)))) := by
      exact map_sum _ _ _
    rw [h1]
    have h2 : homologyMap ℚ 2 p₁Top
        (∑ Z : irreducibleComponents N,
          HodgeAtoms.projectiveCycleClass W ((0 + 1 : ℕ) : ℤ)
            ((1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass
              (TauCeti.AlgebraicGeometry.Chow.cyclesMap ℂ
                ((iC Z ≫ jO ≫ φ).left)
                (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (Dc Z).left) (1 : ℤ))))) =
        ∑ Z : irreducibleComponents N,
          homologyMap ℚ 2 p₁Top
            (HodgeAtoms.projectiveCycleClass W ((0 + 1 : ℕ) : ℤ)
              ((1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass
                (TauCeti.AlgebraicGeometry.Chow.cyclesMap ℂ
                  ((iC Z ≫ jO ≫ φ).left)
                  (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (Dc Z).left) (1 : ℤ))))) := by
      exact map_sum _ _ _
    rw [h2]
    have h3 : mixedKroneckerPairing ℂ TY 2 D
        (∑ Z : irreducibleComponents N,
          homologyMap ℚ 2 p₁Top
            (HodgeAtoms.projectiveCycleClass W ((0 + 1 : ℕ) : ℤ)
              ((1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass
                (TauCeti.AlgebraicGeometry.Chow.cyclesMap ℂ
                  ((iC Z ≫ jO ≫ φ).left)
                  (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (Dc Z).left) (1 : ℤ)))))) =
        ∑ Z : irreducibleComponents N,
          mixedKroneckerPairing ℂ TY 2 D
            (homologyMap ℚ 2 p₁Top
              (HodgeAtoms.projectiveCycleClass W ((0 + 1 : ℕ) : ℤ)
                ((1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass
                  (TauCeti.AlgebraicGeometry.Chow.cyclesMap ℂ
                    ((iC Z ≫ jO ≫ φ).left)
                    (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (Dc Z).left) (1 : ℤ)))))) := by
      exact map_sum _ _ _
    rw [h3]
    refine Finset.sum_congr rfl fun Z _ => ?_
    have hmap_cycle : (HodgeAtoms.Chow.ChowGroup.map ℂ (iC Z ≫ jO ≫ φ).left).toIntLinearMap
        (TauCeti.AlgebraicGeometry.Chow.cycleClass
          (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (Dc Z).left) (1 : ℤ))) =
        TauCeti.AlgebraicGeometry.Chow.cycleClass
          (TauCeti.AlgebraicGeometry.Chow.cyclesMap ℂ ((iC Z ≫ jO ≫ φ).left)
            (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (Dc Z).left) (1 : ℤ))) := by
      change HodgeAtoms.Chow.ChowGroup.map ℂ (iC Z ≫ jO ≫ φ).left
        (TauCeti.AlgebraicGeometry.Chow.cycleClass
          (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (Dc Z).left) (1 : ℤ))) = _
      rw [HodgeAtoms.Chow.ChowGroup.map_cycleClass]
    have hprojZ := HodgeAtoms.projectiveCycleClass_proper_pushforward (Dc Z) W
      (iC Z ≫ jO ≫ φ) 1
      ((1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass
        (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (Dc Z).left) (1 : ℤ)))
    rw [TensorProduct.map_tmul, LinearMap.id_apply, hmap_cycle] at hprojZ
    have hs := HodgeAtoms.Stack.projectiveCycleClass_closedSubschemeCycle_of_smooth
      (Z := Dc Z)
    have h2 : homologyMap ℚ (2 * 1) (complexAnalytification.map (iC Z ≫ jO ≫ φ))
          (HodgeAtoms.projectiveCycleClass (Dc Z) ((1 : ℕ) : ℤ)
            ((1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass
              (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (Dc Z).left) (1 : ℤ)))) =
        homologyMap ℚ 2 (complexAnalytification.map (iC Z ≫ jO ≫ φ))
          (HodgeAtoms.rationalFundamentalClass 1 (Dc Z)) :=
      congrArg (fun x => homologyMap ℚ 2 (complexAnalytification.map (iC Z ≫ jO ≫ φ)) x) hs
    have hhead : HodgeAtoms.projectiveCycleClass W ((0 + 1 : ℕ) : ℤ)
        ((1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass
          (TauCeti.AlgebraicGeometry.Chow.cyclesMap ℂ ((iC Z ≫ jO ≫ φ).left)
            (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (Dc Z).left) (1 : ℤ)))) =
        homologyMap ℚ 2 (complexAnalytification.map (iC Z ≫ jO ≫ φ))
          (HodgeAtoms.rationalFundamentalClass 1 (Dc Z)) := hprojZ.trans h2
    rw [hhead]
    have hcomp := hhomcomp
      (complexAnalytification.map (iC Z ≫ jO ≫ φ))
      p₁Top
      (HodgeAtoms.rationalFundamentalClass 1 (Dc Z))
    have hmapc : complexAnalytification.map (iC Z ≫ jO ≫ φ) ≫ p₁Top =
        complexAnalytification.map (iC Z ≫ jO ≫ φ ≫ p₁) := by
      dsimp only [p₁Top]
      have hassoc : (iC Z ≫ jO ≫ φ) ≫ p₁ = iC Z ≫ jO ≫ φ ≫ p₁ := by
        rw [Category.assoc, Category.assoc]
      calc
        complexAnalytification.map (iC Z ≫ jO ≫ φ) ≫ complexAnalytification.map p₁
            = complexAnalytification.map ((iC Z ≫ jO ≫ φ) ≫ p₁) :=
              (Functor.map_comp complexAnalytification (iC Z ≫ jO ≫ φ) p₁).symm
        _ = complexAnalytification.map (iC Z ≫ jO ≫ φ ≫ p₁) := by rw [hassoc]
    have hfun : homologyMap ℚ 2 p₁Top
          (homologyMap ℚ 2 (complexAnalytification.map (iC Z ≫ jO ≫ φ))
            (HodgeAtoms.rationalFundamentalClass 1 (Dc Z))) =
        homologyMap ℚ 2 (complexAnalytification.map (iC Z ≫ jO ≫ φ ≫ p₁))
          (HodgeAtoms.rationalFundamentalClass 1 (Dc Z)) :=
      hcomp.symm.trans (by rw [hmapc]; rfl)
    exact congrArg (mixedKroneckerPairing ℂ TY 2 D) hfun
  calc mixedKroneckerPairing ℂ TY 2 D
        (homologyMap ℚ 2 p₁Top
          (HodgeAtoms.projectiveCycleClass W ((0 + 1 : ℕ) : ℤ)
            (LinearMap.lTensor ℚ (HodgeAtoms.Chow.ChowGroup.map ℂ φ.left).toIntLinearMap
              (LinearMap.lTensor ℚ
                (HodgeAtoms.Chow.ChowGroup.flatPullback ℂ π.left 1).toIntLinearMap tPt))))
      = ∑ Z : irreducibleComponents N,
          mixedKroneckerPairing ℂ TY 2 D
            (homologyMap ℚ 2 (complexAnalytification.map (iC Z ≫ jO ≫ φ ≫ p₁))
              (@HodgeAtoms.rationalFundamentalClass 1 (Dc Z)
                (hZ Z).1 (hZ Z).2.1 (hZ Z).2.2)) := hLHS_expand
    _ = ∑ Z : irreducibleComponents N,
          (TY.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) ℂ 2 D).hom
            (HodgeAtoms.integralToComplexHomology (ComplexPoint Y) 2
              (homologyMap ℤ 2 (complexAnalytification.map (iC Z ≫ fOver))
                (Classical.choose (@integral_complex_fundamental_class 1 (Dc Z)
                  (hZ Z).1 (hZ Z).2.1 (hZ Z).2.2)))) :=
        Finset.sum_congr rfl fun Z _ => hpairZ Z
    _ = (TY.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) ℂ 2 D).hom
          (HodgeAtoms.integralToComplexHomology (ComplexPoint Y) 2
            (HodgeAtoms.IntegralKronecker.homologyComparison TY 2
              (HodgeAtoms.markedMapFibreDegree Y.left Y.hom n ηB))) := hRHS_expand.symm

/-- Degree of one fibre: for a prestable curve family `π : C ⟶ T` over a projective base and a
`ℂ`-point `t₀` of `T` lying in the degree-`β` locus of `η`, pairing `p₁^* D` with the cycle class of
the fibre cycle `φ_* (π^* [t₀])` equals `⟨D, β_ℂ⟩`. -/
@[blueprint "nodal_curve_fiber_point_degree"]
theorem nodalCurveFamily_fiberPointDegree
    (Y W : Over (Spec (.of ℂ)))
    [AlgebraicGeometry.IsIntegral W.left] [IsLocallyNoetherian W.left] [IsProjective W.hom]
    (p₁ : W ⟶ Y)
    (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y))
    (T : Over (Spec (.of ℂ)))
    [IsLocallyNoetherian T.left] [IsProjective T.hom]
    (eta : (markedMapSlicePseudofunctor Y.hom n).obj ⟨op T⟩)
    (φ : Over.mk (eta.of.obj.curve.toBase ≫ T.hom) ⟶ W)
    (hφ₁ : φ ≫ p₁ = Over.homMk
      (eta.of.obj.map ≫ pullback.fst Y.hom T.hom) (by
        change (eta.of.obj.map ≫ pullback.fst Y.hom T.hom) ≫ Y.hom =
          eta.of.obj.curve.toBase ≫ T.hom
        rw [Category.assoc, pullback.condition, ← Category.assoc, eta.of.obj.w]))
    (t₀ : Spec (.of ℂ) ⟶ T.left) (ht₀ : t₀ ≫ T.hom = 𝟙 _)
    (hdeg : t₀ (IsLocalRing.closedPoint ℂ) ∈
      markedMapDegreeLocus Y.left Y.hom n T (inferInstance : LocallyOfFiniteType T.hom) eta β) :
    let TY : TopCat.{0} := TopCat.of (ComplexPoint Y)
    let TW : TopCat.{0} := TopCat.of (ComplexPoint W)
    let p₁Top : TW ⟶ TY := complexAnalytification.map p₁
    let βℂ : Homology ℂ TY 2 :=
      HodgeAtoms.integralToComplexHomology (ComplexPoint Y) 2
        (HodgeAtoms.IntegralKronecker.homologyComparison TY 2 β)
    let C : Over (Spec (.of ℂ)) := Over.mk (eta.of.obj.curve.toBase ≫ T.hom)
    let π : C ⟶ T := Over.homMk eta.of.obj.curve.toBase rfl
    letI : T.left.Over (Spec (.of ℂ)) := ⟨T.hom⟩
    letI : W.left.Over (Spec (.of ℂ)) := ⟨W.hom⟩
    letI : C.left.Over (Spec (.of ℂ)) := ⟨C.hom⟩
    letI : LocallyOfFiniteType (T.left ↘ Spec (.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType T.hom)
    letI : LocallyOfFiniteType (W.left ↘ Spec (.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType W.hom)
    letI : PrestableFamily π.left := eta.of.obj.curve.prestableFamily
    letI : IsProper π.left := inferInstance
    letI : LocallyOfFiniteType (C.left ↘ Spec (.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType (π.left ≫ T.hom))
    letI : IsLocallyNoetherian C.left := LocallyOfFiniteType.isLocallyNoetherian π.left
    letI : π.left.IsOver (Spec (.of ℂ)) := ⟨rfl⟩
    letI : SyntomicOfRelativeDimension 1 π.left := PrestableFamily.syntomic π.left
    letI : AlgebraicGeometry.Flat π.left := inferInstance
    letI : PureRelativeDimension 1 π.left := inferInstance
    letI : φ.left.IsOver (Spec (.of ℂ)) := ⟨Over.w φ⟩
    letI : IsProper φ.left := by
      have : IsProper (φ.left ≫ W.hom) := by
        rw [Over.w φ]; exact inferInstanceAs (IsProper (π.left ≫ T.hom))
      exact IsProper.of_comp φ.left W.hom
    letI : IsClosedImmersion t₀ := isClosedImmersion_of_comp_eq_id T.hom t₀ ht₀
    let tPt : TensorProduct ℤ ℚ (TauCeti.AlgebraicGeometry.Chow.ChowGroup T.left ((0 : ℕ) : ℤ)) :=
      (1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass
        (HodgeAtoms.Chow.closedSubschemeCycle t₀ ((0 : ℕ) : ℤ))
    ∀ (D : TY.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2),
      mixedKroneckerPairing ℂ TW 2
          (ordinaryCohomologyPullback ℂ p₁Top.hom
              (DirectSum.lof ℂ ℕ
                (fun r => ↥(TY.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) 2 D) 2)
          (projectiveCycleClass W ((0 + 1 : ℕ) : ℤ)
            (LinearMap.lTensor ℚ (HodgeAtoms.Chow.ChowGroup.map ℂ φ.left).toIntLinearMap
              (LinearMap.lTensor ℚ
                (HodgeAtoms.Chow.ChowGroup.flatPullback ℂ π.left 1).toIntLinearMap tPt))) =
        (TY.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) ℂ 2 D).hom βℂ := by
  intros
  rename_i TY TW p₁Top βℂ C π tPt D
  have hpull := ordinaryCohomologyPullback_apply ℂ p₁Top
    (DirectSum.lof ℂ ℕ
      (fun r => ↥(TY.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) 2 D) 2
  simp only [DirectSum.lof_apply] at hpull
  rw [hpull, mixedKroneckerPairing_naturality]
  let s : ComplexPoint T := Over.homMk t₀ ht₀
  have hdegree : markedMapFibreDegree Y.left Y.hom n
      (((markedMapSlicePseudofunctor Y.hom n).map s.op.toLoc).toFunctor.obj eta) = β := by
    change t₀ (IsLocalRing.closedPoint ℂ) ∈
      markedMapDegreeLocus Y.left Y.hom n T (inferInstance : LocallyOfFiniteType T.hom) eta β at hdeg
    change ∃ Z : Set T.left, (∃ x : T.left, Z = connectedComponent x) ∧
      t₀ (IsLocalRing.closedPoint ℂ) ∈ Z ∧
      ∀ s' : ComplexPoint T, s'.underlying ∈ Z →
        markedMapFibreDegree Y.left Y.hom n
          (((markedMapSlicePseudofunctor Y.hom n).map s'.op.toLoc).toFunctor.obj eta) = β at hdeg
    rcases hdeg with ⟨Z, hZ, ht, hall⟩
    have hs : s.underlying ∈ Z := by
      change t₀ (IsLocalRing.closedPoint ℂ) ∈ Z
      exact ht
    exact hall s hs
  simpa [TY, p₁Top, π, tPt, s, βℂ, hdegree, LinearMap.lTensor_tmul] using
    (fiberPointCyclePairing Y W p₁ n T eta φ hφ₁ t₀ ht₀
      (isClosedImmersion_of_comp_eq_id T.hom t₀ ht₀) D)

end HodgeAtoms.Stack
