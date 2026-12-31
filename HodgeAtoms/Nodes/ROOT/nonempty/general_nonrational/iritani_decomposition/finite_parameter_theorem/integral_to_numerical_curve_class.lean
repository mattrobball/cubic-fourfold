module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.projective_effective_curve_homology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.projective_effective_curve_homology.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_curve_classes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.homologyComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.integralHomologyMap
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
public import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Cohomology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.chartLocalClass
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_curve_classes.api.numericalCurveClassOfMap_mk
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.effective_line_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
import HodgeAtoms.Nodes.«def».integral_projective_curve.curve_over_field_is_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.integral_complex_fundamental_class
import TauCeti.AlgebraicGeometry.Curves.Normalization
import TauCeti.AlgebraicGeometry.Curves.Smooth
import TauCeti.AlgebraicGeometry.ResidueDegree
import TauCeti.AlgebraicGeometry.Chow.DivisorClass
import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Basic
import TauCeti.AlgebraicGeometry.Scheme.DiscreteValuationStalk
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.additive_extension_through_kernel_quotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.curve_image_cycle_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.pairing_eq_singular_kronecker
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.analytic_pullback_bundle_iso
import HodgeAtoms.Nodes.«def».integral_line_first_chern_class
import HodgeAtoms.Nodes.«def».integral_line_first_chern_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.effective_divisor_chern_degree.pairing.c1_neg_euler
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.naturality
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.singular_cohomology_ulift_equiv.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.api
import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.isReduced_of_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.irreducibleSpace_of_smooth_connectedSpace
import HodgeConjecture.Mathlib.Topology.KrullDimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.integral_to_numerical_curve_class_helpers

public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology AlgebraicTopology.Singular
open scoped Manifold ContDiff

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

namespace HodgeAtoms

/-- Existence of the additive hom from effective integral homology curve classes
to numerical curve classes sending an oriented projective curve image class to
the numerical class of the image cycle. -/
@[blueprint "integral_to_numerical_curve_class_exists"]
theorem integralToNumericalCurveClass_exists
    (Y : Over (Spec (CommRingCat.of ℂ))) [IsProper Y.hom] :
    ∃ φ : ↥(projectiveEffectiveCurveHomology Y) →+
        (oneCycleGroup Y.left ⧸
          (⨅ L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left,
            (oneCyclePairing Y.hom L).ker)),
      ∀ (C : Over (Spec (CommRingCat.of ℂ))) [connected : ConnectedSpace C.left]
        [smooth : SmoothOfRelativeDimension 1 C.hom] [projective : IsProjective C.hom]
        [AlgebraicGeometry.IsNoetherian C.left]
        (f : C ⟶ Y)
        (c : Homology ℤ (TopCat.of (ComplexPoint C)) 2)
        (hc : ∀ (x : ComplexPoint C) (φ₀ : OpenPartialHomeomorph (ComplexPoint C) (Fin 1 → ℂ)),
          φ₀ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin 1 → ℂ) ω (ComplexPoint C) →
          ∀ hx : x ∈ φ₀.source,
            (relativeHomologyProjection ℤ (pointComplementPair x) 2).hom c =
              chartLocalClass 1 φ₀ x hx),
        φ ⟨IntegralKronecker.integralHomologyMap 2 (TopCat.ofHom (Point.continuousMap f))
            ((IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint C)) 2).symm c),
          isOrientedProjectiveCurveImage_mem
            (isOrientedProjectiveCurveImage_mk Y C connected smooth projective f c hc)⟩ =
          numericalCurveClassOfMap Y.hom f.left := by
  classical
  let classY : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left →
      Cohomology ℤ (TopCat.of (ComplexPoint Y)) 2 :=
    fun L => (cochainModelComparison ℤ (TopCat.of (ComplexPoint Y)) 2).inv
      (-integralLineFirstChernClass (ComplexPoint Y) ℂ
        (generalAnalyticLineBundle Y L).Fiber (Module.finrank_self ℂ))
  let Fpair : oneCycleGroup Y.left →+
      (TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left → ℤ) :=
    { toFun := fun z L => oneCyclePairing Y.hom L z
      map_zero' := by funext L; exact map_zero _
      map_add' := by intro a b; funext L; exact map_add _ _ _ }
  let G : IntegralSingularHomology 2 (ComplexPoint Y) →+
      (TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left → ℤ) :=
    { toFun := fun β L =>
        ((TopCat.of (ComplexPoint Y)).integralKronecker 2
          (((TopCat.of (ComplexPoint Y)).integralCohomologyEquiv 2).symm
            ((cochainModelComparison ℤ (TopCat.of (ComplexPoint Y)) 2).hom (classY L))))
          (IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint Y)) 2 β)
      map_zero' := by funext L; simp
      map_add' := by intro a b; funext L; simp [map_add] }
  let Ψ : ↥(AddSubmonoid.closure {β | IsOrientedProjectiveCurveImage Y β}) →+
      (TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left → ℤ) :=
    G.comp (AddSubmonoid.closure {β | IsOrientedProjectiveCurveImage Y β}).subtype
  have hker : Fpair.ker =
      ⨅ L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left, (oneCyclePairing Y.hom L).ker := by
    ext z
    simp only [AddMonoidHom.mem_ker, AddSubgroup.mem_iInf]
    constructor
    · intro hz L
      exact congrFun hz L
    · intro hz
      funext L
      exact hz L
  have hgenid : ∀ (C : Over (Spec (CommRingCat.of ℂ))) [connected : ConnectedSpace C.left]
        [smooth : SmoothOfRelativeDimension 1 C.hom]
        [projective : IsProjective C.hom]
        [AlgebraicGeometry.IsNoetherian C.left]
        (f : C ⟶ Y)
        (c : Homology ℤ (TopCat.of (ComplexPoint C)) 2)
        (hc : ∀ (x : ComplexPoint C) (φ₀ : OpenPartialHomeomorph (ComplexPoint C) (Fin 1 → ℂ)),
          φ₀ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin 1 → ℂ) ω (ComplexPoint C) →
          ∀ hx : x ∈ φ₀.source,
            (relativeHomologyProjection ℤ (pointComplementPair x) 2).hom c =
              chartLocalClass 1 φ₀ x hx)
        (L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left),
      oneCyclePairing Y.hom L (stable_map_image_cycle.imageCycle f.left) =
        ((TopCat.of (ComplexPoint Y)).integralKronecker 2
          (((TopCat.of (ComplexPoint Y)).integralCohomologyEquiv 2).symm
            ((cochainModelComparison ℤ (TopCat.of (ComplexPoint Y)) 2).hom (classY L))))
          (IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint Y)) 2
            (IntegralKronecker.integralHomologyMap 2 (TopCat.ofHom (Point.continuousMap f))
              ((IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint C)) 2).symm c))) := by
    intro C _connected _smooth _projective _hNoeth f c hc L
    haveI : AlgebraicGeometry.Smooth C.hom :=
      AlgebraicGeometry.SmoothOfRelativeDimension.smooth (n := 1) C.hom
    haveI : SecondCountableTopology (ComplexPoint C) :=
      generalAnalyticLineBundle_finite_type_second_countable C
    haveI : AlgebraicGeometry.IsReduced C.left := isReduced_of_smooth C.hom
    haveI : IrreducibleSpace C.left := irreducibleSpace_of_smooth_connectedSpace C.hom
    have hInt : AlgebraicGeometry.IsIntegral C.left :=
      AlgebraicGeometry.isIntegral_of_irreducibleSpace_of_isReduced C.left
    have hcurve : Order.krullDim (C.left : Type) = (1 : WithBot ℕ∞) := by
      simpa using AlgebraicGeometry.SmoothOfRelativeDimension.orderKrullDim_eq_complex
        (f := C.hom) (d := 1)
    have hTopEq : topologicalKrullDim C.left = 1 := by
      rw [topologicalKrullDim_eq_krullDim, hcurve]
    haveI : C.left.IsCurveOver ℂ :=
      AlgebraicGeometry.Scheme.isCurveOver_iff.mpr
        ⟨hInt, inferInstanceAs (AlgebraicGeometry.IsProper C.hom), hTopEq⟩
    haveI : AlgebraicGeometry.IsProper (Y.left ↘ Spec (CommRingCat.of ℂ)) :=
      inferInstanceAs (AlgebraicGeometry.IsProper Y.hom)
    have hA : oneCyclePairing Y.hom L (stable_map_image_cycle.imageCycle f.left) =
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L).eulerDegree ℂ :=
      curveImageCyclePairing C.left Y.left f.left f.w L
    have hB : ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L).eulerDegree ℂ =
        ((TopCat.of (ComplexPoint C)).singularKronecker ℤ 2
          ((cochainModelComparison ℤ (TopCat.of (ComplexPoint C)) 2).hom
            (algebraicLineBundleFirstChernClass C 1
              ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L)))).hom c := by
      have hc0 : c =
          Classical.choose (ExistsUnique.exists (integral_complex_fundamental_class 1 C)) :=
        (integral_complex_fundamental_class 1 C).unique hc
          (Classical.choose_spec (ExistsUnique.exists (integral_complex_fundamental_class 1 C)))
      rw [hc0]
      exact (normalizedCurveDegree C
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L)).symm
    have hC : (cochainModelComparison ℤ (TopCat.of (ComplexPoint C)) 2).hom
        (cohomologyMap ℤ 2 (TopCat.ofHom (Point.continuousMap f)) (classY L)) =
        (cochainModelComparison ℤ (TopCat.of (ComplexPoint C)) 2).hom
          (algebraicLineBundleFirstChernClass C 1
            ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L)) := by
      -- The left side of `hC`: comparison naturality along `f`, using topological
      -- naturality of the integral first Chern class from
      -- `integral_line_pullback_first_chern_class_of_fiberwise` via
      -- `analytic_pullback_bundle_iso` (no smoothness on `Y` is used).
      have hLHS : (cochainModelComparison ℤ (TopCat.of (ComplexPoint C)) 2).hom
            (cohomologyMap ℤ 2 (TopCat.ofHom (Point.continuousMap f)) (classY L)) =
          -integralLineFirstChernClass (ComplexPoint C) ℂ
            (generalAnalyticLineBundle C
              ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L)).Fiber
            (Module.finrank_self ℂ) := by
        obtain ⟨e_fiber, Φ, hΦ, -, -, -⟩ := analytic_pullback_bundle_iso C Y f L
        have hcont : Continuous (fun v :
              Bundle.TotalSpace ℂ (generalAnalyticLineBundle C
                ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L)).Fiber =>
            Bundle.TotalSpace.mk' ℂ v.proj (e_fiber v.proj v.snd)) := by
          have hfun : (fun v :
                Bundle.TotalSpace ℂ (generalAnalyticLineBundle C
                  ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L)).Fiber =>
              Bundle.TotalSpace.mk' ℂ v.proj (e_fiber v.proj v.snd)) = Φ :=
            funext fun v => (hΦ v).symm
          rw [hfun]
          exact Φ.continuous
        exact integralLineFirstChernClass_pullback_of_fiberwise
          (g := Point.continuousMap f) (e := e_fiber) hcont
      -- Sign identification on the smooth curve `C`: the compared algebraic
      -- first Chern class is the negative of the topological one.
      have hSign : (cochainModelComparison ℤ (TopCat.of (ComplexPoint C)) 2).hom
            (algebraicLineBundleFirstChernClass C 1
              ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L)) =
          -integralLineFirstChernClass (ComplexPoint C) ℂ
            (generalAnalyticLineBundle C
              ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L)).Fiber
            (Module.finrank_self ℂ) :=
        algebraicLineBundleFirstChernClass_pullback_eq_neg_integralLine Y C f L
      exact hLHS.trans hSign.symm
    have hD : ((TopCat.of (ComplexPoint Y)).integralKronecker 2
          (((TopCat.of (ComplexPoint Y)).integralCohomologyEquiv 2).symm
            ((cochainModelComparison ℤ (TopCat.of (ComplexPoint Y)) 2).hom (classY L))))
          (IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint Y)) 2
            (IntegralKronecker.integralHomologyMap 2 (TopCat.ofHom (Point.continuousMap f))
              ((IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint C)) 2).symm c))) =
        ((TopCat.of (ComplexPoint C)).integralKronecker 2
          (((TopCat.of (ComplexPoint C)).integralCohomologyEquiv 2).symm
            ((cochainModelComparison ℤ (TopCat.of (ComplexPoint C)) 2).hom
              (cohomologyMap ℤ 2 (TopCat.ofHom (Point.continuousMap f)) (classY L)))))
          (IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint C)) 2
            ((IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint C)) 2).symm c)) :=
      (IntegralKronecker.pairing_naturality 2 (TopCat.ofHom (Point.continuousMap f)) (classY L)
        ((IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint C)) 2).symm c)).symm
    have hE : ((TopCat.of (ComplexPoint C)).integralKronecker 2
          (((TopCat.of (ComplexPoint C)).integralCohomologyEquiv 2).symm
            ((cochainModelComparison ℤ (TopCat.of (ComplexPoint C)) 2).hom
              (cohomologyMap ℤ 2 (TopCat.ofHom (Point.continuousMap f)) (classY L)))))
          (IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint C)) 2
            ((IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint C)) 2).symm c)) =
        ((TopCat.of (ComplexPoint C)).singularKronecker ℤ 2
          ((cochainModelComparison ℤ (TopCat.of (ComplexPoint C)) 2).hom
            (cohomologyMap ℤ 2 (TopCat.ofHom (Point.continuousMap f)) (classY L)))).hom c := by
      rw [IntegralKronecker.pairing_eq_singularKronecker]
      simp
    calc oneCyclePairing Y.hom L (stable_map_image_cycle.imageCycle f.left)
        = ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L).eulerDegree ℂ :=
          hA
      _ = ((TopCat.of (ComplexPoint C)).singularKronecker ℤ 2
            ((cochainModelComparison ℤ (TopCat.of (ComplexPoint C)) 2).hom
              (algebraicLineBundleFirstChernClass C 1
                ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L)))).hom c :=
          hB
      _ = ((TopCat.of (ComplexPoint C)).singularKronecker ℤ 2
            ((cochainModelComparison ℤ (TopCat.of (ComplexPoint C)) 2).hom
              (cohomologyMap ℤ 2 (TopCat.ofHom (Point.continuousMap f)) (classY L)))).hom c := by
          rw [hC]
      _ = ((TopCat.of (ComplexPoint C)).integralKronecker 2
            (((TopCat.of (ComplexPoint C)).integralCohomologyEquiv 2).symm
              ((cochainModelComparison ℤ (TopCat.of (ComplexPoint C)) 2).hom
                (cohomologyMap ℤ 2 (TopCat.ofHom (Point.continuousMap f)) (classY L)))))
            (IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint C)) 2
              ((IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint C)) 2).symm c)) :=
          hE.symm
      _ = ((TopCat.of (ComplexPoint Y)).integralKronecker 2
            (((TopCat.of (ComplexPoint Y)).integralCohomologyEquiv 2).symm
              ((cochainModelComparison ℤ (TopCat.of (ComplexPoint Y)) 2).hom (classY L))))
            (IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint Y)) 2
              (IntegralKronecker.integralHomologyMap 2 (TopCat.ofHom (Point.continuousMap f))
                ((IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint C)) 2).symm c))) :=
          hD.symm
  have hgen : ∀ (β : IntegralSingularHomology 2 (ComplexPoint Y))
      (hβ : β ∈ {β | IsOrientedProjectiveCurveImage Y β}),
      ∃ b : oneCycleGroup Y.left, Fpair b = Ψ ⟨β, AddSubmonoid.subset_closure hβ⟩ := by
    intro β hβ
    change IsOrientedProjectiveCurveImage Y β at hβ
    rw [isOrientedProjectiveCurveImage_iff] at hβ
    obtain ⟨C, hConnected, hSmooth, hProjective, f, c, hc, rfl⟩ := hβ
    haveI : ConnectedSpace C.left := hConnected
    haveI : SmoothOfRelativeDimension 1 C.hom := hSmooth
    haveI : IsProjective C.hom := hProjective
    haveI : AlgebraicGeometry.IsNoetherian C.left :=
      TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType C.hom
    refine ⟨stable_map_image_cycle.imageCycle f.left, ?_⟩
    funext L
    exact hgenid C f c hc L
  obtain ⟨φ, hφ⟩ := exists_quotient_addMonoidHom_of_generators_range
    {β | IsOrientedProjectiveCurveImage Y β} Fpair Ψ hgen
  let incl : ↥(projectiveEffectiveCurveHomology Y) →+
      ↥(AddSubmonoid.closure {β | IsOrientedProjectiveCurveImage Y β}) :=
    { toFun := fun β => ⟨β.1, by
        rw [← projectiveEffectiveCurveHomology_def]; exact β.2⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let trans : (oneCycleGroup Y.left ⧸ Fpair.ker) →+
      (oneCycleGroup Y.left ⧸
        (⨅ L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left,
          (oneCyclePairing Y.hom L).ker)) :=
    QuotientAddGroup.lift _ (QuotientAddGroup.mk' _) (by rw [hker, QuotientAddGroup.ker_mk'])
  refine ⟨(trans.comp φ).comp incl, ?_⟩
  intro C connected smooth projective _ f c hc
  have h1 := hφ ⟨IntegralKronecker.integralHomologyMap 2 (TopCat.ofHom (Point.continuousMap f))
      ((IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint C)) 2).symm c),
    AddSubmonoid.subset_closure (isOrientedProjectiveCurveImage_mk Y C connected smooth
      projective f c hc)⟩
    (stable_map_image_cycle.imageCycle f.left) (by
      funext L
      exact hgenid C f c hc L)
  refine (congrArg trans h1).trans ?_
  show trans (QuotientAddGroup.mk' Fpair.ker (stable_map_image_cycle.imageCycle f.left)) =
    numericalCurveClassOfMap Y.hom f.left
  rw [show trans (QuotientAddGroup.mk' Fpair.ker (stable_map_image_cycle.imageCycle f.left)) =
      QuotientAddGroup.mk'
        (⨅ L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left, (oneCyclePairing Y.hom L).ker)
        (stable_map_image_cycle.imageCycle f.left) from rfl]
  exact (numericalCurveClassOfMap_mk Y.hom f.left).symm

/-- Any two additive homs from effective integral homology curve classes to
numerical curve classes sending an oriented projective curve image class to
the numerical class of the image cycle are equal: the domain is generated by
those image classes. -/
@[blueprint "integral_to_numerical_curve_class_unique"]
theorem integralToNumericalCurveClass_unique
    (Y : Over (Spec (CommRingCat.of ℂ))) [IsProper Y.hom]
    (φ ψ : ↥(projectiveEffectiveCurveHomology Y) →+
        (oneCycleGroup Y.left ⧸
          (⨅ L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left,
            (oneCyclePairing Y.hom L).ker)))
    (hφ : ∀ (C : Over (Spec (CommRingCat.of ℂ))) [connected : ConnectedSpace C.left]
        [smooth : SmoothOfRelativeDimension 1 C.hom] [projective : IsProjective C.hom]
        [AlgebraicGeometry.IsNoetherian C.left]
        (f : C ⟶ Y)
        (c : Homology ℤ (TopCat.of (ComplexPoint C)) 2)
        (hc : ∀ (x : ComplexPoint C) (φ₀ : OpenPartialHomeomorph (ComplexPoint C) (Fin 1 → ℂ)),
          φ₀ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin 1 → ℂ) ω (ComplexPoint C) →
          ∀ hx : x ∈ φ₀.source,
            (relativeHomologyProjection ℤ (pointComplementPair x) 2).hom c =
              chartLocalClass 1 φ₀ x hx),
        φ ⟨IntegralKronecker.integralHomologyMap 2 (TopCat.ofHom (Point.continuousMap f))
            ((IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint C)) 2).symm c),
          isOrientedProjectiveCurveImage_mem
            (isOrientedProjectiveCurveImage_mk Y C connected smooth projective f c hc)⟩ =
          numericalCurveClassOfMap Y.hom f.left)
    (hψ : ∀ (C : Over (Spec (CommRingCat.of ℂ))) [connected : ConnectedSpace C.left]
        [smooth : SmoothOfRelativeDimension 1 C.hom] [projective : IsProjective C.hom]
        [AlgebraicGeometry.IsNoetherian C.left]
        (f : C ⟶ Y)
        (c : Homology ℤ (TopCat.of (ComplexPoint C)) 2)
        (hc : ∀ (x : ComplexPoint C) (φ₀ : OpenPartialHomeomorph (ComplexPoint C) (Fin 1 → ℂ)),
          φ₀ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin 1 → ℂ) ω (ComplexPoint C) →
          ∀ hx : x ∈ φ₀.source,
            (relativeHomologyProjection ℤ (pointComplementPair x) 2).hom c =
              chartLocalClass 1 φ₀ x hx),
        ψ ⟨IntegralKronecker.integralHomologyMap 2 (TopCat.ofHom (Point.continuousMap f))
            ((IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint C)) 2).symm c),
          isOrientedProjectiveCurveImage_mem
            (isOrientedProjectiveCurveImage_mk Y C connected smooth projective f c hc)⟩ =
          numericalCurveClassOfMap Y.hom f.left) :
    φ = ψ := by
  ext β
  have key : ∀ x (hx : x ∈ AddSubmonoid.closure {β | IsOrientedProjectiveCurveImage Y β}),
      φ ⟨x, by rw [projectiveEffectiveCurveHomology_def]; exact hx⟩ =
        ψ ⟨x, by rw [projectiveEffectiveCurveHomology_def]; exact hx⟩ := by
    intro x hx
    induction hx using AddSubmonoid.closure_induction with
    | mem x hx =>
      change IsOrientedProjectiveCurveImage Y x at hx
      rw [isOrientedProjectiveCurveImage_iff] at hx
      obtain ⟨C, hConnected, hSmooth, hProjective, f, c, hc, rfl⟩ := hx
      haveI : ConnectedSpace C.left := hConnected
      haveI : SmoothOfRelativeDimension 1 C.hom := hSmooth
      haveI : IsProjective C.hom := hProjective
      haveI : AlgebraicGeometry.IsNoetherian C.left :=
        TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType C.hom
      exact (hφ C f c hc).trans (hψ C f c hc).symm
    | zero =>
      show φ (0 : ↥(projectiveEffectiveCurveHomology Y)) =
        ψ (0 : ↥(projectiveEffectiveCurveHomology Y))
      simp
    | add x y _hx _hy ihx ihy =>
      show φ ((⟨x, by rw [projectiveEffectiveCurveHomology_def]; exact _hx⟩ +
          ⟨y, by rw [projectiveEffectiveCurveHomology_def]; exact _hy⟩ :
          ↥(projectiveEffectiveCurveHomology Y))) =
        ψ ((⟨x, by rw [projectiveEffectiveCurveHomology_def]; exact _hx⟩ +
          ⟨y, by rw [projectiveEffectiveCurveHomology_def]; exact _hy⟩ :
          ↥(projectiveEffectiveCurveHomology Y)))
      rw [map_add, map_add]
      exact congrArg₂ (· + ·) ihx ihy
  exact key β.1 (by rw [← projectiveEffectiveCurveHomology_def]; exact β.2)

/-- The additive hom from effective integral homology curve classes to numerical
curve classes, sending the image class of a smooth connected projective curve
`f : C → Y` to the numerical class of its image cycle. -/
noncomputable def integralToNumericalCurveClass
    (Y : Over (Spec (CommRingCat.of ℂ))) [IsProper Y.hom] :
    ↥(projectiveEffectiveCurveHomology Y) →+
      (oneCycleGroup Y.left ⧸
        (⨅ L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left,
          (oneCyclePairing Y.hom L).ker)) :=
  Classical.choose (integralToNumericalCurveClass_exists Y)

/-- The chosen additive hom sends the image class of a smooth connected
projective curve `f : C → Y`, with its complex orientation, to the numerical
class of its image cycle. -/
@[blueprint "integral_to_numerical_curve_class_apply_generator"]
theorem integralToNumericalCurveClass_apply_generator
    (Y : Over (Spec (CommRingCat.of ℂ))) [IsProper Y.hom] :
    ∀ (C : Over (Spec (CommRingCat.of ℂ))) [connected : ConnectedSpace C.left]
        [smooth : SmoothOfRelativeDimension 1 C.hom] [projective : IsProjective C.hom]
        [AlgebraicGeometry.IsNoetherian C.left]
        (f : C ⟶ Y)
        (c : Homology ℤ (TopCat.of (ComplexPoint C)) 2)
        (hc : ∀ (x : ComplexPoint C) (φ₀ : OpenPartialHomeomorph (ComplexPoint C) (Fin 1 → ℂ)),
          φ₀ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin 1 → ℂ) ω (ComplexPoint C) →
          ∀ hx : x ∈ φ₀.source,
            (relativeHomologyProjection ℤ (pointComplementPair x) 2).hom c =
              chartLocalClass 1 φ₀ x hx),
      integralToNumericalCurveClass Y
          ⟨IntegralKronecker.integralHomologyMap 2 (TopCat.ofHom (Point.continuousMap f))
            ((IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint C)) 2).symm c),
          isOrientedProjectiveCurveImage_mem
            (isOrientedProjectiveCurveImage_mk Y C connected smooth projective f c hc)⟩ =
        numericalCurveClassOfMap Y.hom f.left :=
  Classical.choose_spec (integralToNumericalCurveClass_exists Y)

/-- Every effective numerical curve class is the image of an effective integral
homology curve class, by summing the integral image classes of normalizations
of integral curves. -/
@[blueprint "integral_to_numerical_curve_class_surjective"]
theorem integralToNumericalCurveClass_surjective
    (Y : Over (Spec (CommRingCat.of ℂ))) [IsProper Y.hom]
    (ν : oneCycleGroup Y.left ⧸
      (⨅ L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left,
        (oneCyclePairing Y.hom L).ker))
    (hν : ν ∈ effectiveNumericalCurveClasses Y.hom) :
    ∃ β : ↥(projectiveEffectiveCurveHomology Y),
      integralToNumericalCurveClass Y β = ν := by
  classical
  letI : CompactSpace Y.left := QuasiCompact.compactSpace_of_compactSpace Y.hom
  rw [effectiveNumericalCurveClasses_eq] at hν
  rw [effectiveNumericalCurveClassesOverField_def] at hν
  induction hν using AddSubmonoid.closure_induction with
  | mem z hz =>
    obtain ⟨p, rfl⟩ := hz
    obtain ⟨n, hheight, hn⟩ := TauCeti.AlgebraicGeometry.Chow.mem_pointsOfDimension.mp p.property
    have hn' : n = 1 := Int.ofNat.inj hn
    have hx : Order.height p.val = 1 := by simpa [hn'] using hheight
    obtain ⟨C, hCOver, hCCurve, i, hiImm, htri, hgen⟩ :=
      exists_integral_curve_representative Y.hom p.val hx
    letI : C.Over (Spec (CommRingCat.of ℂ)) := hCOver
    haveI : C.IsCurveOver ℂ := hCCurve
    haveI : IsClosedImmersion i := hiImm
    obtain ⟨N, hNOver, hNCurve, hNReg, ν, hνOver, _hνFin, hνMod, _hνDom⟩ :=
      Scheme.exists_isRegular_isModification_of_isCurveOver ℂ (X := C)
    letI : N.Over (Spec (CommRingCat.of ℂ)) := hNOver
    haveI : N.IsCurveOver ℂ := hNCurve
    haveI : TauCeti.AlgebraicGeometry.IsRegular N := hNReg
    haveI : TauCeti.AlgebraicGeometry.IsModification ν := hνMod
    haveI : AlgebraicGeometry.IsNoetherian N := Scheme.IsCurveOver.isNoetherian ℂ N
    haveI : ∀ y : TauCeti.AlgebraicGeometry.CodimensionOnePoint N,
        IsDiscreteValuationRing (N.presheaf.stalk (y : N)) := by
      intro y
      haveI : IsRegularLocalRing (N.presheaf.stalk (y : N)) :=
        hNReg.isRegularLocalRing_stalk (y : N)
      infer_instance
    have hSmoothN : SmoothOfRelativeDimension 1 (N ↘ Spec (CommRingCat.of ℂ)) :=
      Scheme.IsCurveOver.smoothOfRelativeDimension_one_of_perfectField ℂ N
    have hProjN : IsProjective (N ↘ Spec (CommRingCat.of ℂ)) :=
      curveOver_isProjective (X := N)
    let Nover : Over (Spec (CommRingCat.of ℂ)) := Over.mk (N ↘ Spec (CommRingCat.of ℂ))
    haveI : SmoothOfRelativeDimension 1 Nover.hom := by
      simpa [Nover, Over.mk_hom] using hSmoothN
    haveI : IsProjective Nover.hom := by
      simpa [Nover, Over.mk_hom] using hProjN
    haveI : AlgebraicGeometry.IsNoetherian Nover.left := by
      simpa [Nover, Over.mk_left] using Scheme.IsCurveOver.isNoetherian ℂ N
    have hcomm : (ν ≫ i) ≫ Y.hom = Nover.hom := by
      rw [Category.assoc, htri]
      have hνtri : ν ≫ (C ↘ Spec (CommRingCat.of ℂ)) = N ↘ Spec (CommRingCat.of ℂ) :=
        (Scheme.Hom.isOver_iff (S := Spec (CommRingCat.of ℂ)) (f := ν)).mp hνOver
      simp [Nover, Over.mk_hom, hνtri]
    let fOver : Nover ⟶ Y := Over.homMk (ν ≫ i) hcomm
    let hConn : ConnectedSpace Nover.left := by
      have hNconn : ConnectedSpace N := inferInstance
      simpa [Nover, Over.mk_left] using hNconn
    let hSmooth : SmoothOfRelativeDimension 1 Nover.hom := by
      simpa [Nover, Over.mk_hom] using hSmoothN
    let hProj : IsProjective Nover.hom := by
      simpa [Nover, Over.mk_hom] using hProjN
    obtain ⟨c, hc, _huniq⟩ := integral_complex_fundamental_class 1 Nover
    refine ⟨⟨IntegralKronecker.integralHomologyMap 2 (TopCat.ofHom (Point.continuousMap fOver))
        ((IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint Nover)) 2).symm c),
      isOrientedProjectiveCurveImage_mem
        (isOrientedProjectiveCurveImage_mk Y Nover hConn hSmooth hProj fOver c hc)⟩, ?_⟩
    rw [integralToNumericalCurveClass_apply_generator (connected := hConn) (smooth := hSmooth)
        (projective := hProj) Y Nover fOver c hc, numericalCurveClassOfMap_mk]
    have hνpt : ν (genericPoint N) = genericPoint C :=
      (isDominant_iff_genericPoint_eq (f := ν)).mp inferInstance
    have hmap : (ν ≫ i) (genericPoint N) = p.val := by
      rw [Scheme.Hom.comp_base, ConcreteCategory.comp_apply, hνpt]
      exact hgen
    have hdeg : (ν ≫ i).residueDegree (genericPoint N) = 1 := by
      rw [Scheme.Hom.residueDegree_comp]
      have hdegI : i.residueDegree (ν (genericPoint N)) = 1 :=
        Scheme.Hom.residueDegree_eq_one_of_surjectiveOnStalks i _
      have hdegν : ν.residueDegree (genericPoint N) = 1 := by
        obtain ⟨U, hU, _hUpre, hIso⟩ :=
          TauCeti.AlgebraicGeometry.IsModification.exists_isIso_morphismRestrict (f := ν)
        have hmem : genericPoint C ∈ (U : Set C) := by
          by_contra hnot
          have hsub : closure {(genericPoint C)} ⊆ (U : Set C)ᶜ :=
            closure_minimal (Set.singleton_subset_iff.mpr hnot) (isClosed_compl_iff.mpr U.2)
          rw [genericPoint_closure] at hsub
          have hempty : (U : Set C) = ∅ := by
            ext z
            simp only [Set.mem_empty_iff_false, iff_false]
            intro hz
            exact hsub (Set.mem_univ z) hz
          have hden : genericPoint C ∈ closure (U : Set C) := hU (genericPoint C)
          rw [hempty, closure_empty] at hden
          exact Set.notMem_empty _ hden
        haveI : IsIso (ν ∣_ U) := hIso
        exact Scheme.Hom.residueDegree_eq_one_of_isIso_morphismRestrict ν (by
          rw [hνpt]; exact hmem)
      rw [hdegI, hdegν]
    have hdim : topologicalKrullDim N = 1 :=
      Scheme.IsCurveOver.topologicalKrullDim_eq_one (k := ℂ) (X := N)
    have honly (x : N) (hx1 : Order.height x = 1) : x = genericPoint N := by
      refine (TauCeti.AlgebraicGeometry.Chow.mem_pointsOfDimension_iff_eq_genericPoint
        (κ := ℂ) (X := N) hdim (x := x)).mp ?_
      exact TauCeti.AlgebraicGeometry.Chow.mem_pointsOfDimension.mpr ⟨1, hx1, by simp⟩
    have hht : Order.height (genericPoint N) = 1 := by
      have hmem : genericPoint N ∈ TauCeti.AlgebraicGeometry.Chow.pointsOfDimension N 1 :=
        (TauCeti.AlgebraicGeometry.Chow.mem_pointsOfDimension_iff_eq_genericPoint
          (κ := ℂ) (X := N) hdim).2 rfl
      obtain ⟨m, hm, hm1⟩ := TauCeti.AlgebraicGeometry.Chow.mem_pointsOfDimension.mp hmem
      have hm' : m = 1 := Int.ofNat.inj hm1
      simpa [hm'] using hm
    have hleft : fOver.left = ν ≫ i := by
      simp [fOver, Over.homMk_left]
    rw [hleft]
    apply congrArg
    apply Subtype.ext
    ext y
    rw [stable_map_image_cycle.imageCycle_apply, finsum_mem_def]
    simp only [Nover, Over.mk_left]
    rw [finsum_eq_single (a := genericPoint N)]
    · conv_rhs =>
        simp only [curveEquivalence, LinearEquiv.symm_symm]
        erw [LinearEquiv.ofBijective_apply, Finsupp.lsum_single]
        change (Function.locallyFinsuppWithin.single p.val (1 : ℤ)) y
        rw [Function.locallyFinsuppWithin.single_apply]
      by_cases hy : y = p.val
      · subst hy
        have hmemS : genericPoint N ∈
            ({x : N | (ν ≫ i) x = p.val ∧ closure {x} ∈ irreducibleComponents N ∧
              Order.height x = 1 ∧ Order.height ((ν ≫ i) x) = 1} : Set N) := by
          refine ⟨hmap, ?_, hht, ?_⟩
          · rw [genericPoint_closure, irreducibleComponents_eq_singleton]
            exact Set.mem_singleton _
          · rw [hmap, hx]
        rw [Set.indicator_of_mem hmemS, hdeg, ite_eq_left rfl]
        rfl
      · have hnot : genericPoint N ∉
            ({x : N | (ν ≫ i) x = y ∧ closure {x} ∈ irreducibleComponents N ∧
              Order.height x = 1 ∧ Order.height ((ν ≫ i) x) = 1} : Set N) := by
          intro hmemS
          exact hy (hmemS.1.symm.trans hmap)
        rw [Set.indicator_of_notMem hnot, ite_eq_right hy]
    · intro x hxne
      rw [Set.indicator_of_notMem]
      intro hxS
      exact hxne (honly x hxS.2.2.1)
  | zero =>
    exact ⟨0, by rw [map_zero]⟩
  | add a b _ha _hb iha ihb =>
    obtain ⟨βa, hβa⟩ := iha
    obtain ⟨βb, hβb⟩ := ihb
    refine ⟨βa + βb, ?_⟩
    rw [map_add, hβa, hβb]

/-- The integral-to-numerical map sends effective integral homology classes to
effective numerical classes: generators map to image cycle classes, and the
effective numerical monoid is additive. -/
@[blueprint "integral_to_numerical_curve_class_mem_effective"]
theorem integralToNumericalCurveClass_mem_effective
    (Y : Over (Spec (CommRingCat.of ℂ))) [IsProper Y.hom]
    (β : ↥(projectiveEffectiveCurveHomology Y)) :
    integralToNumericalCurveClass Y β ∈ effectiveNumericalCurveClasses Y.hom := by
  suffices ∀ x (hx : x ∈ AddSubmonoid.closure {γ | IsOrientedProjectiveCurveImage Y γ}),
      integralToNumericalCurveClass Y
          ⟨x, by rw [projectiveEffectiveCurveHomology_def]; exact hx⟩ ∈
        effectiveNumericalCurveClasses Y.hom from
    this β.1 (by rw [← projectiveEffectiveCurveHomology_def]; exact β.2)
  intro x hx
  induction hx using AddSubmonoid.closure_induction with
  | mem x hx =>
    change IsOrientedProjectiveCurveImage Y x at hx
    rw [isOrientedProjectiveCurveImage_iff] at hx
    obtain ⟨C, hConnected, hSmooth, hProjective, f, c, hc, rfl⟩ := hx
    haveI : ConnectedSpace C.left := hConnected
    haveI : SmoothOfRelativeDimension 1 C.hom := hSmooth
    haveI : IsProjective C.hom := hProjective
    haveI : AlgebraicGeometry.IsNoetherian C.left :=
      TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType C.hom
    have hnum : numericalCurveClassOfMap Y.hom f.left ∈ effectiveNumericalCurveClasses Y.hom := by
      rw [numericalCurveClassOfMap_mk]
      letI : CompactSpace Y.left := QuasiCompact.compactSpace_of_compactSpace Y.hom
      let z : oneCycleGroup Y.left := stable_map_image_cycle.imageCycle f.left
      have hnn : ∀ y : Y.left, 0 ≤ z.1 y := by
        intro y
        rw [stable_map_image_cycle.imageCycle_apply, finsum_mem_def]
        refine finsum_nonneg ?_
        intro t
        by_cases ht : t ∈ ({t : C.left | f.left t = y ∧
            closure {t} ∈ irreducibleComponents C.left ∧ Order.height t = 1 ∧
            Order.height (f.left t) = 1} : Set C.left)
        · rw [Set.indicator_of_mem ht]
          exact Nat.cast_nonneg _
        · rw [Set.indicator_of_notMem ht]
      have hht : ∀ t : Y.left, z.1 t ≠ 0 → Order.height t = 1 :=
        (oneCycleGroup_mem_iff z.1).mp z.2
      have hfin : z.1.support.Finite := support_finite Y.left z
      letI : DecidableEq Y.left := Classical.decEq Y.left
      have hsingle (t : Y.left) (ht : Order.height t = 1) (n : ℤ) (y : Y.left) :
          (((curveEquivalence Y.left).symm
              (Finsupp.single (⟨t, ht⟩ : {p : Y.left // Order.height p = 1}) n)).1) y =
            if y = t then n else 0 := by
        classical
        simp only [curveEquivalence, LinearEquiv.symm_symm]
        erw [LinearEquiv.ofBijective_apply, Finsupp.lsum_single]
        change (Function.locallyFinsuppWithin.single t n) y = _
        rw [Function.locallyFinsuppWithin.single_apply]
      let ι := {p : Y.left // Order.height p = 1}
      letI : DecidableEq ι := Classical.decEq ι
      let carrier : Set ι := Subtype.val ⁻¹' z.1.support
      have hpre : carrier.Finite := by
        refine Set.Finite.preimage (f := Subtype.val) (s := z.1.support) ?_ hfin
        intro x _ y _ hxy
        exact Subtype.ext hxy
      haveI : DecidablePred (· ∈ carrier) := Classical.decPred _
      let s := hpre.toFinset
      let basis (p : ι) : oneCycleGroup Y.left :=
        (curveEquivalence Y.left).symm (Finsupp.single p (z.1 p.1))
      have hscale (p : ι) :
          basis p = (z.1 p.1) • (curveEquivalence Y.left).symm (Finsupp.single p 1) := by
        have hsingle_smul :
            Finsupp.single p (z.1 p.1) = (z.1 p.1) • Finsupp.single p (1 : ℤ) := by
          apply Eq.symm
          rw [Finsupp.smul_single]
          apply congrArg (fun t => Finsupp.single p t)
          rw [zsmul_eq_mul, mul_one]
          exact Int.cast_id
        dsimp only [basis]
        rw [hsingle_smul, map_smul]
      have hdecomp : z = ∑ p ∈ s, basis p := by
        apply Subtype.ext
        ext y
        have hsumy (g : ι → oneCycleGroup Y.left) (t : Finset ι) :
            ((∑ p ∈ t, g p).1 y) = ∑ p ∈ t, (g p).1 y := by
          induction t using Finset.induction with
          | empty =>
            rw [Finset.sum_empty, Finset.sum_empty, AddSubgroup.coe_zero]
            rfl
          | insert a t ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, AddSubgroup.coe_add,
              Function.locallyFinsuppWithin.coe_add, Pi.add_apply, ih]
        rw [hsumy]
        have hval : ∀ p ∈ s, (basis p).1 y = if y = p.1 then z.1 p.1 else 0 := by
          intro p hp
          exact hsingle p.1 p.2 (z.1 p.1) y
        rw [Finset.sum_congr rfl hval]
        by_cases hy : Order.height y = 1
        · let p0 : ι := ⟨y, hy⟩
          have hrewrite : ∀ p ∈ s, (if y = p.1 then z.1 p.1 else 0) =
              if p = p0 then z.1 y else 0 := by
            intro p hp
            by_cases hpy : y = p.1
            · have hp0 : p = p0 := Subtype.ext hpy.symm
              calc
                (if y = p.1 then z.1 p.1 else 0) = z.1 p.1 := ite_eq_left hpy
                _ = z.1 y := by rw [hpy]
                _ = (if p = p0 then z.1 y else 0) := by rw [ite_eq_left hp0]
            · have hp0 : p ≠ p0 := fun h => hpy (congrArg Subtype.val h).symm
              rw [ite_eq_right hpy, ite_eq_right hp0]
          rw [Finset.sum_congr rfl hrewrite, Finset.sum_ite_eq']
          by_cases hp : p0 ∈ s
          · rw [ite_eq_left hp]
          · have hz0 : z.1 y = 0 := by
              by_contra hne
              have hp0 : p0 ∈ s := by
                rw [Set.Finite.mem_toFinset, Set.mem_preimage, Function.mem_support]
                simpa [p0] using hne
              exact hp hp0
            rw [ite_eq_right hp, hz0]
        · have hz0 : z.1 y = 0 := by
            by_contra hne
            exact hy (hht y hne)
          have hzero : ∀ p ∈ s, (if y = p.1 then z.1 p.1 else 0) = 0 := by
            intro p hp
            have hney : y ≠ p.1 := by
              intro h
              exact hy (h ▸ p.2)
            rw [ite_eq_right hney]
          rw [Finset.sum_eq_zero hzero, hz0]
      change (QuotientAddGroup.mk'
          (⨅ L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left,
            (oneCyclePairing Y.hom L).ker) z) ∈
        effectiveNumericalCurveClasses Y.hom
      rw [hdecomp, map_sum]
      have hterm (p : ι) :
          (QuotientAddGroup.mk' (⨅ L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left,
              (oneCyclePairing Y.hom L).ker)) (basis p) ∈
            effectiveNumericalCurveClasses Y.hom := by
        rw [hscale p, map_zsmul]
        have hn : 0 ≤ z.1 p.1 := hnn p.1
        rw [← Int.toNat_of_nonneg hn, natCast_zsmul]
        have hbase :
            (QuotientAddGroup.mk' (⨅ L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left,
                (oneCyclePairing Y.hom L).ker))
              ((curveEquivalence Y.left).symm (Finsupp.single p 1)) ∈
              effectiveNumericalCurveClasses Y.hom := by
          rw [QuotientAddGroup.mk'_apply]
          exact curveCycle_mem_effectiveNumericalCurveClasses Y.hom p.1 p.2
        exact (AddSubmonoid.nsmul_mem _ hbase) (z.1 p.1).toNat
      induction s using Finset.induction with
      | empty =>
        rw [Finset.sum_empty]
        exact AddSubmonoid.zero_mem _
      | insert a t ha ih =>
        rw [Finset.sum_insert ha]
        exact AddSubmonoid.add_mem _ (hterm a) ih
    rw [integralToNumericalCurveClass_apply_generator Y C f c hc]
    exact hnum
  | zero =>
    show integralToNumericalCurveClass Y (0 : ↥(projectiveEffectiveCurveHomology Y)) ∈
      effectiveNumericalCurveClasses Y.hom
    rw [map_zero]
    exact AddSubmonoid.zero_mem _
  | add x y _hx _hy ihx ihy =>
    show integralToNumericalCurveClass Y
        ((⟨x, by rw [projectiveEffectiveCurveHomology_def]; exact _hx⟩ +
          ⟨y, by rw [projectiveEffectiveCurveHomology_def]; exact _hy⟩ :
          ↥(projectiveEffectiveCurveHomology Y))) ∈
      effectiveNumericalCurveClasses Y.hom
    rw [map_add]
    exact AddSubmonoid.add_mem _ ihx ihy

end HodgeAtoms
