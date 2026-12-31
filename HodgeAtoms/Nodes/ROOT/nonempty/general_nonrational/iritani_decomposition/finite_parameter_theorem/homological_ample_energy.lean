module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.homological_curve_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring.ample_curve_energy_public.AmpleRealDivisorClass
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.integral_to_numerical_curve_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.integral_to_numerical_finite_fiber
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.homological_curve_degree.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.coefficient_ring_domains.bounded_energy_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
import HodgeAtoms.Nodes.«def».ample_numerical_divisor_class.complex_homology_pairing.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_first_chern_class_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.pairing_eq_singular_kronecker
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.integral_complex_fundamental_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.curve_image_cycle_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_curve_classes.api.numericalCurveClassOfMap_mk
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.projective_effective_curve_homology.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.isReduced_of_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.irreducibleSpace_of_smooth_connectedSpace

public section

open CategoryTheory AlgebraicGeometry

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

/-- The ample energy on effective integral homology curve classes: the positive
real weighted sum of the homological degrees against the ample line bundles. -/
@[blueprint "homological_ample_energy"]
noncomputable def homologicalAmpleEnergy (Y : SmoothProjectiveComplexVariety)
    (ω : AmpleRealDivisorClass Y.scheme) :
    ↥(projectiveEffectiveCurveHomology Y.over) →+ ℝ where
  toFun β := ∑ i : Fin ω.count,
    ω.coefficient i *
      ((homologicalCurveDegree Y (ω.lineBundle i) β : ℤ) : ℝ)
  map_zero' := by simp
  map_add' := by
    intro β γ
    simp only [map_add, Int.cast_add, mul_add, Finset.sum_add_distrib]

/-- The ample-energy sublevels of effective integral homology curve classes
are finite. -/
@[blueprint "homological_ample_energy_finite_sublevel"]
theorem homologicalAmpleEnergy_finite_sublevel (Y : SmoothProjectiveComplexVariety)
    (ω : AmpleRealDivisorClass Y.scheme) (B : ℝ) :
    {β : ↥(projectiveEffectiveCurveHomology Y.over) |
      homologicalAmpleEnergy Y ω β < B}.Finite := by
  classical
  -- The homological degree against any invertible sheaf factors through the
  -- integral-to-numerical curve class map: both sides are additive, so it
  -- suffices to check an oriented projective curve image class.
  have hdeg : ∀ (L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
      (β : ↥(projectiveEffectiveCurveHomology Y.over)),
      homologicalCurveDegree Y L β =
        degreeOnNumericalQuotient Y.structureMap L
          (integralToNumericalCurveClass Y.over β) := by
    intro L β
    suffices key : ∀ x (hx : x ∈ AddSubmonoid.closure
          {γ | IsOrientedProjectiveCurveImage Y.over γ}),
        homologicalCurveDegree Y L
            ⟨x, by rw [projectiveEffectiveCurveHomology_def]; exact hx⟩ =
          degreeOnNumericalQuotient Y.structureMap L
            (integralToNumericalCurveClass Y.over
              ⟨x, by rw [projectiveEffectiveCurveHomology_def]; exact hx⟩) from
      key β.1 (by rw [← projectiveEffectiveCurveHomology_def]; exact β.2)
    intro x hx
    induction hx using AddSubmonoid.closure_induction with
    | mem x hx =>
      change IsOrientedProjectiveCurveImage Y.over x at hx
      rw [isOrientedProjectiveCurveImage_iff] at hx
      obtain ⟨C, hConnected, hSmooth, hProjective, f, c, hc, rfl⟩ := hx
      haveI : ConnectedSpace C.left := hConnected
      haveI : SmoothOfRelativeDimension 1 C.hom := hSmooth
      haveI : IsProjective C.hom := hProjective
      haveI : AlgebraicGeometry.IsNoetherian C.left :=
        TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType C.hom
      haveI : SecondCountableTopology (ComplexPoint C) :=
        generalAnalyticLineBundle_finite_type_second_countable C
      haveI : T2Space (ComplexPoint C) :=
        ComplexPoint.t2Space_of_pair_mem_affineOpen C (fun z w =>
          ProjectiveSpace.Presentation.pair_mem_affineOpen
            (Classical.choice
              (AlgebraicGeometry.IsProjective.nonempty_presentation
                (f := C.hom))) z w)
      haveI : SecondCountableTopology (ComplexPoint Y.over) :=
        generalAnalyticLineBundle_finite_type_second_countable Y.over
      haveI : T2Space (ComplexPoint Y.over) :=
        ComplexPoint.t2Space_of_pair_mem_affineOpen Y.over (fun z w =>
          ProjectiveSpace.Presentation.pair_mem_affineOpen
            (Classical.choice
              (AlgebraicGeometry.IsProjective.nonempty_presentation
                (f := Y.over.hom))) z w)
      -- The numerical side is the Euler degree of the pulled-back sheaf.
      haveI : AlgebraicGeometry.Smooth C.hom :=
        AlgebraicGeometry.SmoothOfRelativeDimension.smooth (n := 1) C.hom
      haveI : AlgebraicGeometry.IsReduced C.left := isReduced_of_smooth C.hom
      haveI : IrreducibleSpace C.left :=
        irreducibleSpace_of_smooth_connectedSpace C.hom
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
      haveI : AlgebraicGeometry.IsProper (Y.over.left ↘ Spec (.of ℂ)) :=
        inferInstanceAs (AlgebraicGeometry.IsProper Y.over.hom)
      have hRHS : degreeOnNumericalQuotient Y.structureMap L
            (integralToNumericalCurveClass Y.over
              ⟨IntegralKronecker.integralHomologyMap 2
                  (TopCat.ofHom (Point.continuousMap f))
                  ((IntegralKronecker.homologyComparison
                    (TopCat.of (ComplexPoint C)) 2).symm c),
                by rw [projectiveEffectiveCurveHomology_def]
                   exact AddSubmonoid.subset_closure
                     (isOrientedProjectiveCurveImage_mk Y.over C hConnected hSmooth
                       hProjective f c hc)⟩) =
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj
            L).eulerDegree ℂ := by
        have hgen : integralToNumericalCurveClass Y.over
              ⟨IntegralKronecker.integralHomologyMap 2
                  (TopCat.ofHom (Point.continuousMap f))
                  ((IntegralKronecker.homologyComparison
                    (TopCat.of (ComplexPoint C)) 2).symm c),
                by rw [projectiveEffectiveCurveHomology_def]
                   exact AddSubmonoid.subset_closure
                     (isOrientedProjectiveCurveImage_mk Y.over C hConnected hSmooth
                       hProjective f c hc)⟩ =
            numericalCurveClassOfMap Y.over.hom f.left :=
          integralToNumericalCurveClass_apply_generator Y.over C f c hc
        rw [hgen, numericalCurveClassOfMap_mk]
        exact (degreeOnNumericalQuotient_mk Y.over.hom L _).trans
          (curveImageCyclePairing C.left Y.over.left f.left f.w L)
      have hLHS : homologicalCurveDegree Y L
            ⟨IntegralKronecker.integralHomologyMap 2
                (TopCat.ofHom (Point.continuousMap f))
                ((IntegralKronecker.homologyComparison
                  (TopCat.of (ComplexPoint C)) 2).symm c),
              by rw [projectiveEffectiveCurveHomology_def]
                 exact AddSubmonoid.subset_closure
                   (isOrientedProjectiveCurveImage_mk Y.over C hConnected hSmooth
                     hProjective f c hc)⟩ =
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj
            L).eulerDegree ℂ := by
        have hc0 : c =
            Classical.choose (ExistsUnique.exists
              (integral_complex_fundamental_class 1 C)) :=
          (integral_complex_fundamental_class 1 C).unique hc
            (Classical.choose_spec (ExistsUnique.exists
              (integral_complex_fundamental_class 1 C)))
        have hnat := IntegralKronecker.pairing_naturality 2
          (TopCat.ofHom (Point.continuousMap f))
          (algebraicLineBundleFirstChernClass Y.over
            (TopologicalSpace.dim Y.scheme) L)
          ((IntegralKronecker.homologyComparison
            (TopCat.of (ComplexPoint C)) 2).symm c)
        rw [homologicalCurveDegree_apply,
          NumericalDivisorClass.complexHomologyPairing_mk, ← hnat,
          algebraicLineBundleFirstChernClass_pullback C Y.over 1
            (TopologicalSpace.dim Y.scheme) f L,
          IntegralKronecker.pairing_eq_singularKronecker]
        have hcomp : IntegralKronecker.homologyComparison
              (TopCat.of (ComplexPoint C)) 2
              ((IntegralKronecker.homologyComparison
                (TopCat.of (ComplexPoint C)) 2).symm c) = c := by
          simp
        rw [hcomp, hc0]
        exact normalizedCurveDegree C _
      exact hLHS.trans hRHS.symm
    | zero =>
      show homologicalCurveDegree Y L (0 : ↥(projectiveEffectiveCurveHomology Y.over)) =
          degreeOnNumericalQuotient Y.structureMap L
            (integralToNumericalCurveClass Y.over
              (0 : ↥(projectiveEffectiveCurveHomology Y.over)))
      simp
    | add x y hx hy ihx ihy =>
      show homologicalCurveDegree Y L
            ((⟨x, by rw [projectiveEffectiveCurveHomology_def]; exact hx⟩ +
              ⟨y, by rw [projectiveEffectiveCurveHomology_def]; exact hy⟩ :
              ↥(projectiveEffectiveCurveHomology Y.over))) =
          degreeOnNumericalQuotient Y.structureMap L
            (integralToNumericalCurveClass Y.over
              ((⟨x, by rw [projectiveEffectiveCurveHomology_def]; exact hx⟩ +
                ⟨y, by rw [projectiveEffectiveCurveHomology_def]; exact hy⟩ :
                ↥(projectiveEffectiveCurveHomology Y.over))))
      rw [map_add, map_add, map_add, ihx, ihy]
  -- Hence the homological ample energy factors through the numerical class.
  have hfact : ∀ β : ↥(projectiveEffectiveCurveHomology Y.over),
      homologicalAmpleEnergy Y ω β =
        ampleCurveEnergy Y.structureMap ω
          (integralToNumericalCurveClass Y.over β) := by
    intro β
    have hE1 : homologicalAmpleEnergy Y ω β =
        ∑ i : Fin ω.count, ω.coefficient i *
          ((homologicalCurveDegree Y (ω.lineBundle i) β : ℤ) : ℝ) := rfl
    have hE2 : ampleCurveEnergy Y.structureMap ω
          (integralToNumericalCurveClass Y.over β) =
        ∑ i : Fin ω.count, ω.coefficient i *
          ((degreeOnNumericalQuotient Y.structureMap (ω.lineBundle i)
            (integralToNumericalCurveClass Y.over β) : ℤ) : ℝ) := rfl
    rw [hE1, hE2]
    exact Finset.sum_congr rfl fun i _ => by rw [hdeg (ω.lineBundle i) β]
  -- The numerical sublevel is finite, and each fibre over it is finite.
  have hP := smoothProjectiveComplexVariety_isGrothendieckProjective Y
  have hnum := boundedAmpleEnergySupport Y hP ω B
  refine Set.Finite.subset
    (hnum.biUnion fun ν _ => integralToNumericalCurveClass_finite_fiber Y ν) ?_
  intro β hβ
  have hνmem : (⟨integralToNumericalCurveClass Y.over β,
      integralToNumericalCurveClass_mem_effective Y.over β⟩ :
        effectiveNumericalCurveClasses Y.structureMap) ∈
      {ν : effectiveNumericalCurveClasses Y.structureMap |
        ampleCurveEnergy Y.structureMap ω ν.1 ≤ B} := by
    show ampleCurveEnergy Y.structureMap ω
        (integralToNumericalCurveClass Y.over β) ≤ B
    rw [← hfact β]
    exact hβ.le
  exact Set.mem_biUnion hνmem rfl

end HodgeAtoms
