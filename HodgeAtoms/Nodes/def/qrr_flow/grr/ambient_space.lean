module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.represented_class
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild4_public.projectiveSpace_fin_isIntegral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.bounded_degree_finiteness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_point_image_cycle_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.projective_has_ample_invertible_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.energy_apply.api
import HodgeAtoms.Nodes.def.general_analytic_line_bundle_of_invertible_sheaf
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans Classical

namespace HodgeAtoms

open Stack

set_option backward.isDefEq.respectTransparency false

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (effectiveNumericalCurveClasses degreeOnNumericalQuotient degreeOnNumericalQuotient_mk
    positiveEnergyOnEffectiveNumericalClasses smoothProjectiveComplexVariety_isGrothendieckProjective)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
  (oneCyclePairing)

local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
set_option quotPrecheck false in
local notation "pf(" j "," β ")" =>
  IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map j) β

/-- A smooth projective complex variety is a closed subvariety of a projective space. -/
theorem qrrFlowGRRAmbient_exists (F : SmoothProjectiveComplexVariety) :
    ∃ (A : SmoothProjectiveComplexVariety) (m : ℕ) (j : F.over ⟶ A.over),
      Nonempty (A.over ≅ Over.mk (ProjectiveSpace.toBase (Fin (m+1)) (Spec (CommRingCat.of ℂ)))) ∧
        IsClosedImmersion j.left := by
  obtain ⟨P⟩ := (inferInstance : IsProjective F.structureMap).nonempty_presentation
  haveI : IsIntegral (_root_.ProjectiveSpace (Fin (P.ambientDimension + 1))
      (Spec (CommRingCat.of ℂ))) :=
    TwistInvariance.projectiveSpace_fin_isIntegral ℂ P.ambientDimension
  haveI : SmoothOfRelativeDimension P.ambientDimension
      (ProjectiveSpace.toBase (Fin (P.ambientDimension + 1)) (Spec (CommRingCat.of ℂ))) :=
    projective_space_smooth_relative_dimension P.ambientDimension
  haveI : Smooth (ProjectiveSpace.toBase (Fin (P.ambientDimension + 1))
      (Spec (CommRingCat.of ℂ))) :=
    SmoothOfRelativeDimension.smooth P.ambientDimension _
  haveI : IsProjective (ProjectiveSpace.toBase (Fin (P.ambientDimension + 1))
      (Spec (CommRingCat.of ℂ))) :=
    ⟨⟨{ ambientDimension := P.ambientDimension
        immersion := 𝟙 _
        immersion_toBase := by simp }⟩⟩
  refine ⟨{ scheme := _root_.ProjectiveSpace (Fin (P.ambientDimension + 1))
              (Spec (CommRingCat.of ℂ))
            structureMap := ProjectiveSpace.toBase _ _ },
    P.ambientDimension,
    Over.homMk P.immersion P.immersion_toBase,
    ⟨Iso.refl _⟩, P.isClosedImmersion⟩

/-- A degree on a projective space is a sum of two degrees of stable maps in finitely many ways. -/
theorem qrrFlowGRRAmbient_splittings (A : SmoothProjectiveComplexVariety) (m : ℕ)
    (hA : Nonempty (A.over ≅
      Over.mk (ProjectiveSpace.toBase (Fin (m+1)) (Spec (CommRingCat.of ℂ))))) (d : H₂(A)) :
    ∃ S : Finset (H₂(A) × H₂(A)), ∀ x, x ∈ S ↔ x.1 + x.2 = d ∧
      (∃ c, x.1 ∈ representedStableMapHomologyClasses A.over c) ∧
      (∃ c, x.2 ∈ representedStableMapHomologyClasses A.over c) := by
  classical
  let hd := Smooth.exists_smoothOfRelativeDimension A.structureMap
  let : SmoothOfRelativeDimension hd.choose A.over.hom := hd.choose_spec
  let : T2Space (ComplexPoint A.over) :=
    ComplexPoint.t2Space_of_pair_mem_affineOpen A.over (fun z w =>
      ProjectiveSpace.Presentation.pair_mem_affineOpen
        (Classical.choice (AlgebraicGeometry.IsProjective.nonempty_presentation (f := A.over.hom))) z w)
  let : SecondCountableTopology (ComplexPoint A.over) :=
    generalAnalyticLineBundle_finite_type_second_countable A.over
  have hP := smoothProjectiveComplexVariety_isGrothendieckProjective A
  let : A.scheme.Over (Spec (.of ℂ)) := ⟨A.structureMap⟩
  let : IsGrothendieckProjective (A.scheme ↘ Spec (.of ℂ)) := hP
  obtain ⟨L, hL⟩ := projectiveHasAmpleInvertibleSheaf ℂ A.scheme
  let point := Over.mk (𝟙 (Spec (.of ℂ)))
  have hpoint : LocallyOfFiniteType point.hom :=
    inferInstanceAs (LocallyOfFiniteType (𝟙 (Spec (.of ℂ))))
  have hPnn : ∀ (c : effectiveNumericalCurveClasses A.structureMap) (β : H₂(A)),
      β ∈ representedStableMapHomologyClasses A.over c →
      0 ≤ ((TopCat.of (ComplexPoint A.over)).integralKronecker 2
        (((TopCat.of (ComplexPoint A.over)).integralCohomologyEquiv 2).symm
          ((HodgeAtoms.cochainModelComparison ℤ (TopCat.of (ComplexPoint A.over)) 2).hom
            (HodgeAtoms.algebraicLineBundleFirstChernClass A.over hd.choose L)))
        (HodgeAtoms.IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint A.over)) 2 β)) := by
    intro c β hβ
    obtain ⟨n, F, hF⟩ := hβ
    have hdegree : oneCyclePairing A.structureMap L
        (markedMapPointImageCycle A.structureMap F.toStableMap.obj) =
        degreeOnNumericalQuotient A.structureMap L c.1 := by
      have hdmk := degreeOnNumericalQuotient_mk A.structureMap L
        (markedMapPointImageCycle A.structureMap F.toStableMap.obj)
      have hF' : QuotientAddGroup.mk'
          (⨅ B : TauCeti.AlgebraicGeometry.InvertibleSheaf A.scheme,
            (oneCyclePairing A.structureMap B).ker)
          (markedMapPointImageCycle A.structureMap F.toStableMap.obj) = c.1 := hF
      rw [hF'] at hdmk
      exact hdmk.symm
    have hpair := stableMapPointImageCycle_pairing A.over hd.choose L F
    have heq : ((TopCat.of (ComplexPoint A.over)).integralKronecker 2
        (((TopCat.of (ComplexPoint A.over)).integralCohomologyEquiv 2).symm
          ((HodgeAtoms.cochainModelComparison ℤ (TopCat.of (ComplexPoint A.over)) 2).hom
            (HodgeAtoms.algebraicLineBundleFirstChernClass A.over hd.choose L)))
        (HodgeAtoms.IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint A.over)) 2 β)) =
        degreeOnNumericalQuotient A.structureMap L c.1 :=
      hpair.symm.trans hdegree
    rw [heq]
    by_cases hc : c = 0
    · have hc1 : c.1 = 0 := by simp [hc]
      simp [hc1]
    · have hpos := positiveEnergyOnEffectiveNumericalClasses A L hP hL c hc
      rw [energyOnEffectiveNumericalClasses_apply] at hpos
      exact_mod_cast hpos.le
  have hPadd : ∀ β γ : H₂(A),
      ((TopCat.of (ComplexPoint A.over)).integralKronecker 2
        (((TopCat.of (ComplexPoint A.over)).integralCohomologyEquiv 2).symm
          ((HodgeAtoms.cochainModelComparison ℤ (TopCat.of (ComplexPoint A.over)) 2).hom
            (HodgeAtoms.algebraicLineBundleFirstChernClass A.over hd.choose L)))
        (HodgeAtoms.IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint A.over)) 2 (β + γ))) =
      ((TopCat.of (ComplexPoint A.over)).integralKronecker 2
        (((TopCat.of (ComplexPoint A.over)).integralCohomologyEquiv 2).symm
          ((HodgeAtoms.cochainModelComparison ℤ (TopCat.of (ComplexPoint A.over)) 2).hom
            (HodgeAtoms.algebraicLineBundleFirstChernClass A.over hd.choose L)))
        (HodgeAtoms.IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint A.over)) 2 β)) +
      ((TopCat.of (ComplexPoint A.over)).integralKronecker 2
        (((TopCat.of (ComplexPoint A.over)).integralCohomologyEquiv 2).symm
          ((HodgeAtoms.cochainModelComparison ℤ (TopCat.of (ComplexPoint A.over)) 2).hom
            (HodgeAtoms.algebraicLineBundleFirstChernClass A.over hd.choose L)))
        (HodgeAtoms.IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint A.over)) 2 γ)) := by
    intro β γ
    simp only [map_add]
  have hfin := (boundedDegreeFiniteness A hP hd.choose L hL
    ((((TopCat.of (ComplexPoint A.over)).integralKronecker 2
      (((TopCat.of (ComplexPoint A.over)).integralCohomologyEquiv 2).symm
        ((HodgeAtoms.cochainModelComparison ℤ (TopCat.of (ComplexPoint A.over)) 2).hom
          (HodgeAtoms.algebraicLineBundleFirstChernClass A.over hd.choose L)))
      (HodgeAtoms.IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint A.over)) 2 d)) : ℤ) : ℝ)).2
  have hpairfin : ({x : H₂(A) × H₂(A) | x.1 + x.2 = d ∧
      (∃ c, x.1 ∈ representedStableMapHomologyClasses A.over c) ∧
      (∃ c, x.2 ∈ representedStableMapHomologyClasses A.over c)}).Finite := by
    refine (hfin.prod hfin).subset ?_
    intro x hx
    obtain ⟨hsum, ⟨c1, h1⟩, ⟨c2, h2⟩⟩ := hx
    have hnn1 := hPnn c1 x.1 h1
    have hnn2 := hPnn c2 x.2 h2
    have hsumP : ((TopCat.of (ComplexPoint A.over)).integralKronecker 2
        (((TopCat.of (ComplexPoint A.over)).integralCohomologyEquiv 2).symm
          ((HodgeAtoms.cochainModelComparison ℤ (TopCat.of (ComplexPoint A.over)) 2).hom
            (HodgeAtoms.algebraicLineBundleFirstChernClass A.over hd.choose L)))
        (HodgeAtoms.IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint A.over)) 2 x.1)) +
      ((TopCat.of (ComplexPoint A.over)).integralKronecker 2
        (((TopCat.of (ComplexPoint A.over)).integralCohomologyEquiv 2).symm
          ((HodgeAtoms.cochainModelComparison ℤ (TopCat.of (ComplexPoint A.over)) 2).hom
            (HodgeAtoms.algebraicLineBundleFirstChernClass A.over hd.choose L)))
        (HodgeAtoms.IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint A.over)) 2 x.2)) =
      ((TopCat.of (ComplexPoint A.over)).integralKronecker 2
        (((TopCat.of (ComplexPoint A.over)).integralCohomologyEquiv 2).symm
          ((HodgeAtoms.cochainModelComparison ℤ (TopCat.of (ComplexPoint A.over)) 2).hom
            (HodgeAtoms.algebraicLineBundleFirstChernClass A.over hd.choose L)))
        (HodgeAtoms.IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint A.over)) 2 d)) := by
      rw [← hPadd x.1 x.2, hsum]
    refine ⟨?_, ?_⟩
    · obtain ⟨n, F, hF⟩ := h1
      refine ⟨⟨point, hpoint, n, 𝟙 point, ⟨F⟩⟩, ?_⟩
      have hle : ((TopCat.of (ComplexPoint A.over)).integralKronecker 2
          (((TopCat.of (ComplexPoint A.over)).integralCohomologyEquiv 2).symm
            ((HodgeAtoms.cochainModelComparison ℤ (TopCat.of (ComplexPoint A.over)) 2).hom
              (HodgeAtoms.algebraicLineBundleFirstChernClass A.over hd.choose L)))
          (HodgeAtoms.IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint A.over)) 2 x.1)) ≤
        ((TopCat.of (ComplexPoint A.over)).integralKronecker 2
          (((TopCat.of (ComplexPoint A.over)).integralCohomologyEquiv 2).symm
            ((HodgeAtoms.cochainModelComparison ℤ (TopCat.of (ComplexPoint A.over)) 2).hom
              (HodgeAtoms.algebraicLineBundleFirstChernClass A.over hd.choose L)))
          (HodgeAtoms.IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint A.over)) 2 d)) := by
        omega
      exact_mod_cast hle
    · obtain ⟨n, F, hF⟩ := h2
      refine ⟨⟨point, hpoint, n, 𝟙 point, ⟨F⟩⟩, ?_⟩
      have hle : ((TopCat.of (ComplexPoint A.over)).integralKronecker 2
          (((TopCat.of (ComplexPoint A.over)).integralCohomologyEquiv 2).symm
            ((HodgeAtoms.cochainModelComparison ℤ (TopCat.of (ComplexPoint A.over)) 2).hom
              (HodgeAtoms.algebraicLineBundleFirstChernClass A.over hd.choose L)))
          (HodgeAtoms.IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint A.over)) 2 x.2)) ≤
        ((TopCat.of (ComplexPoint A.over)).integralKronecker 2
          (((TopCat.of (ComplexPoint A.over)).integralCohomologyEquiv 2).symm
            ((HodgeAtoms.cochainModelComparison ℤ (TopCat.of (ComplexPoint A.over)) 2).hom
              (HodgeAtoms.algebraicLineBundleFirstChernClass A.over hd.choose L)))
          (HodgeAtoms.IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint A.over)) 2 d)) := by
        omega
      exact_mod_cast hle
  refine ⟨hpairfin.toFinset, fun x => ?_⟩
  rw [hpairfin.mem_toFinset]
  simp only [Set.mem_ofPred_eq]

end HodgeAtoms
