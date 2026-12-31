module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.hodge_algebraic
public import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.hodge_classes_pullback
public import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.fourfold_cycle_transport_of_iso.complex_point_rational_cap
public import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.fourfold_cycle_transport_of_iso.complex_point_rational_cap.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.dec
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.dec.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.complex_chart_tau_orientation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild3
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.exceptional_hodge_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.exceptional_hodge_morphism.decomposition_hodge_map.cup_step_lof_mem
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.exceptional_hodge_morphism.decomposition_hodge_map.center_pullback_hodge_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.cycle_class_hodge.component_class_hodge.poincare_dual_pushforward_pairing.cup_cap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCup_one_gradedMonoid_mk
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.api.rational_naturality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.pullback_hodge_morphism.analytic_blowup_map.blowup_projectivity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.center_variety.smooth_connected_projective.closed_subscheme_projective
public import HodgeAtoms.Nodes.«def».iritani.master_exceptional_proj
public import HodgeAtoms.Nodes.Concepts.ComplexOrientedGysinPushforward
import HodgeAtoms.Nodes.Concepts.ComplexOrientedGysinPushforward.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.exceptional_divisor_smooth.exceptional_divisor_nonempty_integral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.blowup_integral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_exceptional_divisor_is_effective_cartier
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.exceptional_gysin_self_intersection.cartier_divisor_restricted_bundle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_classChild1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
import HodgeConjecture.Mathlib.Topology.KrullDimension
import Hironaka.Scheme.FiniteType
import StacksFrontier.AlgebraicGeometry.Blowup.Transform.Integral
import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.PointwiseDimension
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Cohomology
import Mathlib.Algebra.Module.ULift
public import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.blowup.exceptional_divisor_integral
import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.blowup.homology_vanishing

public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory
open AlgebraicTopology.Singular
open scoped DirectSum TensorProduct Manifold ContDiff

namespace HodgeAtoms

theorem blowupExceptional_zero
    (V : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral V.left]
    [IsProjective V.hom] [Smooth V.hom] [SmoothOfRelativeDimension 4 V.hom]
    (C : V.left.IdealSheafData) (r : ℕ)
    [AlgebraicGeometry.IsIntegral C.subscheme]
    [SmoothOfRelativeDimension (4 - r) (C.subschemeι ≫ V.hom)]
    (hr : 2 ≤ r) (hrn : r ≤ 4)
    [AlgebraicGeometry.IsIntegral (Over.mk (C.subschemeι ≫ V.hom)).left]
    [Smooth (Over.mk (C.subschemeι ≫ V.hom)).hom]
    [IsProjective (Over.mk (C.subschemeι ≫ V.hom)).hom]
    (β : Cohomology ℚ (TopCat.of (ComplexPoint (Over.mk (C.subschemeι ≫ V.hom)))) 2)
    (hβ : (1 : ℂ) ⊗ₜ[ℚ] (DirectSum.lof ℚ ℕ
      (fun k => (Cohomology ℚ (TopCat.of (ComplexPoint (Over.mk (C.subschemeι ≫ V.hom)))) k : Type)) 2 β) ∈
      (canonicalRationalHodgeStructure (Over.mk (C.subschemeι ≫ V.hom))).piece (1, 1)) :
    let YX : Over (Spec (CommRingCat.of ℂ)) := Over.mk V.hom
    let YZ : Over (Spec (CommRingCat.of ℂ)) := Over.mk (C.subschemeι ≫ V.hom)
    let YB : Over (Spec (CommRingCat.of ℂ)) := Over.mk (C.blowUpπ ≫ V.hom)
    let YD : Over (Spec (CommRingCat.of ℂ)) :=
      Over.mk (C.exceptionalDivisor.subschemeι ≫ C.blowUpπ ≫ V.hom)
    let jOver : YD ⟶ YB := Over.homMk C.exceptionalDivisor.subschemeι (by dsimp [YB, YD])
    let πOver : YD ⟶ YZ := masterExceptionalProj YX C
    letI : SmoothOfRelativeDimension 4 YB.hom :=
      AlgebraicGeometry.smoothOfRelativeDimension_blowUpπ_comp V.hom 4 r C hrn
    letI : Smooth YB.hom := SmoothOfRelativeDimension.smooth (n := 4) (f := YB.hom)
    letI : IsProjective YX.hom := by dsimp [YX]; infer_instance
    letI : IsProjective YB.hom := (HodgeAtoms.blowup_projectivity (X := YX) C).2
    letI : SmoothOfRelativeDimension 3 YD.hom :=
      AlgebraicGeometry.smoothOfRelativeDimension_exceptional V.hom 4 r C hrn
    letI : Smooth YD.hom := SmoothOfRelativeDimension.smooth (n := 3) (f := YD.hom)
    letI : IsProjective YD.hom :=
      HodgeAtoms.closedSubscheme_isProjective ℂ YB.hom C.exceptionalDivisor.subschemeι
    letI : AlgebraicGeometry.IsIntegral YD.left :=
      exceptionalDivisor_isIntegral V C r hr hrn
    let oriD := complexChartTauOrientation 3 (ComplexPoint YD)
    letI : ChartedSpace (Fin 6 → ℝ) (ComplexPoint YD) := oriD.choose
    let oD := oriD.choose_spec.choose
    let oriB := complexChartTauOrientation 4 (ComplexPoint YB)
    letI : ChartedSpace (Fin 8 → ℝ) (ComplexPoint YB) := oriB.choose
    let oB := oriB.choose_spec.choose
    let y0 : Cohomology ℚ (TopCat.of (ComplexPoint YD)) 2 :=
      cohomologyMap ℚ 2 (TopCat.ofHom (Point.continuousMap πOver)) β
    ((1 : ℂ) ⊗ₜ[ℚ] (DirectSum.lof ℚ ℕ
        (fun k => (Cohomology ℚ (TopCat.of (ComplexPoint YD)) k : Type)) 2 y0) ∈
      (canonicalRationalHodgeStructure YD).piece (1, 1)) ∧
    blowupDecompositionExceptional V.hom 4 r C hr hrn 0 4 (by norm_num) β =
      complexOrientedGysinPushforwardNat ℚ 6 8 (ComplexPoint YD) (ComplexPoint YB)
        oD oB (TopCat.ofHom (Point.continuousMap jOver)) 2 4 rfl y0 ∧
    homologyMap ℚ 4 (TopCat.ofHom (Point.continuousMap πOver))
      (complexPointRationalCap YD 3 2 (by decide)
        ((cochainModelComparison ℚ (TopCat.of (ComplexPoint YD)) 2).hom.hom y0)) = 0 := by
  intro YX YZ YB YD jOver πOver oriD oD oriB oB y0
  letI instYBdim : SmoothOfRelativeDimension 4 YB.hom :=
    AlgebraicGeometry.smoothOfRelativeDimension_blowUpπ_comp V.hom 4 r C hrn
  letI instYBsmooth : Smooth YB.hom := SmoothOfRelativeDimension.smooth (n := 4) (f := YB.hom)
  letI instYXproj : IsProjective YX.hom := by dsimp [YX]; infer_instance
  letI instYBproj : IsProjective YB.hom := (HodgeAtoms.blowup_projectivity (X := YX) C).2
  letI instYDdim : SmoothOfRelativeDimension 3 YD.hom :=
    AlgebraicGeometry.smoothOfRelativeDimension_exceptional V.hom 4 r C hrn
  letI instYDsmooth : Smooth YD.hom := SmoothOfRelativeDimension.smooth (n := 3) (f := YD.hom)
  letI instYDproj : IsProjective YD.hom :=
    HodgeAtoms.closedSubscheme_isProjective ℂ YB.hom C.exceptionalDivisor.subschemeι
  letI instYDint : AlgebraicGeometry.IsIntegral YD.left :=
    exceptionalDivisor_isIntegral V C r hr hrn
  letI chartD : ChartedSpace (Fin 6 → ℝ) (ComplexPoint YD) := oriD.choose
  letI chartB : ChartedSpace (Fin 8 → ℝ) (ComplexPoint YB) := oriB.choose
  refine ⟨?_, ?_, ?_⟩
  · have hy0_def : y0 = cohomologyMap ℚ 2 (TopCat.ofHom (Point.continuousMap πOver)) β := rfl
    have hstep := (centerPullbackHodgeMorphism πOver).1 (1, 1)
    have hmem : ((1 : ℂ) ⊗ₜ[ℚ] (DirectSum.lof ℚ ℕ
        (fun k => (Cohomology ℚ (TopCat.of (ComplexPoint YZ)) k : Type)) 2 β)) ∈
        (canonicalRationalHodgeStructure YZ).piece (1, 1) := hβ
    refine hstep (Submodule.mem_map.mpr ⟨(1 : ℂ) ⊗ₜ[ℚ] (DirectSum.lof ℚ ℕ
      (fun k => (Cohomology ℚ (TopCat.of (ComplexPoint YZ)) k : Type)) 2 β), hmem, ?_⟩)
    simp only [LinearMap.baseChange_tmul, DirectSum.lmap_lof, hy0_def]
  · have hcup_id : ∀ (T : TopCat.{0})
        (P : T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2)
        (a : T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2),
        T.singularCup ℚ (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℚ ℚ)).inv
          (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℚ ℚ)).hom 0 2 2 rfl
          ((singularCohomologyCupPower T (K := ℚ) P).1 0) a = a := by
      intro T P a
      rw [show (singularCohomologyCupPower T (K := ℚ) P).1 0 =
          (T.singularCochainComplex (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ)).homologyπ 0
            (T.constSingularCocycle ℚ (𝟙 _)) from (singularCohomologyCupPower T (K := ℚ) P).2.1]
      have h := HodgeAtoms.singularCup_one_gradedMonoid_mk T ℚ a
      simp only [GradedMonoid.mk] at h
      injection h with _ hval
    have hdec : blowupDecompositionExceptional V.hom 4 r C hr hrn 0 4 (by norm_num) β =
        complexOrientedGysinPushforwardNat ℚ 6 8 (ComplexPoint YD) (ComplexPoint YB)
          oD oB (TopCat.ofHom (Point.continuousMap jOver)) 2
          ((((2 : ℕ) : ℤ) - (((6 : ℕ) : ℤ) - ((8 : ℕ) : ℤ))).toNat)
          (by norm_num) y0 := by
      rw [blowupDecompositionExceptional_eq V.hom 4 r C hr hrn 0 4 (by norm_num)]
      dsimp only []
      dsimp only [YX, YD, YB, YZ, jOver, πOver, oD, oB, y0, oriD, oriB]
      norm_num
      simp only [Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd]
      have hm0 : (0 : ℤ) ≤ ((2 : ℕ) : ℤ) := by norm_num
      have ht0 : (0 : ℤ) ≤ ((2 : ℕ) : ℤ) - (((2 * (4 - 1) : ℕ) : ℤ) - ((2 * 4 : ℕ) : ℤ)) := by norm_num
      simp only [complexOrientedGysinPushforward, dite_eq_left hm0, dite_eq_left ht0]
      have hcomp_symm : ∀ (T : TopCat.{0}) (j : ℕ) (x : Cohomology ℚ T j),
          (ModuleCat.Hom.hom (HomologicalComplex.homologyMap
              (Classical.choose (betti_hc_cochain_comparison ℚ) T).hom j))
            ((ModuleCat.Hom.hom (HomologicalComplex.homologyMap
              (Classical.choose (betti_hc_cochain_comparison ℚ) T).inv j)) x) = x := by
        intro T j x
        let e := Classical.choose (betti_hc_cochain_comparison ℚ) T
        have h1 : HomologicalComplex.homologyMap e.hom j =
            (HomologicalComplex.homologyMapIso e j).hom :=
          HomologicalComplex.homologyMapIso_hom e j
        have h2 : HomologicalComplex.homologyMap e.inv j =
            (HomologicalComplex.homologyMapIso e j).inv :=
          HomologicalComplex.homologyMapIso_inv e j
        rw [h1, h2]
        change (HomologicalComplex.homologyMapIso e j).toLinearEquiv
            ((HomologicalComplex.homologyMapIso e j).toLinearEquiv.symm x) = x
        exact LinearEquiv.apply_symm_apply _ _
      simp only [CategoryTheory.eqToHom_refl, LinearMap.comp_apply, ModuleCat.hom_id,
        LinearMap.id_apply, hcup_id, hcomp_symm]
      simp only [Int.toNat_natCast]
    exact hdec
  · have h6 : 2 * 3 - 2 * 2 + 2 * 2 = 2 * 3 := by norm_num
    let TD := TopCat.of (ComplexPoint YD)
    let TZ := TopCat.of (ComplexPoint YZ)
    let c : Homology ℚ TD 6 :=
      cast (congrArg (fun i => (Homology ℚ TD i : Type)) h6.symm) (rationalFundamentalClass 3 YD)
    have hcap : complexPointRationalCap YD 3 2 (by decide)
        ((cochainModelComparison ℚ TD 2).hom.hom y0) =
        standardCapCohomologyLinear ℚ TD 2 4 y0 c := by
      have hstd := complexPointRationalCap_eq_standardCap YD 3 2 (by decide) h6
        ((cochainModelComparison ℚ TD 2).hom.hom y0)
      have hcancel : (cochainModelComparison ℚ TD 2).symm.toLinearEquiv.toLinearMap
          ((cochainModelComparison ℚ TD 2).hom.hom y0) = y0 := by
        rw [← CategoryTheory.Iso.toLinearEquiv_symm,
          ← CategoryTheory.Iso.toLinearEquiv_apply (cochainModelComparison ℚ TD 2)]
        exact LinearEquiv.symm_apply_apply _ _
      calc complexPointRationalCap YD 3 2 (by decide)
            ((cochainModelComparison ℚ TD 2).hom.hom y0)
          = standardCapCohomologyLinear ℚ TD 2 4
              ((cochainModelComparison ℚ TD 2).symm.toLinearEquiv.toLinearMap
                ((cochainModelComparison ℚ TD 2).hom.hom y0))
              (cast (congrArg (fun i => (Homology ℚ (TopCat.of (ComplexPoint YD)) i : Type)) h6.symm)
                (rationalFundamentalClass 3 YD)) := hstd
        _ = standardCapCohomologyLinear ℚ TD 2 4 y0 c := by rw [hcancel]
    have hnat := AlgebraicTopology.Singular.standardCapCohomologyLinear_naturality
      (R := ℚ) (X := TD) (Y := TZ) (f := TopCat.ofHom (Point.continuousMap πOver))
      (p := 2) (q := 4) (alpha := β) (c := c)
    rw [hcap]
    change homologyMap ℚ 4 (TopCat.ofHom (Point.continuousMap πOver))
      (standardCapCohomologyLinear ℚ TD 2 4
        (cohomologyMap ℚ 2 (TopCat.ofHom (Point.continuousMap πOver)) β) c) = 0
    rw [hnat]
    have hzero6 : homologyMap ℚ 6 (TopCat.ofHom (Point.continuousMap πOver)) c = 0 := by
      haveI : SmoothOfRelativeDimension (4 - r) YZ.hom :=
        (inferInstance : SmoothOfRelativeDimension (4 - r) (C.subschemeι ≫ V.hom))
      have h := singularHomology_eq_zero_of_dim YZ (4 - r) 6 (by omega)
      exact h (homologyMap ℚ 6 (TopCat.ofHom (Point.continuousMap πOver)) c)
    rw [hzero6]
    exact (standardCapCohomologyLinear ℚ TZ 2 4 β).map_zero

end HodgeAtoms
