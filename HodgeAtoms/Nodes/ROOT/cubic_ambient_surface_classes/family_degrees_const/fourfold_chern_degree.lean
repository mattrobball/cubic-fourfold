module

public import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.intersection_function
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.mixedKroneckerPairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.first_chern_class_additiveChild1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.top_chern_forces_zero.chern_operators.chern_cap_pow
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power
public import HodgeAtoms.Nodes.«def».proper_degree_of_zero_cycles_public.properDegreeOfZeroCycles
public import HodgeAtoms.Nodes.«def».chow.closed_subscheme_cycle
public import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.fourfold_cycle_transport_of_iso.complex_point_rational_cap
public import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.ChowDegree
import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.family_degrees_const.projective_cohomological_class_four_two.api
import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.intersection_function.api
import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.fourfold_cycle_transport_of_iso.poincare_duality_eq_cap
import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.fourfold_cycle_transport_of_iso.complex_point_rational_cap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.inclusion_gysin_equivariance
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_cohomology.closed_point_integral.projective_cohomological_class_cap_helpers.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.rational_integration.api.rationalIntegration_degreeComponent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_chern_euler_degree.serre_one_chern_pairing.rational_hodge_tau_ceti_kronecker_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.mixedKroneckerPairing.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.mixedKroneckerPairing_apply.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.grassmannian_integration.flag_pushforward.projective_space_top_intersection.chow_degree_comparison.zero_cycle_degree_trace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.chern_pairing_to_chow_degree.cap_pow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.chern_pairing_to_chow_degree.coeff_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.surface_hodge_rank.ample_class_cup_degree.intersection_cup_pairing.cap_degree
import HodgeAtoms.Nodes.«def».chow.closed_subscheme_cycle_integral
import TauCeti.AlgebraicGeometry.Chow.DivisorClass
import TauCeti.AlgebraicTopology.Cohomology.Cap.Kronecker
import TauCeti.AlgebraicTopology.Cohomology.DegreeZero

public section

open AlgebraicGeometry CategoryTheory AlgebraicTopology.Singular MonoidalCategory
open TauCeti.AlgebraicGeometry.Chow
open scoped TensorProduct

namespace HodgeAtoms

/-- The rational cap map on complex points agrees with TauCeti's singular cap linear map
against the rational fundamental class. -/
theorem complexPointRationalCap_eq_singularCapLinearMap
    (X : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral X.left]
    [IsLocallyNoetherian X.left] [IsProjective X.hom]
    [LocallyOfFiniteType (X.left ↘ Spec (CommRingCat.of ℂ))]
    (m : ℕ) [SmoothOfRelativeDimension m X.hom] [ConnectedSpace X.left]
    (k : ℕ) (hk : k ≤ m) :
    complexPointRationalCap X m k hk =
      (TopCat.of (ComplexPoint X)).singularCapLinearMap ℚ
        (Nat.sub_add_cancel (Nat.mul_le_mul_left 2 hk)) (rationalFundamentalClass m X) := by
  let ori := complexChartTauOrientation m (ComplexPoint X)
  let : ChartedSpace (Fin (2 * m) → ℝ) (ComplexPoint X) := ori.choose
  let o := ori.choose_spec.choose
  rw [complexPointRationalCap_eq, rationalFundamentalClass_eq_coeff]
  ext α
  exact Nodes.rationalCapWithFundamentalClass_eq_singularCapLinearMap (2 * m) (ComplexPoint X) o
    (2 * m - 2 * k) (2 * k) (Nat.sub_add_cancel (Nat.mul_le_mul_left 2 hk)) α

/-- The fourfold intersection pairing of a cohomological cycle class with a degree-four
cohomology class equals the mixed Kronecker pairing of the class with the homological cycle class. -/
theorem fourfoldIntersection_projectiveCohomologicalClass
    (X : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral X.left]
    [IsLocallyNoetherian X.left] [IsProjective X.hom]
    [LocallyOfFiniteType (X.left ↘ Spec (CommRingCat.of ℂ))]
    [Smooth X.hom] [SmoothOfRelativeDimension 4 X.hom] [ConnectedSpace X.left]
    (α : ℚ ⊗[ℤ] ChowGroup X.left 2)
    (β : (TopCat.of (ComplexPoint X)).singularCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 4) :
    fourfoldIntersection X (projectiveCohomologicalClass X 4 2 α) β =
      mixedKroneckerPairing ℚ (TopCat.of (ComplexPoint X)) 4 β
        (projectiveCycleClass X 2 α) := by
  let T : TopCat := TopCat.of (ComplexPoint X)
  let R : ModuleCat ℚ := ModuleCat.of ℚ ℚ
  let hk : 2 ≤ 4 := by decide
  have hCancel : ∀ x : T.singularCohomology R ℚ R 8,
      (cochainModelComparison ℚ T 8).hom ((cochainModelComparison ℚ T 8).inv x) = x :=
    fun x => ConcreteCategory.congr_hom (cochainModelComparison ℚ T 8).inv_hom_id x
  have hcup : fourfoldIntersection X (projectiveCohomologicalClass X 4 2 α) β =
      T.singularCupPairing ℚ (p := 4) (q := 4) (n := 8) rfl (rationalFundamentalClass 4 X)
        (projectiveCohomologicalClass X 4 2 α) β := by
    rw [fourfoldIntersection_apply, rationalIntegration_degreeComponent]
    have hcomp := rationalHodgeTauCetiKroneckerComparison T 8
      ((cochainModelComparison ℚ T 8).inv
        (T.singularCup ℚ (λ_ R).inv (λ_ R).hom 4 4 8 rfl
          (projectiveCohomologicalClass X 4 2 α) β))
      (rationalFundamentalClass 4 X)
    rw [hCancel] at hcomp
    exact hcomp.trans (TopCat.singularCupPairing_apply T ℚ (p := 4) (q := 4) (n := 8) rfl
      (rationalFundamentalClass 4 X) (projectiveCohomologicalClass X 4 2 α) β).symm
  rw [hcup, TopCat.singularCupPairing_eq_singularKronecker_singularCapLinearMap,
    projectiveCohomologicalClass_four_two,
    ← complexPointRationalCap_eq_singularCapLinearMap X 4 2 hk,
    ← smoothProjectivePoincareDuality_eq_cap X 4 2 hk]
  have hinv := (smoothProjectivePoincareDuality X 4 2 hk).symm_apply_apply
    (projectiveCycleClass X 2 α)
  change (T.singularKronecker (R := R) (M := R) ℚ 4 β).hom
    ((smoothProjectivePoincareDuality X 4 2 hk).symm
      ((smoothProjectivePoincareDuality X 4 2 hk) (projectiveCycleClass X 2 α))) = _
  rw [hinv]
  exact (mixedKroneckerPairing_rat_apply T 4 β (projectiveCycleClass X 2 α)).symm

/-- The fourfold intersection of a 2-cycle class with the square of the rational first Chern class
of a line bundle equals the rational proper degree of the twice-capped zero-cycle class. -/
theorem fourfoldIntersection_projectiveCohomologicalClass_cup_chernCapPow
    (X : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral X.left]
    [IsLocallyNoetherian X.left] [IsProjective X.hom]
    [Smooth X.hom] [SmoothOfRelativeDimension 4 X.hom]
    [ConnectedSpace X.left] [IsProper (X.left ↘ Spec (CommRingCat.of ℂ))]
    [T2Space (ComplexPoint X)] [SecondCountableTopology (ComplexPoint X)]
    (hSep : X.left.IsSeparated)
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf X.left)
    (γ : cyclesOfDimension X.left 2) :
    let T : TopCat := TopCat.of (ComplexPoint X)
    let h := rationalAlgebraicLineBundleFirstChernClass X hSep L
    let hsq := (singularCohomologyCupPower T h).1 2
    let α : ℚ ⊗[ℤ] ChowGroup X.left 2 := (1 : ℚ) ⊗ₜ[ℤ] cycleClass γ
    fourfoldIntersection X (projectiveCohomologicalClass X 4 2 α) hsq =
      (HodgeAtoms.Chow.properDegreeOfZeroCycles ℂ X.left).2
        ((1 : ℚ) ⊗ₜ[ℤ] (ChernOperators.chernCapPow ℂ L.obj 2 0
          (Eq.mp (congrArg (ChowGroup X.left) (zero_add ((2 : ℕ) : ℤ)).symm)
            (cycleClass γ)))) := by
  classical
  dsimp only
  let T : TopCat := TopCat.of (ComplexPoint X)
  let h := rationalAlgebraicLineBundleFirstChernClass X hSep L
  let hsq := (singularCohomologyCupPower T h).1 2
  let one := T.singularCohomologyZeroOne (k := ℚ)
  let γch : ChowGroup X.left ((0 + 2 : ℕ) : ℤ) := cycleClass γ
  let z0 : ChowGroup X.left 0 :=
    ChernOperators.chernCapPow ℂ L.obj 2 0
      (Eq.mp (congrArg (ChowGroup X.left) (show ((0 + 2 : ℕ) : ℤ) = (0 : ℤ) + 2 by omega)) γch)
  have hK := ChernPairing.kronecker_cup_chernCapPow X 4 hSep L 2 0 one γch
  have hone : T.singularCup ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv (λ_ (ModuleCat.of ℚ ℚ)).hom
      (2 * 2) (2 * 0) (2 * (0 + 2)) (by omega)
      ((singularCohomologyCupPower T h).1 2) one = hsq :=
    T.singularCup_singularCohomologyZeroOne_right (by omega) _
  rw [hone] at hK
  rw [fourfoldIntersection_projectiveCohomologicalClass X ((1 : ℚ) ⊗ₜ[ℤ] cycleClass γ) hsq]
  have hdeg : (T.singularKronecker (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) ℚ 0
      one).hom (projectiveCycleClass X 0 ((1 : ℚ) ⊗ₜ[ℤ] z0)) =
      (HodgeAtoms.Chow.properDegreeOfZeroCycles ℂ X.left).2 ((1 : ℚ) ⊗ₜ[ℤ] z0) := by
    apply (algebraMap ℚ ℂ).injective
    rw [← ChernPairing.changeQC_mixedKronecker T 0, ChernPairing.changeQC_zeroOne,
      zero_cycle_degree_trace X ((1 : ℚ) ⊗ₜ[ℤ] z0)]
  rw [mixedKroneckerPairing_rat_apply]
  exact hK.trans hdeg

/-- For a proper integral complex surface `Z` and an invertible sheaf `M`, the Stacks
self-intersection number `(M · M)` equals the proper degree of the twice-capped fundamental class. -/
theorem properDegree_chernCapPow_eq_intersectionNumber
    (Z : Scheme.{0}) [AlgebraicGeometry.IsIntegral Z] [IsLocallyNoetherian Z]
    [Z.Over (Spec (CommRingCat.of ℂ))]
    [IsProper (Z ↘ Spec (CommRingCat.of ℂ))]
    (hDim : topologicalKrullDim Z = 2)
    (M : Z.Modules)
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Z M]
    [Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.property M] :
    Stacks.AlgebraicGeometry.intersectionNumber ℂ (Z ↘ Spec (CommRingCat.of ℂ)) (𝟙 Z) 2 hDim.le
        (fun _ : Fin 2 => M) =
      (HodgeAtoms.Chow.properDegreeOfZeroCycles ℂ Z).1
        (ChernOperators.chernCapPow ℂ M 2 0
          (Eq.mp (congrArg (ChowGroup Z) (zero_add ((2 : ℕ) : ℤ)).symm)
            (cycleClass (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 Z) 2)))) := by
  classical
  let f : Z ⟶ Spec (CommRingCat.of ℂ) := Z ↘ Spec (CommRingCat.of ℂ)
  let a : cyclesOfDimension Z 2 := HodgeAtoms.Chow.closedSubschemeCycle (𝟙 Z) 2
  have hξ : genericPoint Z ∈ TauCeti.AlgebraicGeometry.Chow.pointsOfDimension Z ((2 : ℕ) : ℤ) :=
    (TauCeti.AlgebraicGeometry.Chow.mem_pointsOfDimension_iff_eq_genericPoint ℂ hDim).2 rfl
  have hcycle : a = ⟨Function.locallyFinsuppWithin.single (genericPoint Z) (1 : ℤ),
      HodgeAtoms.Chow.single_mem_cyclesOfDimension hξ⟩ := by
    simpa [a] using HodgeAtoms.Chow.closedSubschemeCycle_eq_single_genericPoint (𝟙 Z) 2 hDim
  have hmap : HodgeAtoms.Chow.StacksHomotopyBridge.tauCeti_chowEquiv f ((2 : ℕ) : ℤ) (cycleClass a) =
      QuotientAddGroup.mk' (Stacks.Chow.rationalEquivalences (Stacks.Chow.fieldChowSituation ℂ) f 2)
        (Stacks.Chow.cycleAssociatedToClosedSubscheme (Stacks.Chow.fieldChowSituation ℂ)
          f (𝟙 Z) 2) := by
    rw [hcycle]
    exact tauCeti_chowEquiv_genericPoint (k := ℂ) (X := Z) 2 hξ
  have hcap := capDegree_tauCeti_chowEquiv (k := ℂ) (X := Z) M 2 (cycleClass a)
  rw [hmap] at hcap
  rw [Stacks.AlgebraicGeometry.intersectionNumber_eq_chowDegree_iteratedFirstChernCap
    ℂ f (𝟙 Z) 2 hDim (fun _ : Fin 2 => M)]
  exact hcap

end HodgeAtoms
