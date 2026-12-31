module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.top_chern_forces_zero.chern_operators.chern_cap_pow
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_fundamental_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.integral_coefficient_map
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeAtoms.Nodes.«def».chow.closed_subscheme_cycle
public import HodgeAtoms.Nodes.«def».proper_degree_of_zero_cycles_public.properDegreeOfZeroCycles
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.bidegree_projection.charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.chern_pairing_to_chow_degree.cap_pow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.chern_pairing_to_chow_degree.coeff_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.grassmannian_integration.flag_pushforward.projective_space_top_intersection.chow_degree_comparison.zero_cycle_degree_trace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.grassmannian_integration.flag_pushforward.projective_space_top_intersection.chow_degree_comparison.chern_cap_cycle_class.compatible
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.grassmannian_integration.flag_pushforward.projective_space_top_intersection.chow_degree_comparison.chern_cap_cycle_class.fundamental_class
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.constant_dimension_rational_chern

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory AlgebraicTopology
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open scoped TensorProduct

namespace HodgeAtoms

/-- On a smooth projective integral complex scheme of dimension `N`, the top power of the
rational first Chern class of an invertible sheaf `L`, evaluated on the rational fundamental
class, is the degree of the zero-cycle class `c₁(L)^N ∩ [Y]`. -/
theorem topChernPower_kronecker_eq_degree (N : ℕ) (Y : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral Y.left] [IsProjective Y.hom]
    [SmoothOfRelativeDimension N Y.hom] [IsLocallyNoetherian Y.left]
    [IsProper (Y.left ↘ Spec (CommRingCat.of ℂ))]
    [T2Space (ComplexPoint Y)] [SecondCountableTopology (ComplexPoint Y)]
    (L : InvertibleSheaf Y.left) :
    haveI := L.property
    ((TopCat.of (ComplexPoint Y)).singularKronecker (R := ModuleCat.of ℚ ℚ)
        (M := ModuleCat.of ℚ ℚ) ℚ (2 * N)
        ((singularCohomologyCupPower (TopCat.of (ComplexPoint Y))
          ((integralCoefficientMap (TopCat.of (ComplexPoint Y)) 2).hom
            ((cochainModelComparison ℤ (TopCat.of (ComplexPoint Y)) 2).hom
              (algebraicLineBundleFirstChernClass Y N L)))).1 N)).hom
        (rationalFundamentalClass N Y) =
      (((HodgeAtoms.Chow.properDegreeOfZeroCycles ℂ Y.left).1
        (ChernOperators.chernCapPow ℂ L.obj N 0
          (cycleClass (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 Y.left) ((0 : ℤ) + N)))) : ℤ) :
        ℚ) := by
  have hI := L.property
  have hSm : Smooth Y.hom := SmoothOfRelativeDimension.smooth N Y.hom
  have hSep : Y.left.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← Limits.terminal.comp_from Y.hom]; infer_instance
  let T : TopCat := TopCat.of (ComplexPoint Y)
  let c : T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2 :=
    rationalAlgebraicLineBundleFirstChernClass Y hSep L
  have hc : c = (integralCoefficientMap T 2).hom
      ((cochainModelComparison ℤ T 2).hom (algebraicLineBundleFirstChernClass Y N L)) :=
    rationalFirstChern_eq_of_constantDimension Y N hSep L
  let fund (k : ℤ) : ChowGroup Y.left k :=
    cycleClass (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 Y.left) k)
  -- The fundamental class is the cycle class of the whole variety.
  have hDim : topologicalKrullDim Y.left = (N : WithBot ℕ∞) := by
    rw [Scheme.topologicalKrullDim_eq_orderKrullDim]
    exact SmoothOfRelativeDimension.orderKrullDim_eq_complex (f := Y.hom) (d := N)
  have hFund : projectiveCycleClass Y (N : ℤ) ((1 : ℚ) ⊗ₜ[ℤ] fund (N : ℤ)) =
      rationalFundamentalClass N Y := by
    have h1 := integralCycleClass_genericPoint Y N
      (genericPoint_mem_pointsOfDimension_of_smooth Y N)
    rw [integralCycleClass_apply] at h1
    refine Eq.trans ?_ h1
    exact congrArg (fun z => projectiveCycleClass Y (N : ℤ) ((1 : ℚ) ⊗ₜ[ℤ] cycleClass z))
      (BidegProj.hFundSingle N hDim)
  -- Insert the unit class and shift the degree by zero.
  have hShift : ∀ (m : ℕ) (_ : N = m) (h : 2 * N + 2 * 0 = 2 * m),
      (T.singularKronecker (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) ℚ (2 * N)
          ((singularCohomologyCupPower T c).1 N)).hom
          (projectiveCycleClass Y (N : ℤ) ((1 : ℚ) ⊗ₜ[ℤ] fund (N : ℤ))) =
        (T.singularKronecker (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) ℚ (2 * m)
          (T.singularCup ℚ (λ_ _).inv (λ_ _).hom (2 * N) (2 * 0) (2 * m) h
            ((singularCohomologyCupPower T c).1 N)
            (T.singularCohomologyZeroOne (k := ℚ)))).hom
          (projectiveCycleClass Y (m : ℤ) ((1 : ℚ) ⊗ₜ[ℤ] fund (m : ℤ))) := by
    rintro _ rfl h
    exact (congrArg (fun u => (T.singularKronecker (R := ModuleCat.of ℚ ℚ)
      (M := ModuleCat.of ℚ ℚ) ℚ (2 * N) u).hom
        (projectiveCycleClass Y (N : ℤ) ((1 : ℚ) ⊗ₜ[ℤ] fund (N : ℤ))))
      (T.singularCup_singularCohomologyZeroOne_right (p := 2 * N) h
        ((singularCohomologyCupPower T c).1 N))).symm
  have hCast : ∀ (u v : ℤ) (huv : u = v),
      Eq.mp (congrArg (ChowGroup Y.left) huv) (fund u) = fund v := by
    rintro u _ rfl; rfl
  let z : ChowGroup Y.left 0 := ChernOperators.chernCapPow ℂ L.obj N 0 (fund ((0 : ℤ) + N))
  have hCap := ChernPairing.kronecker_cup_chernCapPow Y N hSep L N 0
    (T.singularCohomologyZeroOne (k := ℚ)) (fund ((0 + N : ℕ) : ℤ))
  have hCap' : (T.singularKronecker (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) ℚ (2 * (0 + N))
      (T.singularCup ℚ (λ_ _).inv (λ_ _).hom (2 * N) (2 * 0) (2 * (0 + N)) (by omega)
        ((singularCohomologyCupPower T c).1 N) (T.singularCohomologyZeroOne (k := ℚ)))).hom
        (projectiveCycleClass Y ((0 + N : ℕ) : ℤ) ((1 : ℚ) ⊗ₜ[ℤ] fund ((0 + N : ℕ) : ℤ))) =
      (T.singularKronecker (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) ℚ 0
        (T.singularCohomologyZeroOne (k := ℚ))).hom
        (projectiveCycleClass Y 0 ((1 : ℚ) ⊗ₜ[ℤ] z)) := by
    refine hCap.trans ?_
    rw [hCast _ (((0 : ℕ) : ℤ) + (N : ℤ)) (by push_cast; ring)]
    rfl
  -- The pairing of the unit class with a zero-cycle class is its degree.
  have hDeg : (T.singularKronecker (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) ℚ 0
        (T.singularCohomologyZeroOne (k := ℚ))).hom
        (projectiveCycleClass Y 0 ((1 : ℚ) ⊗ₜ[ℤ] z)) =
      (((HodgeAtoms.Chow.properDegreeOfZeroCycles ℂ Y.left).1 z : ℤ) : ℚ) := by
    apply (algebraMap ℚ ℂ).injective
    rw [← ChernPairing.changeQC_mixedKronecker T 0, ChernPairing.changeQC_zeroOne,
      zero_cycle_degree_trace Y ((1 : ℚ) ⊗ₜ[ℤ] z)]
    congr 1
    simp [HodgeAtoms.Chow.properDegreeOfZeroCycles]
  rw [← hc, ← hFund]
  exact ((hShift (0 + N) (Nat.zero_add N).symm (by omega)).trans hCap').trans hDeg

end HodgeAtoms
