module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_effective_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.o1_euler_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing_public.oneCyclePairing.api
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
import HodgeAtoms.Nodes.«def».iritani.master_effective_degree.numerical_degree
import HodgeAtoms.Nodes.«def».iritani.master_effective_degree.line_dual_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_numerical_pairing_kernel.master_infinity_restriction_kernel.line_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_strict_fiber_projective_line_is_curve
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import TauCeti.AlgebraicGeometry.LineBundle.Degree

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid
open TauCeti.AlgebraicGeometry (LineBundleClass)
open scoped MonObj

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] ULift.algebra'

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "P1" => ProjectiveSpace (Fin 2) S

/-- The degree of the dual line bundle of the infinity point on the projective
line equals the hyperplane degree. -/
theorem masterEndpoint_degree_eq
    (hEnd : ((scalingActionEndpoint (B := S) (1 : Fin 2)).left.ker).IsEffectiveCartier)
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf P1)
    (hL : Nonempty
      (L.obj ≅
        (Scheme.Modules.pullback
          (Limits.pullback.snd (Limits.terminal.from S)
            (Limits.terminal.from
              (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)))))).obj
          (Proj.twistingSheaf
            (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)) 1)))
    (β : oneCycleGroup P1 ⧸
      (⨅ M : TauCeti.AlgebraicGeometry.InvertibleSheaf P1,
        (oneCyclePairing (ProjectiveSpace.toBase (Fin 2) S) M).ker)) :
    degreeOnNumericalQuotient (ProjectiveSpace.toBase (Fin 2) S)
        hEnd.toInvertibleSheaf.dual β =
      degreeOnNumericalQuotient (ProjectiveSpace.toBase (Fin 2) S) L β := by
  letI : (P1).Over (Spec (.of ℂ)) := ⟨ProjectiveSpace.toBase (Fin 2) S⟩
  haveI : (P1).IsCurveOver ℂ :=
    BlowupCoefficientRings.blowupStrictFiberProjectiveLineIsCurve (K := ℂ)
  haveI : SmoothOfRelativeDimension 1 (P1 ↘ Spec (.of ℂ)) :=
    projective_space_smooth_relative_dimension 1
  obtain ⟨m, hm⟩ := masterProjectiveLine_degree_eq_mul_eulerDegree β
  have h1 : hEnd.toInvertibleSheaf.eulerDegree ℂ = -1 := by
    have h := endpointIdeal_eulerDegree hEnd
    refine Eq.trans ?_ h
    refine (LineBundleClass.eulerDegree_mk ℂ _).symm.trans ?_
    refine Eq.trans ?_ (LineBundleClass.eulerDegree_mk ℂ _)
    exact congrArg (LineBundleClass.eulerDegree ℂ)
      ((LineBundleClass.pullback_mk (𝟙 P1) hEnd.toInvertibleSheaf).symm.trans
        (LineBundleClass.pullback_id _)).symm
  have h2 : hEnd.toInvertibleSheaf.dual.eulerDegree ℂ = 1 :=
    projectiveLine_eulerDegree_dual_of_eq_neg_one _ h1
  rw [hm, hm, h2, projectiveLineCanonicalO1EulerDegree L hL]

end HodgeAtoms
