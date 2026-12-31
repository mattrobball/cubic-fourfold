module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.pairing_on_curve
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_strict_fiber_projective_line_is_curve
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality

public noncomputable section

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry (InvertibleSheaf LineBundleClass)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] ULift.algebra'

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "P1" => ProjectiveSpace (Fin 2) S

/-- The generic point of an integral scheme of dimension one has height one. -/
theorem height_genericPoint_eq_one_of_topologicalKrullDim (Y : Scheme) [IsIntegral Y]
    (h : topologicalKrullDim Y = 1) : Order.height (genericPoint Y) = 1 := by
  have hkrull : Order.krullDim Y = 1 := by
    rw [← topologicalKrullDim_eq_krullDim Y, h]
  let _ : OrderTop Y :=
    { top := genericPoint Y
      le_top := fun y => genericPoint_specializes y }
  have hcoe : (Order.height (⊤ : Y) : WithBot ℕ∞) = Order.krullDim Y :=
    Order.height_top_eq_krullDim
  rw [hkrull] at hcoe
  exact WithBot.coe_injective (show (Order.height (⊤ : Y) : WithBot ℕ∞) = ((1 : ℕ∞) : WithBot ℕ∞) by
    simpa using hcoe)

/-- On a numerical curve class of the complex projective line, the degree of an invertible
sheaf is a fixed integer multiple, depending only on the class, of its Euler degree. -/
theorem masterProjectiveLine_degree_eq_mul_eulerDegree
    (β : oneCycleGroup P1 ⧸
      (⨅ M : InvertibleSheaf P1,
        (oneCyclePairing (ProjectiveSpace.toBase (Fin 2) S) M).ker)) :
    letI : (P1).Over (Spec (.of ℂ)) := ⟨ProjectiveSpace.toBase (Fin 2) S⟩
    ∃ m : ℤ, ∀ M : InvertibleSheaf P1,
      degreeOnNumericalQuotient (ProjectiveSpace.toBase (Fin 2) S) M β =
        m * M.eulerDegree ℂ := by
  classical
  letI : (P1).Over (Spec (.of ℂ)) := ⟨ProjectiveSpace.toBase (Fin 2) S⟩
  obtain ⟨hGeom, hcompact, L', hL'iso, hUnique, hdeg1, hKbot, eQ, heQ, heQ1, _heff⟩ :=
    projectiveLineNumericalStatement
  haveI : IsIntegral P1 := hGeom.1
  haveI : (P1).IsCurveOver ℂ :=
    BlowupCoefficientRings.blowupStrictFiberProjectiveLineIsCurve (K := ℂ)
  haveI : SmoothOfRelativeDimension 1 (ProjectiveSpace.toBase (Fin 2) S) :=
    projective_space_smooth_relative_dimension 1
  have hgen : Order.height (genericPoint P1) = 1 :=
    height_genericPoint_eq_one_of_topologicalKrullDim P1
      (TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
        (ProjectiveSpace.toBase (Fin 2) S))
  let c : oneCycleGroup P1 :=
    (curveEquivalence P1).symm (Finsupp.single ⟨genericPoint P1, hgen⟩ 1)
  let g₀ : oneCycleGroup P1 ⧸
      (⨅ M : InvertibleSheaf P1,
        (oneCyclePairing (ProjectiveSpace.toBase (Fin 2) S) M).ker) :=
    QuotientAddGroup.mk' _ c
  have hγ : β = (eQ β) • g₀ := by
    apply eQ.injective
    have h1 : eQ g₀ = 1 := heQ1 ⟨genericPoint P1, hgen⟩
    rw [map_zsmul, h1, zsmul_one, Int.cast_id]
  refine ⟨eQ β, fun M => ?_⟩
  have h2 : degreeOnNumericalQuotient (ProjectiveSpace.toBase (Fin 2) S) M g₀ =
      M.eulerDegree ℂ := by
    refine (degreeOnNumericalQuotient_mk (ProjectiveSpace.toBase (Fin 2) S) M c).trans ?_
    refine (oneCyclePairing_single_eq_eulerDegree (ProjectiveSpace.toBase (Fin 2) S) M
      (genericPoint P1) hgen P1 (𝟙 P1) (Category.id_comp _) rfl).trans ?_
    refine (LineBundleClass.eulerDegree_mk ℂ _).symm.trans ?_
    refine (congrArg (LineBundleClass.eulerDegree ℂ)
      ((LineBundleClass.pullback_mk (𝟙 P1) M).symm.trans
        (LineBundleClass.pullback_id _))).trans ?_
    exact LineBundleClass.eulerDegree_mk ℂ M
  conv_lhs => rw [hγ]
  rw [map_zsmul, h2, smul_eq_mul]

end HodgeAtoms
