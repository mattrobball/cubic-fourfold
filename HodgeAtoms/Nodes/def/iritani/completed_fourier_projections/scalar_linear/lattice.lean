module

public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_substitution_coordinates
import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections.scalar_linear.assembly_abs

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj BigOperators
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.BlowupCoefficientRings
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I

local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

/-- The two shift vectors are not zero. -/
theorem masterFourierShiftVectors_ne_zero (N : Type*) [AddCommGroup N] :
    ((0, ![0, 0, 1]) : N × (Fin 3 → ℤ)) ≠ 0 ∧ ((0, ![0, 1, -1]) : N × (Fin 3 → ℤ)) ≠ 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h2 := congrFun (congrArg Prod.snd h) 2
    change (1 : ℤ) = 0 at h2
    exact one_ne_zero h2
  · have h2 := congrFun (congrArg Prod.snd h) 1
    change (1 : ℤ) = 0 at h2
    exact one_ne_zero h2

/-- The ramification index times the weight of the root variable is `2 - 2 r`. -/
theorem ramificationIndex_mul_rootWeight (r : ℕ) (hr : (2 : ℤ) ≤ (r : ℤ)) :
    (ramificationIndex (r : ℤ) hr : ℤ) * (if Even (r : ℤ) then -2 else -1) = -2 * (r : ℤ) + 2 := by
  by_cases hr2 : Even (r : ℤ)
  · have hs' : (ramificationIndex (r : ℤ) hr : ℤ) = (r : ℤ) - 1 := by
      unfold ramificationIndex
      rw [if_pos hr2]
      exact Int.toNat_of_nonneg (by omega)
    rw [if_pos hr2, hs']
    ring
  · have hs' : (ramificationIndex (r : ℤ) hr : ℤ) = 2 * ((r : ℤ) - 1) := by
      unfold ramificationIndex
      rw [if_neg hr2]
      exact Int.toNat_of_nonneg (by omega)
    rw [if_neg hr2, hs']
    ring

/-- The substitution of the chamber variables in the root variables preserves the weight. -/
theorem masterFourierSubstitution_weight (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) (l : N₁[X.over] × (Fin 3 → ℤ)) :
    (equivariantCurveLattice ℂ X.over I r hr codimension _ g).1.2.2.2
        ((blowupSubstitutionCoordinates N₁[X.over]
          (ramificationIndex (r : ℤ) (by exact_mod_cast hr))).1 l) +
      (blowupSubstitutionCoordinates N₁[X.over]
          (ramificationIndex (r : ℤ) (by exact_mod_cast hr))).2 l *
        (if Even (r : ℤ) then -2 else -1) =
      (equivariantCurveLattice ℂ X.over I r hr codimension _ g).1.2.2.2 l :=
  haveI : IsProjective X.over.hom := X.projective
  haveI : IsProper X.over.hom := inferInstance
  scalarLinear_hlam_abs (D := degreeOnNumericalQuotient X.over.hom _)
    (ramificationIndex_mul_rootWeight r (by exact_mod_cast hr))
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) l

end HodgeAtoms
