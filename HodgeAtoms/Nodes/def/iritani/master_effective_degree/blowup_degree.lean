module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.BlowUpSequence.SmoothCenter
public import Hironaka.Scheme.BlowUp.BlowUpAlong
public import HodgeAtoms.Nodes.Concepts.SmoothConnectedClosedSubvariety.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.tangent_determinant
public import HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward_public.properNumericalCurvePushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.fixed_degree_determines_exceptional_intersection

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.grading_of_curve_monomials
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring (actualNovikovGrading)
open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward (properNumericalCurvePushforward)

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)

/-- The first Chern degree of the blowup of a smooth projective variety `P` in a smooth centre
of codimension `r`: twice the degree on `P` of the pushed forward class minus `2 (r - 1)` times
the intersection number with the exceptional divisor. -/
theorem actualNovikovGrading_blowUp
    (P : Over S) [IsIntegral P.left] [Smooth P.hom] [IsProjective P.hom]
    (d r : ℕ) [hd : SmoothOfRelativeDimension d P.hom] (Z : P.left.IdealSheafData)
    [IsProper P.hom] [hπ : IsProper Z.blowUpπ] [hBl : IsProper (Z.blowUpπ ≫ P.hom)]
    [hBld : SmoothOfRelativeDimension d (Z.blowUpπ ≫ P.hom)]
    [hZd : SmoothOfRelativeDimension (d - r) (Z.subschemeι ≫ P.hom)]
    (hZ : SmoothConnectedClosedSubvariety P.hom Z.subschemeι (Z.subschemeι ≫ P.hom))
    (hr : 2 ≤ r) (hrd : r ≤ d)
    (β : effectiveNumericalCurveClasses (Z.blowUpπ ≫ P.hom)) :
    letI : P.left.Over (Spec (.of ℂ)) := ⟨P.hom⟩
    letI : SmoothOfRelativeDimension d (P.left ↘ Spec (.of ℂ)) :=
      inferInstanceAs (SmoothOfRelativeDimension d P.hom)
    haveI : IsProper (Over.mk (Z.blowUpπ ≫ P.hom)).hom := hBl
    haveI : SmoothOfRelativeDimension d (Over.mk (Z.blowUpπ ≫ P.hom)).hom := hBld
    actualNovikovGrading (Over.mk (Z.blowUpπ ≫ P.hom)) d β =
      2 * degreeOnNumericalQuotient P.hom (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.tangentDeterminant (R := ℂ) (X := P.left) d)
          (properNumericalCurvePushforward Z.blowUpπ rfl β.val) -
        2 * ((r : ℤ) - 1) * degreeOnNumericalQuotient (Z.blowUpπ ≫ P.hom)
          («ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf»
            Z.exceptionalDivisor
            ((Scheme.IdealSheafData.isEffectiveCartier_iff_isInvertible
              Z.exceptionalDivisor).mpr
              (Scheme.IdealSheafData.blowUp.isInvertible_comap_π Z))) β.val := by
  let Y : SmoothProjectiveComplexVariety := ⟨P.left, P.hom⟩
  let : SmoothOfRelativeDimension d Y.structureMap := hd
  let : SmoothOfRelativeDimension (d - r) (Z.subschemeι ≫ Y.structureMap) := hZd
  let : P.left.Over (Spec (.of ℂ)) := ⟨P.hom⟩
  let : IsProper (P.left ↘ Spec (.of ℂ)) := inferInstanceAs (IsProper P.hom)
  let : SmoothOfRelativeDimension d (P.left ↘ Spec (.of ℂ)) :=
    inferInstanceAs (SmoothOfRelativeDimension d P.hom)
  let : IsProper (Over.mk (Z.blowUpπ ≫ P.hom)).hom := hBl
  let : SmoothOfRelativeDimension d (Over.mk (Z.blowUpπ ≫ P.hom)).hom := hBld
  have hBlowup := (fixedDegreeDeterminesExceptionalIntersection Y d r Z hZ hr hrd
    (m := 0) (s := 0) (Nat.le_refl 0) (fun _ => 2) (fun _ => le_rfl) 0
    (actualNovikovGrading (Over.mk (Z.blowUpπ ≫ P.hom)) d β)).1 β
  simp only [map_zero, add_zero] at hBlowup
  have hbase (x : oneCycleGroup P.left ⧸
      (⨅ A : InvertibleSheaf P.left, (oneCyclePairing (P.left ↘ Spec (.of ℂ)) A).ker)) :
      gradingOfCurveMonomials (k := ℂ) (X := P.left) d 0 (x, 0) =
        2 * degreeOnNumericalQuotient P.hom (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.tangentDeterminant (R := ℂ) (X := P.left) d) x := by
    change 2 * degreeOnNumericalQuotient P.hom _ x + 4 * (0 : Fin 3 → ℤ) 0 +
      2 * 0 * (0 : Fin 3 → ℤ) 1 + 2 * (0 : Fin 3 → ℤ) 2 = _
    simp only [Pi.zero_apply, mul_zero, add_zero]
    rfl
  exact (hBlowup rfl).trans (congrArg₂ (fun a b : ℤ => a - b) (hbase _) rfl)

end HodgeAtoms
