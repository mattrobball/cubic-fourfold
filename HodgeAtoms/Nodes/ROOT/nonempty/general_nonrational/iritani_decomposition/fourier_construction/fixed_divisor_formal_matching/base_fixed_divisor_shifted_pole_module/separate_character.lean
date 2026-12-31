module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.fundamental_solution_novikov_qde
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.base_fixed_divisor_shifted_pole_module.coordinate_character
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_curve_coordinate_injective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.identity_limit_uniqueness.curve_separation

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.blowup_curve_coordinate_homomorphism

/-- A nonzero effective master curve admits a nonvanishing Novikov character. -/
theorem master_equivariant_character_separates
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    ∀ d : effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap, d ≠ 0 →
      ∃ ξ, equivariantDegreeTwoCharacter (masterEquivariantTarget X I) ξ d ≠ 0 := by
  let W := masterBlowup X.over I
  let : IsProjective W.hom := (masterBlowupStableMapTarget X I).2.2
  let : IsProper ((masterBlowupCentre X.over I).blowUpπ ≫ (X.over ⊗ Pline).hom) :=
    masterBlowup_blowUpπ_comp_hom_isProper X.over I
  let := masterTargetMulAction g
  let := masterTarget_continuousSMul g
  let : MulAction ℂˣ (ComplexPoint W) := masterTargetMulAction g
  let : ContinuousSMul ℂˣ (ComplexPoint W) := masterTarget_continuousSMul g
  intro d hd
  by_contra! h
  let lat := equivariantCurveLattice ℂ X.over I r hr hcodim _ g
  let e := (masterCurveCoordinates X.over I r hr hcodim g).trans
    (MasterCurveCoordinate.finAddEquiv _)
  let δ := masterBlowupCurveEquiv X.over I d.val
  have hz : lat.1.2.1 δ = 0 := by
    apply e.symm.injective
    rw [map_zero]
    refine masterNumericalCharacter_separates W
      (masterNumericalPairingKernel X.over I r hr hcodim g) _ fun ξ => ?_
    exact (master_equivariant_character_of_coordinate X I r hr hcodim g ξ d).symm.trans (h ξ)
  have he : lat.1.2.1 =
      (blowupCurveCoordinateHomomorphism ℂ X.over I r hr hcodim _ g).1 := by
    rw [(equivariantCurveLattice_coordinates ℂ X.over I r hr hcodim _ g).1]
    apply AddMonoidHom.ext
    intro a
    rw [coordinatesAndCurveMonomials_apply ℂ X.over I r hr hcodim _ g a,
      blowupCurveCoordinateHomomorphism_apply ℂ X.over I r hr hcodim _ g a]
  apply hd
  apply Subtype.ext
  apply (masterBlowupCurveEquiv X.over I).injective
  change δ = masterBlowupCurveEquiv X.over I 0
  rw [map_zero]
  apply BlowupCoefficientRings.blowupCurveCoordinate_injective ℂ X.over I r hr hcodim _ g
  rw [← he, hz, map_zero]

end HodgeAtoms
