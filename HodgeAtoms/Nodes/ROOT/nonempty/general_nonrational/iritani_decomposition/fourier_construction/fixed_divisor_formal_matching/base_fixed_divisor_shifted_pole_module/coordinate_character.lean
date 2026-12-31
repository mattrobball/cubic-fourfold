module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinates.character_components
public import HodgeAtoms.Nodes.«def».iritani.master_degree_two_character.fibre_curve_coords
public import HodgeAtoms.Nodes.«def».iritani.master_blowup.curve_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.fundamental_solution_novikov_qde
import HodgeAtoms.Nodes.«def».iritani.master_blowup.curve_equiv.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.lambda_directions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.base_fixed_divisor_shifted_pole_module.fibre_character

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

/-- The Novikov character is the master numerical character evaluated on the
ordinary coordinate of the curve. -/
theorem master_equivariant_character_of_coordinate
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    let W := masterBlowup X.over I
    letI : IsProjective W.hom := (masterBlowupStableMapTarget X I).2.2
    letI : IsProper ((masterBlowupCentre X.over I).blowUpπ ≫ (X.over ⊗ Pline).hom) :=
      masterBlowup_blowUpπ_comp_hom_isProper X.over I
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    letI : MulAction ℂˣ (ComplexPoint W) := masterTargetMulAction g
    letI : ContinuousSMul ℂˣ (ComplexPoint W) := masterTarget_continuousSMul g
    let lat := equivariantCurveLattice ℂ X.over I r hr hcodim _ g
    let e := (masterCurveCoordinates X.over I r hr hcodim g).trans
      (MasterCurveCoordinate.finAddEquiv _)
    ∀ (ξ : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W) 2)
      (d : effectiveNumericalCurveClasses W.hom),
      equivariantDegreeTwoCharacter (masterEquivariantTarget X I) ξ d =
        masterNumericalCharacter W ξ (masterNumericalPairingKernel X.over I r hr hcodim g ξ)
          (e.symm (lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val))) := by
  intro W
  let : IsProjective W.hom := (masterBlowupStableMapTarget X I).2.2
  let : IsProper ((masterBlowupCentre X.over I).blowUpπ ≫ (X.over ⊗ Pline).hom) :=
    masterBlowup_blowUpπ_comp_hom_isProper X.over I
  let := masterTargetMulAction g
  let := masterTarget_continuousSMul g
  let : MulAction ℂˣ (ComplexPoint W) := masterTargetMulAction g
  let : ContinuousSMul ℂˣ (ComplexPoint W) := masterTarget_continuousSMul g
  intro lat e ξ d
  let χ := masterNumericalCharacter W ξ (masterNumericalPairingKernel X.over I r hr hcodim g ξ)
  let j := (lat.1.2.1).comp (masterBlowupCurveEquiv X.over I).toAddMonoidHom
  refine equivariantDegreeTwoCharacter_eq_of_fibre_curves (masterEquivariantTarget X I) ξ
    (masterNumericalPairingKernel X.over I r hr hcodim g ξ)
    (χ.comp (e.symm.toAddMonoidHom.comp j)) ?_ d
  intro C _ _ _ _ f
  change χ (e.symm (lat.1.2.1 (masterBlowupCurveEquiv X.over I
    (numericalCurveClassOfMap W.hom f.left)))) = χ (masterFibreCurveClass W C f)
  apply congrArg χ
  apply e.symm_apply_eq.mpr
  rw [masterBlowupCurveEquiv_numericalCurveClassOfMap X.over I C.left f.left]
  have hp := masterFibreCurveClass_pack X.over I r hr hcodim g C f
  change _ = MasterCurveCoordinate.finAddEquiv _
    (masterCurveCoordinates X.over I r hr hcodim g (masterFibreCurveClass W C f))
  rw [hp]
  apply Prod.ext rfl
  funext i
  fin_cases i
  · rfl
  · rfl
  · exact (equivariantCurveLattice_lambda_directions ℂ X.over I r hr hcodim _ g).2 _

end HodgeAtoms
