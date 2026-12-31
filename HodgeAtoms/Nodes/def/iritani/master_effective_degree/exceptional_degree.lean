module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_effective_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.numerical_degree_tensor_additive
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf
public import Hironaka.Scheme.BlowUp.BlowUpAlong
public import Hironaka.Scheme.BlowUp.Glue.Global
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.sheaf_toModules_iso

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped MonObj

namespace HodgeAtoms

set_option quotPrecheck false

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" =>
  Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of ℂ)))

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  [IsProper (masterBlowup X.over I).hom]
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I
    ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)

/-- The degree of the dual deformation exceptional line bundle on a numerical
curve class of the master blowup equals its exceptional degree in the blowup
tangent degree formula for the centre. -/
theorem masterExceptionalDegree_eq :
    letI : IsProper ((masterBlowupCentre X.over I).blowUpπ ≫ (X.over ⊗ Pline).hom) :=
      masterBlowup_blowUpπ_comp_hom_isProper X.over I
    ∀ (hDef : (masterBlowupCentre X.over I).exceptionalDivisor.IsEffectiveCartier)
    (d : effectiveNumericalCurveClasses
      ((masterBlowupCentre X.over I).blowUpπ ≫ (X.over ⊗ Pline).hom)),
    degreeOnNumericalQuotient ((masterBlowupCentre X.over I).blowUpπ ≫ (X.over ⊗ Pline).hom)
        hDef.toInvertibleSheaf.dual d.val =
      degreeOnNumericalQuotient ((masterBlowupCentre X.over I).blowUpπ ≫ (X.over ⊗ Pline).hom)
        («ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf»
          (masterBlowupCentre X.over I).exceptionalDivisor
          ((Scheme.IdealSheafData.isEffectiveCartier_iff_isInvertible
            (masterBlowupCentre X.over I).exceptionalDivisor).mpr
            (Scheme.IdealSheafData.blowUp.isInvertible_comap_π
              (masterBlowupCentre X.over I)))) d.val := by
  intro hDef d
  let D := (masterBlowupCentre X.over I).exceptionalDivisor
  let L := «ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf»
    D ((Scheme.IdealSheafData.isEffectiveCartier_iff_isInvertible D).mpr
      (Scheme.IdealSheafData.blowUp.isInvertible_comap_π (masterBlowupCentre X.over I)))
  have eObj : hDef.toInvertibleSheaf.dual.obj ≅ L.obj :=
    eqToIso (by
      rw [TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj,
        Scheme.IdealSheafData.IsEffectiveCartier.toInvertibleSheaf_obj]) ≪≫
      SheafOfModules.dualIso (R := (masterBlowupCentre X.over I).blowUp.sheaf)
        (sheafToModulesIso D)
  haveI : IsProper ((masterBlowupCentre X.over I).blowUpπ ≫ (X.over ⊗ Pline).hom) :=
    masterBlowup_blowUpπ_comp_hom_isProper X.over I
  exact (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.numericalDegreeTensorAdditive
    ((masterBlowupCentre X.over I).blowUpπ ≫ (X.over ⊗ Pline).hom)).2.1 _ _
      ⟨ObjectProperty.isoMk _ eObj⟩ d.val

end HodgeAtoms
