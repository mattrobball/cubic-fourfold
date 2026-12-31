module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents
public import HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward_public.properNumericalCurvePushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_substitution_coordinates
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterDegenerationGeometryStandard
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.target.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_substitution_coordinates.api

/-!
The exponents of the curve classes of the source, the blowup and the center after the substitution
of the blowup coordinates, in the form in which the coefficient maps to the common ring read them.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj BigOperators
open HodgeAtoms.BlowupCoefficientRings
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward

namespace HodgeAtoms

set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (r : ℕ) (hr : 2 ≤ r)
  (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)

/-- The substituted exponent of a curve class of the source. -/
theorem finiteSlice_source_curve_exponent
    (β : effectiveNumericalCurveClasses X.over.hom) :
    let ex := masterFourierNovikovExponents X I r hr codimension g
    let sub := blowupSubstitutionCoordinates N₁[X.over]
      (ramificationIndex (r : ℤ) (by exact_mod_cast hr))
    sub.1 (ex.1 β) = (β.val, 0) ∧ sub.2 (ex.1 β) = 0 := by
  intro ex sub
  have hex : ex.1 β = (β.val, 0) := masterFourierNovikovExponents_fst_apply X I r hr codimension g β
  have h := blowupSubstitutionCoordinates_apply N₁[X.over]
    (ramificationIndex (r : ℤ) (by exact_mod_cast hr)) (β.val, 0)
  rw [hex]
  refine ⟨h.1.trans (Prod.ext rfl (funext fun i => ?_)), h.2.trans ?_⟩
  · fin_cases i <;> simp
  · simp

/-- The substituted exponent of a curve class of the blowup. -/
theorem finiteSlice_blowup_curve_exponent
    (g₀ : degenerationGeometry X.over I (standardProjectiveLineScalingAction S))
    (hg₀ : g₀ = masterDegenerationGeometryStandard g)
    [IsProper I.blowUpπ] [IsProper (I.blowUpπ ≫ X.over.hom)]
    (β : effectiveNumericalCurveClasses (smoothCenterBlowupVariety X I r hr codimension).over.hom) :
    let ex := masterFourierNovikovExponents X I r hr codimension g
    let sub := blowupSubstitutionCoordinates N₁[X.over]
      (ramificationIndex (r : ℤ) (by exact_mod_cast hr))
    sub.1 (ex.2.1 β) = (properNumericalCurvePushforward I.blowUpπ
        (rfl : I.blowUpπ ≫ X.over.hom = I.blowUpπ ≫ X.over.hom) β.val, 0) ∧
      sub.2 (ex.2.1 β) = (ramificationIndex (r : ℤ) (by exact_mod_cast hr) : ℤ) *
        degreeOnNumericalQuotient (smoothCenterBlowupVariety X I r hr codimension).over.hom
          g₀.ordinaryCartier.toInvertibleSheaf.dual β.val := by
  subst hg₀
  intro ex sub
  have hex := masterFourierNovikovExponents_blowup_apply X I r hr codimension g β
  dsimp only at hex
  have h := blowupSubstitutionCoordinates_apply N₁[X.over]
    (ramificationIndex (r : ℤ) (by exact_mod_cast hr)) (ex.2.1 β)
  have h2 : (ex.2.1 β).2 = _ := congrArg Prod.snd hex
  have h1 := congrArg Prod.fst hex
  refine ⟨h.1.trans (Prod.ext h1 (funext fun i => ?_)), h.2.trans ?_⟩
  · rw [h2]
    fin_cases i <;> simp
  · rw [h2]
    rfl

/-- The scaled exponent of a curve class of the center. -/
theorem finiteSlice_center_curve_exponent
    (hbase : ((masterCenterNormalData X I r hr codimension).2.1.hom.left ≫ I.subschemeι) ≫
      X.over.hom = (masterCenterNormalData X I r hr codimension).1.over.hom)
    (β : effectiveNumericalCurveClasses (masterCenterNormalData X I r hr codimension).1.over.hom) :
    let ex := masterFourierNovikovExponents X I r hr codimension g
    let cn := masterCenterNormalData X I r hr codimension
    let s := ramificationIndex (r : ℤ) (by exact_mod_cast hr)
    (ex.2.2 β).1 = (properNumericalCurvePushforward (cn.2.1.hom.left ≫ I.subschemeι) hbase β.1, 0) ∧
      ((s : ℤ) / ((r : ℤ) - 1)) * (ex.2.2 β).2 = (s : ℤ) / ((r - 1 : ℕ) : ℤ) *
        degreeOnNumericalQuotient cn.1.over.hom
          ((FiniteLocallyFreeSheaf.determinant cn.1.scheme r).obj cn.2.2.2.2.2.2.1) β.1 := by
  intro ex cn s
  constructor
  · refine (masterFourierNovikovExponents_center_fst_apply X I r hr codimension g β).trans
      (Prod.ext ?_ rfl)
    exact numericalInclusionPushforward_coe _ _ _
  · rw [masterFourierNovikovExponents_center_snd]
    have h : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [h]

end HodgeAtoms
