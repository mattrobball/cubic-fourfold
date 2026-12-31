module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_operator
public import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate
public import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space.api
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_continuousSMul
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_action_coordinates
public import HodgeAtoms.Nodes.«def».iritani.master_blowup.curve_equiv
public import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinates.api
public import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinates
import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate.api
import HodgeAtoms.Nodes.«def».iritani.total_degree_novikov_completion.api
import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup.api
import HodgeAtoms.Nodes.«def».iritani.master_blowup.curve_equiv.api
import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.bulk_slice
import HodgeAtoms.Nodes.«def».iritani.master_effective_degree
import HodgeAtoms.Nodes.«def».iritani.total_degree_novikov_completion.injective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.child4
import HodgeAtoms.Nodes.«def».iritani.master_effective_equiv

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.blowup_curve_coordinate_homomorphism
open HodgeAtoms.BlowupCoefficientRings
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped MonObj

namespace HodgeAtoms

set_option quotPrecheck false

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Index" => {a : ℕ // 0 < a}

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I
    ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)

local notation "W[" X ", " I "]" => masterEquivariantTarget X I
local notation "F[" X ", " I "]" => ComplexPoint (W[X, I]).over
local notation "D[" X ", " I "]" => effectiveNumericalCurveClasses (W[X, I]).structureMap

variable (ω : AmpleRealDivisorClass (W[X, I]).scheme) (degree : Index → ℕ)

local notation "Energy[" X ", " I ", " ω "]" =>
  (ampleCurveEnergy (W[X, I]).structureMap ω).comp (D[X, I]).subtype
local notation "L[" X ", " I "]" => LocalizedBorelLoopCohomology F[X, I] ℂ
local notation "Grading[" X ", " I "]" =>
  (⟨localizedBorelLoopDegree F[X, I] ℂ, localizedBorelLoopDegree_isInternal F[X, I] ℂ⟩ :
    TauCeti.InternalGrading ℂ L[X, I] ℤ)
local notation "C[" X ", " I ", " ω ", " degree "]" =>
  gradedNovikovBulkCompletion ℂ L[X, I] Grading[X, I] D[X, I] (novikovCurveDegree W[X, I])
    Energy[X, I, ω] degree
local notation "BulkMonomial[" degree "]" =>
  (({a : Index // Even (degree a)} →₀ ℕ) × Finset {a : Index // Odd (degree a)})
local notation "coeff[" X ", " I ", " ω ", " degree "]" =>
  gradedNovikovBulkCoeff ℂ L[X, I] Grading[X, I] D[X, I] (novikovCurveDegree W[X, I])
    Energy[X, I, ω] degree

/-- At a fixed bulk monomial, a jointly graded series determines a unique element
of the existing localized rational Givental space by its effective numerical coefficients. -/
@[blueprint "master_rational_bulk_slice_exists_unique"]
theorem masterRationalBulkSlice_existsUnique :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    ∀ (f : C[X, I, ω, degree]) (m : BulkMonomial[degree]),
      let ωBl : AmpleRealDivisorClass (masterBlowupCentre X.over I).blowUp :=
        masterBlowup_left X.over I ▸ ω
      ∃! v : localizedRationalGiventalSpace X.over I r hr hcodim g ωBl,
        ∀ q : D[X, I],
          (intoAmbientLocalizedGiventalSpace X.over I r hr hcodim g ωBl v).coeff
              (masterEffectiveOrdinaryCoordinate X I r hr hcodim g q) =
            coeff[X, I, ω, degree] q m f := by
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  intro f m
  show ∃! v : localizedRationalGiventalSpace X.over I r hr hcodim g
      (masterBlowup_left X.over I ▸ ω),
    ∀ q : D[X, I],
      (intoAmbientLocalizedGiventalSpace X.over I r hr hcodim g
        (masterBlowup_left X.over I ▸ ω) v).coeff
          (masterEffectiveOrdinaryCoordinate X I r hr hcodim g q) =
        coeff[X, I, ω, degree] q m f
  set ωBl : AmpleRealDivisorClass (masterBlowupCentre X.over I).blowUp :=
    masterBlowup_left X.over I ▸ ω with hωBl
  haveI : IsProper (masterBlowup X.over I).hom :=
    inferInstanceAs (IsProper (masterEquivariantTarget X I).structureMap)
  have hcoeff : ∀ (v : localizedRationalGiventalSpace X.over I r hr hcodim g ωBl)
      (q : D[X, I]),
      (intoAmbientLocalizedGiventalSpace X.over I r hr hcodim g ωBl v).coeff
          (masterEffectiveOrdinaryCoordinate X I r hr hcodim g q) =
        (localizedRationalGiventalToSeries X.over I r hr hcodim g ωBl v).coeff
          (masterEffectiveEquiv X I r hr hcodim g q) := by
    intro v q
    have hval : (masterEffectiveOrdinaryCoordinate X I r hr hcodim g q).val =
        (masterEffectiveEquiv X I r hr hcodim g q).val := by
      have h1 := congrArg Subtype.val
        (masterEffectiveEquiv_toOrdinary X I r hr hcodim g q).symm
      rw [h1]
      exact masterEffectiveToOrdinary_val X.over I r hr hcodim g
        (masterEffectiveEquiv X I r hr hcodim g q)
    have hmem : (masterEffectiveOrdinaryCoordinate X I r hr hcodim g q).val ∈
        (equivariantCurveLattice ℂ X.over I r hr hcodim _ g).2.1.1 := by
      rw [hval]
      exact (masterEffectiveEquiv X I r hr hcodim g q).property
    rw [intoAmbientLocalizedGiventalSpace_coeff X.over I r hr hcodim g ωBl v
      (masterEffectiveOrdinaryCoordinate X I r hr hcodim g q)]
    rw [dif_pos hmem]
    congr 1
    exact Subtype.ext hval
  obtain ⟨x, hx⟩ := gradedNovikovBulkSlice_exists ℂ L[X, I] Grading[X, I]
    (localizedBorelLoopDegree F[X, I] ℂ) (fun _ => rfl) D[X, I]
    (novikovCurveDegree (masterEquivariantTarget X I)) Energy[X, I, ω] degree
    (equivariantCurveLattice ℂ X.over I r hr hcodim _ g).2.1.1
    ((equivariantCurveLattice ℂ X.over I r hr hcodim _ g).1.2.2.2.comp
      (equivariantCurveLattice ℂ X.over I r hr hcodim _ g).2.1.1.subtype)
    (masterEffectiveEnergy X.over I r hr hcodim g
      (masterOrdinaryCurveCoord_surjective X.over I r hr hcodim _ g) ωBl)
    (masterEffectiveEquiv X I r hr hcodim g)
    (fun q => masterEffectiveEquiv_degree X I r hr hcodim g q)
    (fun q => masterEffectiveEquiv_energy X I r hr hcodim g ω ωBl hωBl q) f m
  refine ⟨(localizedRationalGiventalCompletionEquiv X.over I r hr hcodim g ωBl).symm x,
    ?_, ?_⟩
  · intro q
    exact (hcoeff _ q).trans ((congrArg (fun s => s.coeff (masterEffectiveEquiv X I r hr hcodim g q))
      (localizedRationalGiventalToSeries_completionEquiv_symm X.over I r hr hcodim g ωBl x)).trans
        (hx q))
  · intro v' hv'
    have hEq : localizedRationalGiventalCompletionEquiv X.over I r hr hcodim g ωBl v' =
        x := by
      apply totalDegreeNovikovToSeries_injective
        (localizedBorelLoopDegree_isInternal F[X, I] ℂ)
      apply TauCeti.NovikovSeries.ext
      intro q'
      obtain ⟨q, rfl⟩ := (masterEffectiveEquiv X I r hr hcodim g).surjective q'
      have h1 : (totalDegreeNovikovToSeries _ _ _
            (localizedRationalGiventalCompletionEquiv X.over I r hr hcodim g ωBl v')).coeff
            (masterEffectiveEquiv X I r hr hcodim g q) =
          (localizedRationalGiventalToSeries X.over I r hr hcodim g ωBl v').coeff
            (masterEffectiveEquiv X I r hr hcodim g q) :=
        congrArg (fun s => s.coeff (masterEffectiveEquiv X I r hr hcodim g q))
          ((localizedRationalGiventalToSeries_completionEquiv_symm X.over I r hr hcodim g ωBl
            (localizedRationalGiventalCompletionEquiv X.over I r hr hcodim g ωBl v')).symm.trans
              (congrArg (localizedRationalGiventalToSeries X.over I r hr hcodim g ωBl)
                (RingEquiv.symm_apply_apply
                  (localizedRationalGiventalCompletionEquiv X.over I r hr hcodim g ωBl) v')))
      exact h1.trans ((hcoeff v' q).symm.trans ((hv' q).trans (hx q).symm))
    exact (localizedRationalGiventalCompletionEquiv X.over I r hr hcodim g ωBl).injective
      (hEq.trans (RingEquiv.apply_symm_apply
        (localizedRationalGiventalCompletionEquiv X.over I r hr hcodim g ωBl) x).symm)

/-- Select a fixed bulk coefficient in the existing localized rational Givental
space, retaining its entire numerical Novikov series. -/
@[blueprint "master_rational_bulk_slice"]
def masterRationalBulkSlice :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    C[X, I, ω, degree] → BulkMonomial[degree] →
      localizedRationalGiventalSpace X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) := by
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  intro f m
  exact (masterRationalBulkSlice_existsUnique X I r hr hcodim g ω degree f m).exists.choose

include ω

/-- Numerical coefficient comparison for a slice. -/
@[blueprint "master_rational_bulk_slice_coeff"]
theorem masterRationalBulkSlice_coeff :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    ∀ (f : C[X, I, ω, degree]) (m : BulkMonomial[degree]) (q : D[X, I]),
      let ωBl : AmpleRealDivisorClass (masterBlowupCentre X.over I).blowUp :=
        masterBlowup_left X.over I ▸ ω
      (intoAmbientLocalizedGiventalSpace X.over I r hr hcodim g ωBl
        (masterRationalBulkSlice X I r hr hcodim g ω degree f m)).coeff
          (masterEffectiveOrdinaryCoordinate X I r hr hcodim g q) =
        coeff[X, I, ω, degree] q m f := by
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  intro f m
  exact (masterRationalBulkSlice_existsUnique X I r hr hcodim g ω degree f m).exists.choose_spec

end HodgeAtoms
