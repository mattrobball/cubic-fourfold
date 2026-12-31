module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_localized_seidel_shift
import all HodgeAtoms.Nodes.«def».iritani.master_localized_seidel_shift
public import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift
import all HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift
public import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3
import all HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.seidelTransport.api
import all HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.seidelTransport.api
import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinates.api
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.homogeneousParameterTranslationAlgEquiv.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_fibre_pairing_transport

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped BigOperators MonObj

namespace HodgeAtoms

set_option quotPrecheck false
set_option linter.style.haveILetI false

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

variable (degree : Index → ℕ)
  (bulk : Index → @BorelCohomologyRing F[X, I] inferInstance (masterTargetMulAction g)
    (masterTarget_continuousSMul g) ℂ inferInstance)
  (hbulk : ∀ a q, q ≠ degree a → (bulk a) q = 0)

local notation "BulkMonomial[" degree "]" =>
  (({a : Index // Even (degree a)} →₀ ℕ) × Finset {a : Index // Odd (degree a)})
local notation "loop[" X ", " I "]" => BorelLoopCohomologyRing F[X, I] ℂ

local notation "A" => HomogeneousParameterLocalization ℂ
local notation "P" => MvPolynomial Bool ℂ

/-- The polynomial shear becomes the parameter translation after localization. -/
theorem seidelParameterShift_localize (k : ℤ) (p : P) :
    algebraMap P A (seidelParameterShift k p) =
      homogeneousParameterTranslationAlgEquiv ℂ k (algebraMap P A p) := by
  let inc := IsScalarTower.toAlgHom ℂ P A
  have he : inc.comp (seidelParameterShift k) =
      (homogeneousParameterTranslationAlgEquiv ℂ k).toAlgHom.comp inc := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, seidelParameterShift, MvPolynomial.aeval_X]
    cases i
    · exact (homogeneousParameterTranslationAlgEquiv_apply ℂ k).2.2.1.symm
    · exact (homogeneousParameterTranslationAlgEquiv_apply ℂ k).2.1.symm
  exact DFunLike.congr_fun he p

/-- Test the polynomial output of the normalized inverse kernel on the
untwisted fibre by translating the section coefficient of the positive
Seidel fibration back by one unit. -/
theorem masterLocalizedSeidelKernel_inverse_pairing :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    let coordinates := masterCurveCoordinates X.over I r hr hcodim g
    let β : EquivariantNumericalCurveGroup (W[X, I]).over := masterCocharacterClass X I r hr hcodim g (-1)
    let coord (e : D[X, I]) := (MasterCurveCoordinate.finAddEquiv _).symm
      (masterEffectiveOrdinaryCoordinate X I r hr hcodim g e).val
    let ordinary (e : D[X, I]) : EquivariantNumericalCurveGroup (W[X, I]).over :=
      coordinates.symm (coord e)
    let E := seidelVarietyOf 1 W[X, I] (masterTarget_action_coordinates g)
    ∀ (q : D[X, I]) (mb : BulkMonomial[degree]) (p : loop[X, I]), ∃ y : loop[X, I],
      masterLocalizedSeidelKernel X I r hr hcodim g degree bulk hbulk true q mb
        (borelLoopToRational F[X, I] p) = borelLoopToRational F[X, I] y ∧
      ∀ v : SeidelFibreCohomology 0 F[X, I],
        algebraMap P A (seidelFibrePairing 0 W[X, I] (masterTarget_action_coordinates g)
          (seidelFibreFromLoop 0 F[X, I] y) v) =
        homogeneousParameterTranslationAlgEquiv ℂ (-1) (algebraMap P A
          (seidelSectionCoefficient E bulk (fun a => decide (degree a % 2 = 1))
            (-β + ordinary q - ordinary (masterRationalInfinityLine X I r hr hcodim g))
            (bulkIndexExponent (d := degree) mb) (seidelFibreFromLoop 0 F[X, I] p)
            (seidelTransport 1 F[X, I] v))) := by
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  refine fun q mb p => ?_
  obtain ⟨y, hy, hp⟩ :=
    (masterLocalizedSeidelKernel_coefficients X I r hr hcodim g degree bulk hbulk true q mb).2 p
  refine ⟨y, hy, fun v => ?_⟩
  let β : EquivariantNumericalCurveGroup (W[X, I]).over := masterCocharacterClass X I r hr hcodim g (-1)
  let k := masterSeidelCocharacter X I r hr hcodim g β
  have hk : k = 1 := by
    rw [show k = -masterCocharacter (masterCurveCoordinates X.over I r hr hcodim g β) from
      masterSeidelCocharacter_eq X I r hr hcodim g β]
    unfold β masterCocharacterClass
    rw [AddEquiv.apply_symm_apply, masterCocharacter_mk, neg_neg]
  have h := (seidelFibrePairing_transport k W[X, I] (masterTarget_action_coordinates g)
    (seidelFibreFromLoop 0 F[X, I] y) v).symm.trans (hp (seidelTransport k F[X, I] v))
  let coord (e : D[X, I]) := (MasterCurveCoordinate.finAddEquiv _).symm
    (masterEffectiveOrdinaryCoordinate X I r hr hcodim g e).val
  let c := masterCurveCoordinates X.over I r hr hcodim g
  let ordinary (e : D[X, I]) : EquivariantNumericalCurveGroup (W[X, I]).over := c.symm (coord e)
  let sec := -β + ordinary q - ordinary (masterRationalInfinityLine X I r hr hcodim g)
  let pair := seidelFibrePairing 0 W[X, I] (masterTarget_action_coordinates g)
    (seidelFibreFromLoop 0 F[X, I] y) v
  change seidelParameterShift k pair =
    seidelSectionCoefficient (seidelVarietyOf k W[X, I] (masterTarget_action_coordinates g))
      bulk (fun a => decide (degree a % 2 = 1)) sec (bulkIndexExponent (d := degree) mb)
      (seidelFibreFromLoop 0 F[X, I] p) (seidelTransport k F[X, I] v) at h
  rw [hk] at h
  rw [← h, seidelParameterShift_localize,
    (homogeneousParameterTranslationAlgEquiv_apply ℂ 1).2.2.2.2, neg_add_cancel,
    (homogeneousParameterTranslationAlgEquiv_apply ℂ 1).2.2.2.1]

end HodgeAtoms
