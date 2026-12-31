module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_rational_bulk_slice
public import HodgeAtoms.Nodes.«def».iritani.rational_bulk_lattice_inclusion
public import HodgeAtoms.Nodes.«def».iritani_actual_inverse_seidel_shift
public import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.seidelTransport
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.homogeneousParameterTranslationAlgEquiv
public import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space.api
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_continuousSMul
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_action_coordinates
public import HodgeAtoms.Nodes.«def».iritani.master_blowup.curve_equiv

public import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift
import HodgeAtoms.Nodes.«def».iritani.master_localized_seidel_shift.section_degree.api
import HodgeAtoms.Nodes.«def».iritani.master_localized_seidel_shift.kernel_degree
import HodgeAtoms.Nodes.«def».iritani.master_localized_seidel_shift.convolution

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped BigOperators MonObj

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
  (bulk : Index → @BorelCohomologyRing F[X, I] inferInstance (masterTargetMulAction g)
    (masterTarget_continuousSMul g) ℂ inferInstance)
  (hbulk : ∀ a q, q ≠ degree a → (bulk a) q = 0)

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

local notation "loop[" X ", " I "]" => BorelLoopCohomologyRing F[X, I] ℂ

include hbulk

/-- For either primitive cocharacter and an arbitrary fixed normalization,
a unique rational kernel for the transported section pairings acts by a unique
signed convolution on the completed module. -/
theorem masterLocalizedSeidelShift_of_unique_kernel (b : ℤ) (hb : b = 1 ∨ b = -1) :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    letI := masterTargetModObj g
    ∀ shift : EquivariantNumericalCurveGroup (W[X, I]).over,
    let coordinates := masterCurveCoordinates X.over I r hr hcodim g
    let β := masterCocharacterClass X I r hr hcodim g b
    let ordinary (q : D[X, I]) : EquivariantNumericalCurveGroup (W[X, I]).over :=
      coordinates.symm ((MasterCurveCoordinate.finAddEquiv _).symm
        ((masterEffectiveOrdinaryCoordinate X I r hr hcodim g) q).val)
    let k := masterSeidelCocharacter X I r hr hcodim g β
    let E := masterSeidelVariety X I r hr hcodim g β
    let P := fun K : D[X, I] → BulkMonomial[degree] → (L[X, I] →ₗ[ℂ] L[X, I]) =>
      ∀ (q : D[X, I]) (mb : BulkMonomial[degree]),
      (∀ (c : HomogeneousParameterLocalization ℂ) (v : L[X, I]),
        K q mb (c • v) = (homogeneousParameterTranslationAlgEquiv ℂ b c) • K q mb v) ∧
      ∀ p : loop[X, I], ∃ y : loop[X, I],
        K q mb (borelLoopToRational F[X, I] p) = borelLoopToRational F[X, I] y ∧
        ∀ aInf : SeidelFibreCohomology k F[X, I],
          seidelFibrePairing k W[X, I] (masterTarget_action_coordinates g)
              (seidelTransport k F[X, I] (seidelFibreFromLoop 0 F[X, I] y)) aInf =
            @seidelSectionCoefficient k W[X, I]
              (masterTargetMulAction g) (masterTarget_continuousSMul g)
              E (fun a => bulk a) (fun a => decide (degree a % 2 = 1))
              (-β + ordinary q - shift) (bulkIndexExponent mb)
              (seidelFibreFromLoop 0 F[X, I] p) aInf

    ∀ K, P K → (∀ A, P A → A = K) →
    letI := effectiveCurveAntidiagonal (W[X, I]).structureMap ω
    ∃! M : C[X, I, ω, degree] →ₗ[ℂ] C[X, I, ω, degree],
      ∀ (f : C[X, I, ω, degree]) (q : D[X, I]) (mb : BulkMonomial[degree]),
        coeff[X, I, ω, degree] q mb (M f) =
          ∑ e ∈ Finset.antidiagonal q,
            ∑ p ∈ Finset.antidiagonal mb.1,
              ∑ t ∈ mb.2.powerset,
                let oddInput := mb.2 \ t
                oddMonomialSign degree oddInput t •
                  K e.1 (p.1, t)
                    (coeff[X, I, ω, degree] e.2 (p.2, oddInput) f) := by
  let _ := masterTargetMulAction g
  let _ := masterTarget_continuousSMul g
  let _ := masterTargetModObj g
  intro shift coordinates β ordinary k E P K hK huniq
  obtain ⟨c, hc⟩ :=
    masterSeidel_novikovCurveDegree_sub_eq_const X I r hr hcodim g b hb shift
  have hdeg := seidelKernel_mem_degree_of_section_degree (masterTarget_action_coordinates g)
    E degree bulk hbulk (fun a => decide (degree a % 2 = 1))
    (fun q => -β + ordinary q - shift) (novikovCurveDegree W[X, I]) c b hc K hK huniq
  exact shift_existsUnique_of_kernel X I g ω degree (4 - c) K hdeg

end HodgeAtoms
