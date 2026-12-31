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
import HodgeAtoms.Nodes.«def».iritani.master_localized_seidel_shift.assembly

import HodgeAtoms.Nodes.«def».iritani.master_localized_seidel_shift.kernel_family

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

/-- The effective numerical exponent of `x`, obtained from its effective integral
homology curve class. -/
@[blueprint "master_rational_infinity_line"]
def masterRationalInfinityLine : D[X, I] :=
  let δ := masterInfinityLineClass X I r hr hcodim g
  ⟨integralToNumericalCurveClass (W[X, I]).over δ,
    integralToNumericalCurveClass_mem_effective (W[X, I]).over δ⟩

/-- The coefficientwise parameter-localized section-class correspondence. Here `β`
is the pure cocharacter class of `b` (which is `1` for the positive generator and
`-1` for the negative generator), and `q` is an effective ordinary class embedded
in the equivariant curve lattice with cocharacter zero. For the negative generator the
normalization by the embedded infinity-line class `x` gives section class `-β + q - x`;
the positive generator has class `-β + q`. For each bulk monomial `mb`, the fibre
pairing is the section correlator coefficient at `bulkIndexExponent mb`, tested on
polynomial loops, with semilinearity for the corresponding parameter translation. -/
@[blueprint "master_localized_seidel_kernel_spec"]
def MasterLocalizedSeidelKernelSpec (inverse : Bool) :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    (D[X, I] → BulkMonomial[degree] → (L[X, I] →ₗ[ℂ] L[X, I])) → Prop :=
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  let b : ℤ := if inverse then -1 else 1
  let coordinates := masterCurveCoordinates X.over I r hr hcodim g
  let β := masterCocharacterClass X I r hr hcodim g b
  let ordinary (q : D[X, I]) : EquivariantNumericalCurveGroup (W[X, I]).over :=
    coordinates.symm ((MasterCurveCoordinate.finAddEquiv _).symm
      ((masterEffectiveOrdinaryCoordinate X I r hr hcodim g) q).val)
  let shift := if inverse then ordinary (masterRationalInfinityLine X I r hr hcodim g) else 0
  let k := masterSeidelCocharacter X I r hr hcodim g β
  let E := masterSeidelVariety X I r hr hcodim g β
  fun K => ∀ (q : D[X, I]) (mb : BulkMonomial[degree]),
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

include X I r hr hcodim g degree bulk hbulk

/-- The actual Seidel correlators and inverse fibre transport determine a unique
rational coefficient kernel for the positive shift and the normalized negative shift. -/
@[blueprint "master_localized_seidel_kernel_exists_unique"]
theorem masterLocalizedSeidelKernel_existsUnique (inverse : Bool) :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    ∃! K : D[X, I] → BulkMonomial[degree] → (L[X, I] →ₗ[ℂ] L[X, I]),
      MasterLocalizedSeidelKernelSpec X I r hr hcodim g degree bulk inverse K := by
  unfold MasterLocalizedSeidelKernelSpec
  exact masterLocalizedSeidelKernel_existsUnique_with_shift X I r hr hcodim g degree bulk hbulk
    (if inverse then -1 else 1) inverse (masterRationalInfinityLine X I r hr hcodim g)

/-- The coefficient kernel of the actual localized Seidel shift, with the factor
`x` included for the negative generator. -/
@[blueprint "master_localized_seidel_kernel"]
def masterLocalizedSeidelKernel (inverse : Bool) :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    D[X, I] → BulkMonomial[degree] → (L[X, I] →ₗ[ℂ] L[X, I]) :=
  (masterLocalizedSeidelKernel_existsUnique X I r hr hcodim g degree bulk hbulk inverse).exists.choose

/-- The rational Seidel kernel satisfies the actual transported pairing formula. -/
@[blueprint "master_localized_seidel_kernel_coefficients"]
theorem masterLocalizedSeidelKernel_coefficients (inverse : Bool) :
    MasterLocalizedSeidelKernelSpec X I r hr hcodim g degree bulk inverse
      (masterLocalizedSeidelKernel X I r hr hcodim g degree bulk hbulk inverse) :=
  (masterLocalizedSeidelKernel_existsUnique
    X I r hr hcodim g degree bulk hbulk inverse).exists.choose_spec

/-- The actual localized Seidel shift acts on the jointly energy-and-bulk completed
series by applying each normalized section kernel coefficient to the corresponding
input coefficient. Curve and even-exponent antidiagonals and subsets of the output
odd support give the finite sum; the complementary odd supports are disjoint, and
the sign orders the input odd labels before the kernel odd labels. The coefficient
field is `ℂ` because the master geometry and its Borel loop cohomology are complex. -/
@[blueprint "master_localized_seidel_shift_spec"]
def MasterLocalizedSeidelShiftSpec (inverse : Bool) :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    (C[X, I, ω, degree] →ₗ[ℂ] C[X, I, ω, degree]) → Prop := by
  classical
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI := effectiveCurveAntidiagonal (W[X, I]).structureMap ω
  exact fun M => ∀ (f : C[X, I, ω, degree]) (q : D[X, I]) (mb : BulkMonomial[degree]),
    coeff[X, I, ω, degree] q mb (M f) =
      ∑ e ∈ Finset.antidiagonal q,
        ∑ p ∈ Finset.antidiagonal mb.1,
          ∑ s ∈ mb.2.powerset,
            let oddInput := mb.2 \ s
            oddMonomialSign degree oddInput s •
              masterLocalizedSeidelKernel X I r hr hcodim g degree bulk hbulk inverse e.1 (p.1, s)
                (coeff[X, I, ω, degree] e.2 (p.2, oddInput) f)

include ω

/-- The finite signed section-class convolution defines a unique operator on the
graded completion. -/
@[blueprint "master_localized_seidel_shift_exists_unique"]
theorem masterLocalizedSeidelShift_existsUnique (inverse : Bool) :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    ∃! M : C[X, I, ω, degree] →ₗ[ℂ] C[X, I, ω, degree],
      MasterLocalizedSeidelShiftSpec X I r hr hcodim g ω degree bulk hbulk inverse M := by
  classical
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI := masterTargetModObj g
  let b : ℤ := if inverse then -1 else 1
  have hb : b = 1 ∨ b = -1 := by
    dsimp only [b]
    split_ifs <;> simp
  let coordinates := masterCurveCoordinates X.over I r hr hcodim g
  let β := masterCocharacterClass X I r hr hcodim g b
  let ordinary (q : D[X, I]) : EquivariantNumericalCurveGroup (W[X, I]).over :=
    coordinates.symm ((MasterCurveCoordinate.finAddEquiv _).symm
      ((masterEffectiveOrdinaryCoordinate X I r hr hcodim g) q).val)
  let shift : EquivariantNumericalCurveGroup (W[X, I]).over :=
    if inverse then ordinary (masterRationalInfinityLine X I r hr hcodim g) else 0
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
  let K := masterLocalizedSeidelKernel X I r hr hcodim g degree bulk hbulk inverse
  have hK : P K :=
    masterLocalizedSeidelKernel_coefficients X I r hr hcodim g degree bulk hbulk inverse
  have huniq : ∀ A, P A → A = K := by
    intro A hA
    exact (masterLocalizedSeidelKernel_existsUnique
      X I r hr hcodim g degree bulk hbulk inverse).unique hA
      (masterLocalizedSeidelKernel_coefficients X I r hr hcodim g degree bulk hbulk inverse)
  exact masterLocalizedSeidelShift_of_unique_kernel X I r hr hcodim g ω degree bulk hbulk
    b hb shift K hK huniq

/-- The actual localized `𝕊(θ)` for the positive generator, using `E_{-1}(W)`,
and the `x`-normalized negative-generator correspondence `B₋(θ)`, using
`x` times `E_{+1}(W)`. The Boolean selects the latter when true. -/
@[blueprint "master_localized_seidel_shift"]
def masterLocalizedSeidelShift (inverse : Bool) :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    C[X, I, ω, degree] →ₗ[ℂ] C[X, I, ω, degree] :=
  (masterLocalizedSeidelShift_existsUnique X I r hr hcodim g ω degree bulk hbulk inverse).exists.choose

/-- The two actual localized section operators act by the section-class convolution. -/
@[blueprint "master_localized_seidel_shift_coefficients"]
theorem masterLocalizedSeidelShift_coefficients (inverse : Bool) :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    letI := effectiveCurveAntidiagonal (W[X, I]).structureMap ω
    ∀ (f : C[X, I, ω, degree]) (q : D[X, I]) (mb : BulkMonomial[degree]),
      coeff[X, I, ω, degree] q mb
          (masterLocalizedSeidelShift X I r hr hcodim g ω degree bulk hbulk inverse f) =
        ∑ e ∈ Finset.antidiagonal q,
          ∑ p ∈ Finset.antidiagonal mb.1,
            ∑ s ∈ mb.2.powerset,
              let oddInput := mb.2 \ s
              oddMonomialSign degree oddInput s •
                masterLocalizedSeidelKernel X I r hr hcodim g degree bulk hbulk inverse e.1 (p.1, s)
                  (coeff[X, I, ω, degree] e.2 (p.2, oddInput) f) :=
  (masterLocalizedSeidelShift_existsUnique
    X I r hr hcodim g ω degree bulk hbulk inverse).exists.choose_spec

end HodgeAtoms
