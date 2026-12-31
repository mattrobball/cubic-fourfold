module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_weight
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input
public import HodgeAtoms.Nodes.«def».iritani.master_shifted_fourier_word
public import HodgeAtoms.Nodes.«def».iritani.master_blowup.curve_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.h_scalar
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_amplitude
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_phase
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_substitution_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
public import HodgeAtoms.Nodes.«def».iritani.fourier_positive_input_weight
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.bridge
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.enumeration
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.enumeration.nontrivial
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.exists.curve_weight
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.exists.of_expansion
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.hat_surjective.monomial_weight
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.exists.not_squarefree
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.keylemma
public import HodgeAtoms.Nodes.«def».iritani.master_rational_bulk_slice
public import HodgeAtoms.Nodes.«def».iritani.master_effective_degree
import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.geometric_borel_fs_inputs_exist

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj BigOperators
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
open HodgeAtoms.BlowupCoefficientRings
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I

local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

/-- For a homogeneous positive input the solution of its family of loops is an element of the completion
whose coefficients expand at infinity to the signed coefficients of the dressed series. -/
theorem exists_masterFourierHat_expansion (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z)) (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass C[X.over,I].blowUp) (N : ℕ) :
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (T).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    let F := ComplexPoint W[X.over,I]
    let A := Polynomial ℂ
    let H := BorelCohomologyRing F ℂ
    letI : Module A H := Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
    let J := Fin N ×ₗ ℕ
    let D := effectiveNumericalCurveClasses (W[X.over,I]).hom
    letI : ModObj (T').X (masterEquivariantTarget X I).over := masterTargetModObj g
    letI : MulAction ℂˣ (ComplexPoint (masterEquivariantTarget X I).over) :=
      masterTargetMulAction g
    letI : ContinuousSMul ℂˣ (ComplexPoint (masterEquivariantTarget X I).over) :=
      masterTarget_continuousSMul g
    ∀ (b : Module.Basis (Fin N) A H) (degree : Fin N → ℕ),
      (∀ i k, k ≠ degree i → (b i) k = 0) →
      ∀ (e : (Fin N ×ₗ ℕ) ≃ {a : ℕ // 0 < a}),
      let degI (a : {a : ℕ // 0 < a}) : ℕ := degree (e.symm a).1 + 2 * (e.symm a).2
      ∀ (w : ℤ) (p : D → (J →₀ ℕ) → ((Fin N × ℕ) →₀ A)),
        FourierPositiveInputWeight (fun d : D => (equivariantCurveLattice ℂ X.over I r hr codimension _ g).1.2.2.2
            ((equivariantCurveLattice ℂ X.over I r hr codimension _ g).1.2.1
              (masterBlowupCurveEquiv X.over I d.val)))
          (fun a : J => 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)) degree w p →
        (∀ a q, q ≠ degI a →
            (((Polynomial.X : Polynomial ℂ) ^ (e.symm a).2) • b (e.symm a).1) q = 0) →
        ∃ G : gradedNovikovBulkCompletion ℂ (LocalizedBorelLoopCohomology F ℂ)
              (⟨localizedBorelLoopDegree F ℂ, localizedBorelLoopDegree_isInternal F ℂ⟩ :
                TauCeti.InternalGrading ℂ (LocalizedBorelLoopCohomology F ℂ) ℤ)
              (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap)
              (novikovCurveDegree (masterEquivariantTarget X I))
              ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap
                (show AmpleRealDivisorClass (masterEquivariantTarget X I).scheme from
                  (show AmpleRealDivisorClass (W[X.over,I]).left from
                    (masterBlowup_left X.over I).symm ▸ ω))).comp
                (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype)
              degI,
        ∀ (B : H ≃ₗ[A] Module.Dual A H)
        (cor : effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap →
          ℕ → List H → Module.Dual A H),
        GeometricBorelFundamentalSolutionInputs (masterEquivariantTarget X I) B cor →
        letI := effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap
          (show AmpleRealDivisorClass (masterEquivariantTarget X I).scheme from
            (show AmpleRealDivisorClass (W[X.over,I]).left from
              (masterBlowup_left X.over I).symm ▸ ω))
        ∀ (d : effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap)
          (m : J →₀ ℕ) (hm : monomialOddSquarefree e degI m),
          BorelLoopExpansionAtInfinity F ℂ
            (gradedNovikovBulkCoeff ℂ (LocalizedBorelLoopCohomology F ℂ)
              (⟨localizedBorelLoopDegree F ℂ, localizedBorelLoopDegree_isInternal F ℂ⟩ :
                TauCeti.InternalGrading ℂ (LocalizedBorelLoopCohomology F ℂ) ℤ)
              (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap)
              (novikovCurveDegree (masterEquivariantTarget X I))
              ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap
                (show AmpleRealDivisorClass (masterEquivariantTarget X I).scheme from
                  (show AmpleRealDivisorClass (W[X.over,I]).left from
                    (masterBlowup_left X.over I).symm ▸ ω))).comp
                (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype)
              degI d (monomialEquiv e degI ⟨m, hm⟩) G)
            (fun i => monomialEpsilonSign e (fun a => decide (degI a % 2 = 1)) m •
              fundamentalSolutionTangentCoefficient B
                (fun a : Fin N ×ₗ ℕ => ((Polynomial.X : Polynomial ℂ) ^ (ofLex a).2) • b (ofLex a).1)
                (fun a : Fin N ×ₗ ℕ => decide (degree (ofLex a).1 % 2 = 1)) cor b
                (fun a => decide (degree a % 2 = 1)) p d m i) := by
  intro F A H J D b degree hb e degI w p hp hbulk
  letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  letI : IsProper (W[X.over,I]).hom := inferInstance
  letI : ModObj (T).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) F := CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ F := MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ F := complexPoint_continuousSMul W[X.over,I]
  letI : Module A H := Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
  letI : ModObj (T').X (masterEquivariantTarget X I).over := masterTargetModObj g
  letI : MulAction ℂˣ (ComplexPoint (masterEquivariantTarget X I).over) :=
    masterTargetMulAction g
  letI : ContinuousSMul ℂˣ (ComplexPoint (masterEquivariantTarget X I).over) :=
    masterTarget_continuousSMul g
  have hhom := masterFourierHatFamily_homogeneous X I r hr codimension g N b degree hb e degI
    (fun a => rfl) w p hp (fun d => masterCurveCoordinate_degree_eq X I r hr codimension g d)
  have hfin := masterFourierHatFamily_finite X I r hr codimension g ω N b e degI p
  exact ⟨_, fun B cor hB d m hm => masterFourierHat_coeff_expansion X I r hr codimension g ω N b
    degree hb e w p hhom hfin hbulk B cor hB d m hm⟩

end HodgeAtoms
