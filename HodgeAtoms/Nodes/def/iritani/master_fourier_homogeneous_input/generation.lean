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
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.laurent_coefficient_map
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.bridge
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.keylemma
import HodgeAtoms.Nodes.«def».iritani.master_rational_bulk_slice
import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate.api
import HodgeAtoms.Nodes.«def».iritani.master_effective_degree
import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.geometric_borel_fs_inputs_exist
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.«exists»
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.enumeration
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.enumeration.nontrivial
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.exists.curve_weight
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.hat_surjective
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.not_squarefree
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.generation.completion
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.generation.word_sum
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.generation.input_coefficients
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.generation.scalar_loops
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.hat_surjective.monomial_weight
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.exceptional_leading.effective_coordinates
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.sign
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.monomial
import HodgeAtoms.Nodes.«def».iritani.fourier_positive_input_weight.api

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
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I

local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

/-- One step of the generation of the dressed inputs. Let `lifts` be homogeneous classes whose Kirwan
images are a basis of the cohomology of the blowup. Every dressed input is the sum of a combination of
the lifts with coefficients supported on the effective curve classes, a unit shift of a dressed input,
and `y` times the inverse shift of a dressed input. -/
@[blueprint "master_fourier_homogeneous_input_generation"]
theorem masterFourierHomogeneousInput_generation (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z)) (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass C[X.over,I].blowUp) (h : DegenerationHyperplaneClasses g) (N : ℕ) :
    (by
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
    let M := J →₀ ℕ
    let D := effectiveNumericalCurveClasses (W[X.over,I]).hom
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let L := masterOrdinaryCoordinateSubgroup N₁[X.over]
    let wt (d : D) : ℤ := lat.1.2.2.2 (lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val))
    let x : L := ⟨(0, ![1,0,0]), rfl⟩
    let y : L := ⟨(0, ![0,1,0]), rfl⟩
    let pos := D → M → ((Fin N × ℕ) →₀ A)
    let rat := M → localizedRationalGiventalSpace X.over I r hr codimension g ω
    let word : L → ℤ → rat → L → M → LocalizedBorelLoopCohomology F ℂ :=
      @masterShiftedFourierWord X I _ _ r hr codimension g ω M
    exact ∀ (b : Module.Basis (Fin N) A H) (degree : Fin N → ℕ),
      (∀ i k, k ≠ degree i → (b i) k = 0) →
      let θ (a : J) : ℤ := 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)
      let input : ℤ → pos → rat → Prop :=
        MasterFourierHomogeneousInput X I r hr codimension g ω N b degree
      let Xt := smoothCenterBlowupVariety X I r hr codimension
      ∀ (K : ℕ) (β : Module.Basis (Fin K) ℂ (OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ))
        (lifts : Fin K → H) (deg : Fin K → ℕ),
        (∀ i n, n ≠ deg i → (lifts i) n = 0 ∧ (β i) n = 0) →
        (∀ i, ConcreteCategory.hom (kirwanMapXTilde h (deg i)) ((lifts i) (deg i)) = (β i) (deg i)) →
        ∀ (w : ℤ) (p : pos) (R : rat), input w p R →
          ∃ c : Fin K → D → M → Polynomial ℂ,
            (∀ i, FourierChamberScalarWeight Set.univ wt θ (w - deg i) (c i)) ∧
            ∃ p₀ R₀, input w p₀ R₀ ∧
              (∀ (d : D) (m : M) (a : Fin N) (n : ℕ), p₀ d m (a, n) =
                ∑ i : Fin K, Polynomial.C ((c i d m).coeff n) * b.repr (lifts i) a) ∧
              ∃ p₁ R₁, input (w - 2) p₁ R₁ ∧
                ∃ p₂ R₂, input (w - 2 * ((r : ℤ) - 1)) p₂ R₂ ∧
                  word 0 0 R = word 0 0 R₀ + word 0 1 R₁ + word y (-1) R₂ : Prop) := by
  intro F A H J M D lat L wt x y pos rat word b degree hb θ input Xt K β lifts deg hdeg hkir w p R hR
  letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  letI : IsProper (W[X.over,I]).hom := inferInstance
  letI : ModObj (T).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) F := CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ F := MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ F := complexPoint_continuousSMul W[X.over,I]
  letI : Module A H := Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
  letI : ModObj (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))).X
      (masterEquivariantTarget X I).over := masterTargetModObj g
  letI : MulAction ℂˣ (ComplexPoint (masterEquivariantTarget X I).over) := masterTargetMulAction g
  letI : ContinuousSMul ℂˣ (ComplexPoint (masterEquivariantTarget X I).over) :=
    masterTarget_continuousSMul g
  haveI : Nonempty F :=
    (inferInstance : Nonempty (ComplexPoint (masterEquivariantTarget X I).over))
  haveI : Nontrivial H := borelCohomologyRing_nontrivial F
  have hC : ∀ (z : ℂ) (v : H), z • v = Polynomial.C z • v := by
    intro z v
    rw [← IsScalarTower.algebraMap_smul (A := H) (M := H) z v]
    have h1 : (algebraMap ℂ H z : H) = Polynomial.aeval (borelLambda F ℂ) (Polynomial.C z) :=
      (Polynomial.aeval_C (borelLambda F ℂ) z).symm
    rw [h1]
    rfl
  obtain ⟨e, hbulk⟩ := exists_bulk_enumeration F N b degree hb
  let degI : {a : ℕ // 0 < a} → ℕ := fun a => degree (e.symm a).1 + 2 * (e.symm a).2
  have hdegI : ∀ a, degI a = degree (e.symm a).1 + 2 * (e.symm a).2 := fun a => rfl
  have hθ : ∀ a, θ (e.symm a) = 2 - (degI a : ℤ) := fun a => by
    rw [hdegI a]
    push_cast
    ring
  have hwt : ∀ d : D, wt d = novikovCurveDegree (masterEquivariantTarget X I) d := fun d =>
    masterCurveCoordinate_degree_eq X I r hr codimension g d
  have hp : FourierPositiveInputWeight wt θ degree w p :=
    masterFourierHomogeneousInput_fpw X I r hr codimension g ω N b degree w p R hR
  let ωY : AmpleRealDivisorClass (masterEquivariantTarget X I).scheme :=
    (show AmpleRealDivisorClass (masterEquivariantTarget X I).scheme from
      (show AmpleRealDivisorClass (W[X.over,I]).left from
        (masterBlowup_left X.over I).symm ▸ ω))
  obtain ⟨⟨a, ha⟩, a', ha'⟩ :=
    masterEffectiveOrdinaryCoordinate_exists_fibre X I r hr codimension g
  obtain ⟨c, u₀, u₁, u₂, hc, hu₀, hu₁, hu₂, hmain⟩ :=
    masterHomogeneous_family_generation X I r hr codimension g ωY degI
      (fun a => ((Polynomial.X : Polynomial ℂ) ^ (e.symm a).2) • b (e.symm a).1) hbulk a a' ha ha' h
      K β lifts deg hdeg hkir w (masterFourierHatFamily X I r hr codimension g N b e degI p)
      (masterFourierHatFamily_homogeneous X I r hr codimension g N b degree hb e degI hdegI w p hp hwt)
  obtain ⟨p₀, hp₀, hf₀⟩ := masterFourierHatFamily_surjective X I r hr codimension g N b degree hb
    e degI hdegI w u₀ (fun q mb => loopOfScalars_mem_piece lifts deg (fun i n hn => (hdeg i n hn).1)
      (c q mb) (u₀ q mb) (hu₀ q mb) _ (hc q mb)) hwt
  obtain ⟨p₁, hp₁, hf₁⟩ := masterFourierHatFamily_surjective X I r hr codimension g N b degree hb
    e degI hdegI (w - 2) u₁ hu₁ hwt
  obtain ⟨p₂, hp₂, hf₂⟩ := masterFourierHatFamily_surjective X I r hr codimension g N b degree hb
    e degI hdegI (w - 2 * ((r : ℤ) - 1)) u₂ hu₂ hwt
  obtain ⟨R₀, hR₀⟩ := exists_masterFourierHomogeneousInput X I r hr codimension g ω N b degree hb
    w p₀ hp₀
  obtain ⟨R₁, hR₁⟩ := exists_masterFourierHomogeneousInput X I r hr codimension g ω N b degree hb
    (w - 2) p₁ hp₁
  obtain ⟨R₂, hR₂⟩ := exists_masterFourierHomogeneousInput X I r hr codimension g ω N b degree hb
    (w - 2 * ((r : ℤ) - 1)) p₂ hp₂
  classical
  let sgn : M → ℤ := monomialEpsilonSign e (fun a => decide (degI a % 2 = 1))
  let c' : Fin K → D → M → Polynomial ℂ := fun i d m =>
    if hm : monomialOddSquarefree e degI m then sgn m • c d (monomialEquiv e degI ⟨m, hm⟩) i else 0
  have hc' : ∀ i d m (hm : monomialOddSquarefree e degI m),
      c' i d m = sgn m • c d (monomialEquiv e degI ⟨m, hm⟩) i := fun i d m hm => dif_pos hm
  have hc0 : ∀ i d m, ¬ monomialOddSquarefree e degI m → c' i d m = 0 := fun i d m hm => dif_neg hm
  refine ⟨c', fun i => ?_, p₀, R₀, hR₀, fun d m a₀ n => ?_, p₁, R₁, hR₁, p₂, R₂, hR₂, ?_⟩
  · exact fourierChamberScalarWeight_of_monomials e degI θ hθ wt
      (fun d => novikovCurveDegree (masterEquivariantTarget X I) d) hwt sgn w (deg i)
      (fun d mb => c d mb i) (fun d mb k hk => hc d mb i k hk) (c' i) (hc' i) (hc0 i)
  · by_cases hm : monomialOddSquarefree e degI m
    · have hfam := (masterFourierHatFamily_eq X I r hr codimension g N b e degI p₀ d
        (monomialEquiv e degI ⟨m, hm⟩)).symm.trans (hf₀ d (monomialEquiv e degI ⟨m, hm⟩))
      rw [Equiv.symm_apply_apply, masterFourierLoopOfInput_eq] at hfam
      refine (coefficients_eq_of_loop hC b (sgn m) (monomialEpsilonSign_mul_self e _ m) (p₀ d m)
        (u₀ d (monomialEquiv e degI ⟨m, hm⟩)) hfam (c d (monomialEquiv e degI ⟨m, hm⟩)) lifts
        (hu₀ d (monomialEquiv e degI ⟨m, hm⟩)) a₀ n).trans ?_
      exact Finset.sum_congr rfl fun i _ => by rw [hc' i d m hm]
    · have h0 : p₀ d m = 0 := by
        refine ((fourierPositiveInputWeight_iff _ _ _ _ _).mp hp₀).1 d m ?_
        rw [monomialOddSquarefree_iff] at hm
        push_neg at hm
        obtain ⟨j, hj, hj'⟩ := hm
        refine ⟨j, ?_, hj'⟩
        have h1 := hdegI (e j)
        rw [Equiv.symm_apply_apply] at h1
        rw [Nat.odd_iff, h1] at hj
        show Odd (2 - (degree j.1 : ℤ) - 2 * (j.2 : ℤ))
        rw [Int.odd_iff]
        omega
      rw [h0, Finsupp.zero_apply]
      exact (Finset.sum_eq_zero fun i _ => by
        rw [hc0 i d m hm, Polynomial.coeff_zero, Polynomial.C_0, zero_mul]).symm
  · exact masterFourierWord_eq_sum X I r hr codimension g ω N b degree hb e hbulk a ha
      w w (w - 2) (w - 2 * ((r : ℤ) - 1)) p p₀ p₁ p₂ R R₀ R₁ R₂ hR hR₀ hR₁ hR₂
      fun V V₀ V₁ V₂ hV hV₀ hV₁ hV₂ => hmain V V₀ V₁ V₂ hV
        (fun q mb => (hV₀ q mb).trans (congrArg _ (hf₀ q mb)))
        (fun q mb => (hV₁ q mb).trans (congrArg _ (hf₁ q mb)))
        (fun q mb => (hV₂ q mb).trans (congrArg _ (hf₂ q mb)))

end HodgeAtoms
