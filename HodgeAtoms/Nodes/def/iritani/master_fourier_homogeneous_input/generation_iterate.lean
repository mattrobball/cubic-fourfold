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
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.generation
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.shift
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.linear.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.generation_iterate.operator_words
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.generation_iterate.frame_closure
import HodgeAtoms.Nodes.«def».iritani.master_shifted_fourier_word.operator
import HodgeAtoms.Nodes.«def».iritani.master_shifted_fourier_word.linear
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_basis.wordweight
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.carrier_words
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.chamber_generators.api
import Mathlib.Tactic.Ring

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

/-- Modulo the n-th step of the source filtration, every element of the source is a finite sum of
shifts of scalar combinations of homogeneous lifts of a basis of the cohomology of the blowup. -/
@[blueprint "master_fourier_homogeneous_input_generation_iterate"]
theorem masterFourierHomogeneousInput_generation_iterate (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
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
        let G := masterFourierSourceFiltration X I r hr codimension g ω N b degree
        let Λ := N₁[X.over] × (Fin 3 → ℤ)
        let Sgen : Λ := (0, ![0,0,1])
        let qgen : Λ := (0, ![0,1,-1])
        ∀ (w : ℤ) (v : G.1 w) (k : ℕ),
          ∃ c : ℕ → ℕ → Fin K → D → M → Polynomial ℂ,
            (∀ i j t, FourierChamberScalarWeight Set.univ wt θ
              (w - lat.1.2.2.2 (i • Sgen + j • qgen) - deg t) (c i j t)) ∧
            ∃ (p' : ℕ → ℕ → pos) (R' : ℕ → ℕ → rat),
              (∀ i j, input (w - lat.1.2.2.2 (i • Sgen + j • qgen)) (p' i j) (R' i j) ∧
                ∀ (d : D) (m : M) (a : Fin N) (n : ℕ), p' i j d m (a, n) =
                  ∑ t : Fin K, Polynomial.C ((c i j t d m).coeff n) * b.repr (lifts t) a) ∧
              ∃ hv : ∑ n ∈ Finset.range k, ∑ q ∈ Finset.antidiagonal n,
                  word (q.2 • y) ((q.1 : ℤ) - q.2) (R' q.1 q.2) ∈ G.1 w,
                v - ⟨_, hv⟩ ∈ G.2.1 w k : Prop) := by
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
  let y : L := ⟨(0, ![0,1,0]), rfl⟩
  let pos := D → M → ((Fin N × ℕ) →₀ A)
  let rat := M → localizedRationalGiventalSpace X.over I r hr codimension g ω
  let word : L → ℤ → rat → L → M → LocalizedBorelLoopCohomology F ℂ :=
    @masterShiftedFourierWord X I _ _ r hr codimension g ω M
  refine fun b degree hdeg => ?_
  let θ (a : J) : ℤ := 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)
  let input : ℤ → pos → rat → Prop :=
    MasterFourierHomogeneousInput X I r hr codimension g ω N b degree
  intro θ' input' Xt K β lifts deg hlifts hkirwan G Λ Sgen qgen w v k
  have hgen := masterFourierHomogeneousInput_generation X I r hr codimension g ω h N b degree hdeg
    K β lifts deg hlifts hkirwan
  have hshift := masterFourierHomogeneousInput_shift X I r hr codimension g ω N b degree hdeg
  obtain ⟨-, Ψ, hcomp, hΨ⟩ := masterShiftedFourierWord_operator X I r hr codimension g ω M
  obtain ⟨w0, wadd, wsmul⟩ := masterShiftedFourierWord_zero_linear X I r hr codimension g ω M
  let inp : ℤ → (L → M → LocalizedBorelLoopCohomology F ℂ) → Prop :=
    fun w u => ∃ p R, input w p R ∧ u = word 0 0 R
  let frame : ℤ → (L → M → LocalizedBorelLoopCohomology F ℂ) → Prop :=
    fun w u => ∃ c : Fin K → D → M → Polynomial ℂ,
      (∀ t, FourierChamberScalarWeight Set.univ wt θ (w - deg t) (c t)) ∧
      ∃ p R, input w p R ∧
        (∀ (d : D) (m : M) (a : Fin N) (n : ℕ), p d m (a, n) =
          ∑ t : Fin K, Polynomial.C ((c t d m).coeff n) * b.repr (lifts t) a) ∧
        u = word 0 0 R
  have hv := (mem_masterFourierSourceFiltration_carrier X I r hr codimension g ω N b degree w v.1).mp
    v.2
  have hcar : {x | ∃ (j : ℕ) (R : rat), (∃ p, input (w - 2 * ((r : ℤ) - 1) * (j : ℤ)) p R) ∧
        x = word (j • y) (-(j : ℤ)) R} =
      {x | ∃ (j : ℕ) (u : _), inp (w - 2 * ((r : ℤ) - 1) * (j : ℤ)) u ∧
        x = Ψ (j • y) (-(j : ℤ)) u} := by
    ext x
    constructor
    · rintro ⟨j, R, ⟨p, hp⟩, hx⟩
      exact ⟨j, word 0 0 R, ⟨p, R, hp, rfl⟩, hx.trans (hΨ _ _ R)⟩
    · rintro ⟨j, u, ⟨p, R, hp, rfl⟩, hx⟩
      exact ⟨j, R, ⟨p, hp⟩, hx.trans (hΨ _ _ R).symm⟩
  have hv' := (iff_of_eq (congrArg (fun s => v.1 ∈ Submodule.span ℂ s) hcar)).mp hv
  obtain ⟨u, hu, hsum, hdiff⟩ := exists_frame_words_of_operator Ψ hcomp y (2 * ((r : ℤ) - 1)) inp frame
    (fun w => ⟨0, 0, masterFourierHomogeneousInput_zero X I r hr codimension g ω N b degree w,
      w0.symm⟩)
    (by
      rintro w _ _ ⟨p, R, hp, rfl⟩ ⟨p', R', hp', rfl⟩
      exact ⟨p + p', R + R', masterFourierHomogeneousInput_add X I r hr codimension g ω N b degree w
        p p' R R' hp hp', (wadd R R').symm⟩)
    (by
      rintro w c _ ⟨p, R, hp, rfl⟩
      exact ⟨c • p, fun m => c • R m, masterFourierHomogeneousInput_smul X I r hr codimension g ω N b
        degree w c p R hp, (wsmul c R).symm⟩)
    (fun w => ⟨0, fun t => fourierChamberScalarWeight_zero _ _ _ _, 0, 0,
      masterFourierHomogeneousInput_zero X I r hr codimension g ω N b degree w,
      fun d m a n => frameFormula_zero _, w0.symm⟩)
    (by
      rintro w _ _ ⟨c, hc, p, R, hp, hf, rfl⟩ ⟨c', hc', p', R', hp', hf', rfl⟩
      exact ⟨fun t d m => c t d m + c' t d m, fun t => fourierChamberScalarWeight_add (hc t) (hc' t),
        p + p', R + R', masterFourierHomogeneousInput_add X I r hr codimension g ω N b degree w
          p p' R R' hp hp',
        fun d m a n => frameFormula_add (hf d m a n) (hf' d m a n), (wadd R R').symm⟩)
    (by
      rintro w α _ ⟨c, hc, p, R, hp, hf, rfl⟩
      exact ⟨fun t d m => α • c t d m, fun t => fourierChamberScalarWeight_smul α (hc t),
        α • p, fun m => α • R m, masterFourierHomogeneousInput_smul X I r hr codimension g ω N b
          degree w α p R hp,
        fun d m a n => frameFormula_smul α (hf d m a n), (wsmul α R).symm⟩)
    (by
      rintro w _ ⟨p, R, hp, rfl⟩
      obtain ⟨p', R', hp', he⟩ := (hshift w p R hp).1
      exact ⟨p', R', hp', (hΨ 0 1 R).symm.trans he⟩)
    (by
      rintro w _ ⟨p, R, hp, rfl⟩
      exact (hΨ 0 0 R).symm)
    (by
      rintro w _ ⟨p, R, hp, rfl⟩
      obtain ⟨c, hc, p₀, R₀, h₀, hf, p₁, R₁, h₁, p₂, R₂, h₂, he⟩ := hgen w p R hp
      refine ⟨word 0 0 R₀, ⟨c, hc, p₀, R₀, h₀, hf, rfl⟩, word 0 0 R₁, ⟨p₁, R₁, h₁, rfl⟩,
        word 0 0 R₂, ⟨p₂, R₂, h₂, rfl⟩, he.trans ?_⟩
      exact congrArg₂ (fun s t => word 0 0 R₀ + s + t) (hΨ 0 1 R₁) (hΨ y (-1) R₂))
    w k v.1 hv'
  have hwt : ∀ i j : ℕ, w - lat.1.2.2.2 (i • Sgen + j • qgen) =
      w - 2 * (i : ℤ) - 2 * ((r : ℤ) - 1) * (j : ℤ) := by
    intro i j
    have hg := equivariantCurveLattice_chamber_generators ℂ X.over I r hr codimension _ g
    have hS : lat.1.2.2.2 Sgen = 2 := hg.1
    have hq : lat.1.2.2.2 qgen = 2 * ((r : ℤ) - 1) := hg.2.1
    rw [map_add, map_nsmul, map_nsmul, hS, hq, nsmul_eq_mul, nsmul_eq_mul]
    ring
  choose c hc p' R' hR' hf hw using hu
  refine ⟨c, fun i j t => ?_, p', R', fun i j => ⟨?_, hf i j⟩, ?_⟩
  · rw [hwt i j]
    exact hc i j t
  · rw [hwt i j]
    exact hR' i j
  have hsumw : ∑ n ∈ Finset.range k, ∑ q ∈ Finset.antidiagonal n,
        Ψ (q.2 • y) ((q.1 : ℤ) - q.2) (u q.1 q.2) =
      ∑ n ∈ Finset.range k, ∑ q ∈ Finset.antidiagonal n,
        word (q.2 • y) ((q.1 : ℤ) - q.2) (R' q.1 q.2) :=
    Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun q _ => by
      rw [hw q.1 q.2]
      exact (hΨ _ _ _).symm
  rw [hsumw] at hsum hdiff
  have hmem := (mem_masterFourierSourceFiltration_carrier X I r hr codimension g ω N b degree w _).mpr
    ((iff_of_eq (congrArg (fun s => _ ∈ Submodule.span ℂ s) hcar)).mpr hsum)
  refine ⟨hmem, ?_⟩
  refine (mem_masterFourierSourceFiltration_level X I r hr codimension g ω N b degree w k _).mpr ?_
  refine Submodule.span_mono ?_ hdiff
  rintro x ⟨i, j, hij, _, ⟨p, R, hp, rfl⟩, rfl⟩
  exact ⟨i, j, hij, p, R, hp, (hΨ _ _ R).symm⟩

end HodgeAtoms
