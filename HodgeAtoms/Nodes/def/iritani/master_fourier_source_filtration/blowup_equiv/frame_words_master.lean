module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration
public import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.blowup_map
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.values
import HodgeAtoms.Nodes.«def».iritani.quotient_tower_lim_equiv
import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece.chamber_levels
import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece.api
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_basis.words
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.frame_values
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.generation_iterate
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.shift
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.api
import HodgeAtoms.Nodes.«def».iritani.fourier_positive_input_weight.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.blowup_equiv.cone_facts
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.blowup_equiv.word_translate
import HodgeAtoms.Nodes.«def».iritani.master_shifted_fourier_word.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.blowup_equiv.coeff_shift
import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.api
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs_unique
import HodgeAtoms.Nodes.change.fundamental_solution_tangent_coefficient.api
import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity.api
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_weight.api
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_action_coordinates
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_continuousSMul
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_flat_equations
public import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_weight
public import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex
public import HodgeAtoms.Nodes.«def».iritani.fourier_projection_maps
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.singular_cohomology_gring
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.h_scalar
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_amplitude
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_phase
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_substitution_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_parameter_space
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
public import HodgeAtoms.Nodes.«def».iritani.fourier_positive_input_weight

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj BigOperators
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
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

/-- The positive series of a scalar family over the blowup basis lifts, and the properties the
frame words need: the values of the positive series, inputs for weighted scalars, the dressed
series determined by the positive series, sums of inputs, and the shift by the monomial `y`. -/
theorem masterFourierBlowupEquiv_frame_words_master (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z)) (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass C[X.over,I].blowUp) (hhyper : DegenerationHyperplaneClasses g) (N : ℕ) :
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
    let Λ := N₁[X.over] × (Fin 3 → ℤ)
    let L := masterOrdinaryCoordinateSubgroup N₁[X.over]
    let D := effectiveNumericalCurveClasses (W[X.over,I]).hom
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let QW := lat.2.1.1
    let Ct := lat.2.1.2.2
    let wt := lat.1.2.2.2
    let coord (d : D) : QW :=
      ⟨lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val),
        ⟨masterBlowupCurveEquiv X.over I d.val,
          masterBlowupCurveEquiv_mem_effective X.over I d.property, rfl⟩⟩
    let y : L := ⟨(0, ![0,1,0]), rfl⟩
    let Sgen : Λ := (0, ![0,0,1])
    let qgen : Λ := (0, ![0,1,-1])
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let pos := D → M → ((Fin N × ℕ) →₀ A)
    let rat := M → localizedRationalGiventalSpace X.over I r hr codimension g ω
    let word : L → ℤ → rat → L → M → LocalizedBorelLoopCohomology F ℂ :=
      @masterShiftedFourierWord X I _ _ r hr codimension g ω M
    ∀ (b : Module.Basis (Fin N) A H) (one : Fin N) (degree : Fin N → ℕ),
      b one = 1 → (∀ i k, k ≠ degree i → (b i) k = 0) →
      let θ (a : J) : ℤ := 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)
      ∀ (P : MasterFourierParameterSpace X I r hr codimension g θ),
        GeometricFourierUnitFactorization X I r hr codimension g N b one degree P →
        ∀ (K : ℕ) (β : Module.Basis (Fin K) ℂ (OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ))
          (lifts : Fin K → H) (deg : Fin K → ℕ),
          (∀ i n, n ≠ deg i → (lifts i) n = 0 ∧ (β i) n = 0) →
          (∀ i, ConcreteCategory.hom (kirwanMapXTilde hhyper (deg i)) ((lifts i) (deg i)) =
            (β i) (deg i)) →
        ∃ (posF : (Fin K → Λ → M → Polynomial ℂ) → pos),
          (∀ (c : Fin K → Λ → M → Polynomial ℂ) (d : D) (m : M) (a : Fin N) (n : ℕ),
            posF c d m (a, n) =
              ∑ t, Polynomial.C ((c t (coord d) m).coeff n) * b.repr (lifts t) a) ∧
          (∀ c c', posF (c + c') = posF c + posF c') ∧
          (∀ (w : ℤ) (c : Fin K → Λ → M → Polynomial ℂ),
            (∀ t, FourierChamberScalarWeight (QW : Set Λ) wt θ (w - deg t) (c t)) →
            ∃ R, MasterFourierHomogeneousInput X I r hr codimension g ω N b degree
              w (posF c) R) ∧
          (∀ (w w' : ℤ) (p : pos) (R R' : rat),
            MasterFourierHomogeneousInput X I r hr codimension g ω N b degree w p R →
            MasterFourierHomogeneousInput X I r hr codimension g ω N b degree w' p R' →
            R = R') ∧
          (∀ (w : ℤ) (p p' : pos) (R R' : rat),
            MasterFourierHomogeneousInput X I r hr codimension g ω N b degree w p R →
            MasterFourierHomogeneousInput X I r hr codimension g ω N b degree w p' R' →
            MasterFourierHomogeneousInput X I r hr codimension g ω N b degree w
              (p + p') (R + R')) ∧
          (∀ (w : ℤ) (c : Fin K → Λ → M → Polynomial ℂ) (R : rat),
            (∀ t, FourierChamberScalarWeight (QW : Set Λ) wt θ (w - deg t) (c t)) →
            MasterFourierHomogeneousInput X I r hr codimension g ω N b degree w (posF c) R →
            ∃ R', MasterFourierHomogeneousInput X I r hr codimension g ω N b degree
                (w + wt (Sgen + qgen)) (posF (fun t l m => c t (l - (Sgen + qgen)) m)) R' ∧
              ∀ i j : ℕ, word (((j + 1 : ℕ)) • y) ((((i + 1 : ℕ) : ℤ)) - (((j + 1 : ℕ) : ℤ))) R =
                word (j • y) ((i : ℤ) - j) R') := by
  intro F A H J M Λ L D lat QW Ct wt coord y Sgen qgen Xt pos rat word b one degree hb1 hbdeg
    θ P hP K β lifts deg hlift hkir
  letI : ModObj (T).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  letI : Module A H := Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
  letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  haveI : IsProper (W[X.over,I]).hom := inferInstance
  obtain ⟨VX, VTf, UZ, hVTf, hFV⟩ :=
    masterFourierHomogeneousInput_frame_values X I r hr codimension g ω hhyper N b one degree hb1
      hbdeg P hP K β lifts deg hlift hkir
  obtain ⟨hQle, hsCt, hqCt, hyQ, hsumQ, -, -, -, -⟩ :=
    masterFourierBlowupEquiv_coneFacts X I r hr codimension g
  have hposfin : ∀ (c : Fin K → Λ → M → Polynomial ℂ) (d : D) (m : M),
      (Function.support (fun an : Fin N × ℕ =>
        ∑ t, Polynomial.C ((c t (coord d) m).coeff an.2) * b.repr (lifts t) an.1)).Finite := by
    intro c d m
    refine Set.Finite.subset (Finset.finite_toSet
      (Finset.univ.biUnion fun t =>
        (b.repr (lifts t)).support ×ˢ (c t (coord d) m).support)) ?_
    intro an han
    rw [Function.mem_support] at han
    obtain ⟨t, ht⟩ : ∃ t, Polynomial.C ((c t (coord d) m).coeff an.2) *
        b.repr (lifts t) an.1 ≠ 0 := by
      by_contra h
      push_neg at h
      exact han (Finset.sum_eq_zero fun t _ => h t)
    obtain ⟨hC, hrepr⟩ := mul_ne_zero_iff.mp ht
    have hc0 : (c t (coord d) m).coeff an.2 ≠ 0 := fun h0 => hC (by rw [h0, map_zero])
    simp only [Finset.coe_biUnion, Finset.coe_univ, Finset.coe_product, Set.mem_iUnion,
      Set.mem_univ, Set.mem_prod, true_and]
    exact ⟨t, trivial, Finsupp.mem_support_iff.mpr hrepr, Polynomial.mem_support_iff.mpr hc0⟩
  let posF : (Fin K → Λ → M → Polynomial ℂ) → pos := fun c d m =>
    Finsupp.ofSupportFinite _ (hposfin c d m)
  have hformula : ∀ (c : Fin K → Λ → M → Polynomial ℂ) (d : D) (m : M) (a : Fin N) (n : ℕ),
      posF c d m (a, n) =
        ∑ t, Polynomial.C ((c t (coord d) m).coeff n) * b.repr (lifts t) a :=
    fun c d m a n => rfl
  have hposadd : ∀ c c' : Fin K → Λ → M → Polynomial ℂ, posF (c + c') = posF c + posF c' := by
    intro c c'
    funext d m
    apply Finsupp.ext
    rintro ⟨a, n⟩
    rw [hformula, Pi.add_apply, Pi.add_apply, Finsupp.add_apply, hformula, hformula,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [Pi.add_apply, Polynomial.coeff_add, map_add, add_mul]
  have htransfer : ∀ (w' : ℤ) (c : Fin K → Λ → M → Polynomial ℂ),
      (∀ t, FourierChamberScalarWeight (QW : Set Λ) wt θ (w' - deg t) (c t)) →
      ∀ t, FourierChamberScalarWeight Set.univ (fun d => wt (coord d)) θ (w' - deg t)
        (fun d m => c t (coord d) m) := by
    intro w' c hc t
    obtain ⟨h1, h2⟩ := (fourierChamberScalarWeight_iff _ _ _ _ _).mp (hc t)
    refine (fourierChamberScalarWeight_iff _ _ _ _ _).mpr
      ⟨fun d m hd => ?_, fun d m k hk => h2 (coord d) m k hk⟩
    rcases hd with hd | hd
    · simp at hd
    · exact h1 (coord d) m (Or.inr hd)
  have hexists : ∀ (w : ℤ) (c : Fin K → Λ → M → Polynomial ℂ),
      (∀ t, FourierChamberScalarWeight (QW : Set Λ) wt θ (w - deg t) (c t)) →
      ∃ R, MasterFourierHomogeneousInput X I r hr codimension g ω N b degree w (posF c) R := by
    intro w c hc
    obtain ⟨p, R, bx, bt, cz, vx', vt', uz', hpform, hinp, -, -, -, -, -⟩ :=
      hFV w _ (htransfer w c hc)
    have hposEq : posF c = p := by
      funext d m
      apply Finsupp.ext
      rintro ⟨a, n⟩
      rw [hformula, hpform]
    exact ⟨R, by rw [hposEq]; exact hinp⟩
  have hcoeff : ∀ (w w' : ℤ) (p : pos) (R R' : rat),
      MasterFourierHomogeneousInput X I r hr codimension g ω N b degree w p R →
      MasterFourierHomogeneousInput X I r hr codimension g ω N b degree w' p R' →
      ∀ (d : D) (m : M),
        (localizedRationalGiventalToSeries X.over I r hr codimension g ω (R m)).coeff (coord d) =
          (localizedRationalGiventalToSeries X.over I r hr codimension g ω (R' m)).coeff
            (coord d) := by
    intro w w' p R R' hR hR'
    letI : ModObj (T).X W[X.over,I] := g.action
    letI : MulAction ℂˣ F := MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ F := complexPoint_continuousSMul W[X.over,I]
    letI : Module A H := Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
    letI : IsProjective W[X.over,I].hom := (masterBlowupStableMapTarget X I).2.2
    letI : IsProper W[X.over,I].hom := inferInstance
    have hdR := masterFourierHomogeneousInput_dressed X I r hr codimension g ω N b degree w p R hR
    have hdR' :=
      masterFourierHomogeneousInput_dressed X I r hr codimension g ω N b degree w' p R' hR'
    obtain ⟨ω₁, B₁, cor₁, h₁, hexp₁⟩ :=
      masterFourierDressedSeries_exists X I g N b degree p _ hdR
    obtain ⟨ω₂, B₂, cor₂, h₂, hexp₂⟩ :=
      masterFourierDressedSeries_exists X I g N b degree p _ hdR'
    letI : ModObj (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))).X
        (masterEquivariantTarget X I).over := masterTargetModObj g
    letI : MulAction ℂˣ (ComplexPoint (masterEquivariantTarget X I).over) :=
      masterTargetMulAction g
    letI : ContinuousSMul ℂˣ (ComplexPoint (masterEquivariantTarget X I).over) :=
      masterTarget_continuousSMul g
    obtain ⟨hB, hcor⟩ := geometricBorelFundamentalSolutionInputs_unique
      (masterEquivariantTarget X I) (masterTarget_action_coordinates g) B₁ B₂ cor₁ cor₂ h₁ h₂
    intro d m
    have h2m := hexp₂ d m
    have hseq : ∀ i : ℤ,
        @fundamentalSolutionTangentCoefficient _ _ _ _ _ _ _ _ _ _
            (effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap ω₂) _ B₂
            (fun a => ((Polynomial.X : A) ^ (ofLex a).2) • b (ofLex a).1)
            (fun a => decide (degree (ofLex a).1 % 2 = 1)) cor₂ b
            (fun a => decide (degree a % 2 = 1)) p d m i =
          @fundamentalSolutionTangentCoefficient _ _ _ _ _ _ _ _ _ _
            (effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap ω₁) _ B₁
            (fun a => ((Polynomial.X : A) ^ (ofLex a).2) • b (ofLex a).1)
            (fun a => decide (degree (ofLex a).1 % 2 = 1)) cor₁ b
            (fun a => decide (degree a % 2 = 1)) p d m i := by
      intro i
      by_cases hsq : ∀ j, decide (degree (ofLex j).1 % 2 = 1) = true → m j ≤ 1
      · rw [@fundamentalSolutionTangentCoefficient_eq_sum _ _ _ _ _ _ _ _ _ _
              (effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap ω₂) _ B₂
              (fun a => ((Polynomial.X : A) ^ (ofLex a).2) • b (ofLex a).1)
              (fun a => decide (degree (ofLex a).1 % 2 = 1)) cor₂ b
              (fun a => decide (degree a % 2 = 1)) p d m i hsq,
            @fundamentalSolutionTangentCoefficient_eq_sum _ _ _ _ _ _ _ _ _ _
              (effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap ω₁) _ B₁
              (fun a => ((Polynomial.X : A) ^ (ofLex a).2) • b (ofLex a).1)
              (fun a => decide (degree (ofLex a).1 % 2 = 1)) cor₁ b
              (fun a => decide (degree a % 2 = 1)) p d m i hsq]
        have hanti : @Finset.HasAntidiagonal.antidiagonal _ _
              (effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap ω₂) d =
            @Finset.HasAntidiagonal.antidiagonal _ _
              (effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap ω₁) d :=
          congrFun (@Finset.HasAntidiagonal.congr _ _
            (effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap ω₂)
            (effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap ω₁)) d
        rw [hanti, ← hB, ← hcor]
      · rw [@fundamentalSolutionTangentCoefficient_eq_zero_of_not_squarefree _ _ _ _ _ _ _ _ _ _
              (effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap ω₂) _ B₂
              (fun a => ((Polynomial.X : A) ^ (ofLex a).2) • b (ofLex a).1)
              (fun a => decide (degree (ofLex a).1 % 2 = 1)) cor₂ b
              (fun a => decide (degree a % 2 = 1)) p d m i hsq,
            @fundamentalSolutionTangentCoefficient_eq_zero_of_not_squarefree _ _ _ _ _ _ _ _ _ _
              (effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap ω₁) _ B₁
              (fun a => ((Polynomial.X : A) ^ (ofLex a).2) • b (ofLex a).1)
              (fun a => decide (degree (ofLex a).1 % 2 = 1)) cor₁ b
              (fun a => decide (degree a % 2 = 1)) p d m i hsq]
    have hseqf : @fundamentalSolutionTangentCoefficient _ _ _ _ _ _ _ _ _ _
          (effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap ω₂) _ B₂
          (fun a => ((Polynomial.X : A) ^ (ofLex a).2) • b (ofLex a).1)
          (fun a => decide (degree (ofLex a).1 % 2 = 1)) cor₂ b
          (fun a => decide (degree a % 2 = 1)) p d m =
        @fundamentalSolutionTangentCoefficient _ _ _ _ _ _ _ _ _ _
          (effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap ω₁) _ B₁
          (fun a => ((Polynomial.X : A) ^ (ofLex a).2) • b (ofLex a).1)
          (fun a => decide (degree (ofLex a).1 % 2 = 1)) cor₁ b
          (fun a => decide (degree a % 2 = 1)) p d m := funext hseq
    have h2' : BorelLoopExpansionAtInfinity F ℂ
        ((localizedRationalGiventalToSeries X.over I r hr codimension g ω (R' m)).coeff
          ⟨lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val),
            ⟨masterBlowupCurveEquiv X.over I d.val,
              masterBlowupCurveEquiv_mem_effective X.over I d.property, rfl⟩⟩)
        (@fundamentalSolutionTangentCoefficient _ _ _ _ _ _ _ _ _ _
          (effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap ω₁) _ B₁
          (fun a => ((Polynomial.X : A) ^ (ofLex a).2) • b (ofLex a).1)
          (fun a => decide (degree (ofLex a).1 % 2 = 1)) cor₁ b
          (fun a => decide (degree a % 2 = 1)) p d m) := hseqf ▸ h2m
    exact borelLoopExpansionAtInfinity_eq_of_same F ℂ (hexp₁ d m) h2'
  have hcoord : ∀ ℓ : QW, ∃ d : D, coord d = ℓ := by
    intro ℓ
    letI : IsProper ((masterBlowupCentre X.over I).blowUpπ ≫
      (X.over ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom) :=
      masterBlowup_blowUpπ_comp_hom_isProper X.over I
    have hcoord' := equivariantCurveLattice_coordinates (K := ℂ) ℂ X.over I r hr codimension
      _ g
    have hℓ : ℓ.val ∈ (effectiveNumericalCurveClasses
        ((masterBlowupCentre X.over I).blowUpπ ≫
          (X.over ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom)).map lat.1.2.1 := by
      rw [← hcoord'.2]
      exact ℓ.property
    obtain ⟨δ, hδ, hδeq⟩ := AddSubmonoid.mem_map.mp hℓ
    refine ⟨⟨(masterBlowupCurveEquiv X.over I).symm δ,
      masterBlowupCurveEquiv_symm_mem_effective X.over I hδ⟩, ?_⟩
    apply Subtype.ext
    show lat.1.2.1 (masterBlowupCurveEquiv X.over I
      ((masterBlowupCurveEquiv X.over I).symm δ)) = ℓ.val
    rw [AddEquiv.apply_symm_apply]
    exact hδeq
  have hdet : ∀ (w w' : ℤ) (p : pos) (R R' : rat),
      MasterFourierHomogeneousInput X I r hr codimension g ω N b degree w p R →
      MasterFourierHomogeneousInput X I r hr codimension g ω N b degree w' p R' → R = R' := by
    intro w w' p R R' hR hR'
    have hfinj : Function.Injective
        (localizedRationalGiventalToSeries X.over I r hr codimension g ω) :=
      localizedRationalGiventalToSeries_injective X.over I r hr codimension g ω
    funext m
    apply hfinj
    ext q
    obtain ⟨d, rfl⟩ := hcoord q
    exact hcoeff w w' p R R' hR hR' d m
  have haddInp : ∀ (w : ℤ) (p p' : pos) (R R' : rat),
      MasterFourierHomogeneousInput X I r hr codimension g ω N b degree w p R →
      MasterFourierHomogeneousInput X I r hr codimension g ω N b degree w p' R' →
      MasterFourierHomogeneousInput X I r hr codimension g ω N b degree w (p + p') (R + R') := by
    intro w p p' R R' hR hR'
    have hwR := masterFourierHomogeneousInput_weight X I r hr codimension g ω N b degree w p R hR
    have hwR' :=
      masterFourierHomogeneousInput_weight X I r hr codimension g ω N b degree w p' R' hR'
    have hw : FourierPositiveInputWeight (fun d => wt (coord d)) θ degree w (p + p') := by
      obtain ⟨hw1, hw2⟩ := (fourierPositiveInputWeight_iff _ _ _ _ _).mp hwR
      obtain ⟨hw1', hw2'⟩ := (fourierPositiveInputWeight_iff _ _ _ _ _).mp hwR'
      refine (fourierPositiveInputWeight_iff _ _ _ _ _).mpr ⟨fun d m hd => by
        rw [Pi.add_apply, Pi.add_apply, hw1 d m hd, hw1' d m hd, add_zero],
        fun d m a z k hk => ?_⟩
      rw [Pi.add_apply, Pi.add_apply, Finsupp.add_apply, Polynomial.coeff_add] at hk
      by_cases hx : ((p d m) (a, z)).coeff k = 0
      · rw [hx, zero_add] at hk
        exact hw2' d m a z k hk
      · exact hw2 d m a z k hx
    have hd : MasterFourierDressedSeries X I g N b degree (p + p')
        (fun d m => (localizedRationalGiventalToSeries
          X.over I r hr codimension g ω ((R + R') m)).coeff (coord d)) := by
      have hdR := masterFourierHomogeneousInput_dressed X I r hr codimension g ω N b degree w p
        R hR
      have hdR' := masterFourierHomogeneousInput_dressed X I r hr codimension g ω N b degree w
        p' R' hR'
      obtain ⟨ω₁, B₁, cor₁, h₁, hexp₁⟩ :=
        masterFourierDressedSeries_exists X I g N b degree p _ hdR
      obtain ⟨ω₂, B₂, cor₂, h₂, hexp₂⟩ :=
        masterFourierDressedSeries_exists X I g N b degree p' _ hdR'
      letI : ModObj (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))).X
          (masterEquivariantTarget X I).over := masterTargetModObj g
      letI : MulAction ℂˣ (ComplexPoint (masterEquivariantTarget X I).over) :=
        masterTargetMulAction g
      letI : ContinuousSMul ℂˣ (ComplexPoint (masterEquivariantTarget X I).over) :=
        masterTarget_continuousSMul g
      obtain ⟨hB, hcor⟩ := geometricBorelFundamentalSolutionInputs_unique
        (masterEquivariantTarget X I) (masterTarget_action_coordinates g) B₁ B₂ cor₁ cor₂ h₁ h₂
      have htang : ∀ (pp : pos) (d : D) (m : M) (i : ℤ),
          @fundamentalSolutionTangentCoefficient _ _ _ _ _ _ _ _ _ _
              (effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap ω₂) _ B₂
              (fun a => ((Polynomial.X : A) ^ (ofLex a).2) • b (ofLex a).1)
              (fun a => decide (degree (ofLex a).1 % 2 = 1)) cor₂ b
              (fun a => decide (degree a % 2 = 1)) pp d m i =
            @fundamentalSolutionTangentCoefficient _ _ _ _ _ _ _ _ _ _
              (effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap ω₁) _ B₁
              (fun a => ((Polynomial.X : A) ^ (ofLex a).2) • b (ofLex a).1)
              (fun a => decide (degree (ofLex a).1 % 2 = 1)) cor₁ b
              (fun a => decide (degree a % 2 = 1)) pp d m i := by
        intro pp d m i
        by_cases hsq : ∀ j, decide (degree (ofLex j).1 % 2 = 1) = true → m j ≤ 1
        · rw [@fundamentalSolutionTangentCoefficient_eq_sum _ _ _ _ _ _ _ _ _ _
                (effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap ω₂) _ B₂
                (fun a => ((Polynomial.X : A) ^ (ofLex a).2) • b (ofLex a).1)
                (fun a => decide (degree (ofLex a).1 % 2 = 1)) cor₂ b
                (fun a => decide (degree a % 2 = 1)) pp d m i hsq,
              @fundamentalSolutionTangentCoefficient_eq_sum _ _ _ _ _ _ _ _ _ _
                (effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap ω₁) _ B₁
                (fun a => ((Polynomial.X : A) ^ (ofLex a).2) • b (ofLex a).1)
                (fun a => decide (degree (ofLex a).1 % 2 = 1)) cor₁ b
                (fun a => decide (degree a % 2 = 1)) pp d m i hsq]
          have hanti : @Finset.HasAntidiagonal.antidiagonal _ _
                (effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap ω₂) d =
              @Finset.HasAntidiagonal.antidiagonal _ _
                (effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap ω₁) d :=
            congrFun (@Finset.HasAntidiagonal.congr _ _
              (effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap ω₂)
              (effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap ω₁)) d
          rw [hanti, ← hB, ← hcor]
        · rw [@fundamentalSolutionTangentCoefficient_eq_zero_of_not_squarefree _ _ _ _ _ _ _ _ _ _
                (effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap ω₂) _ B₂
                (fun a => ((Polynomial.X : A) ^ (ofLex a).2) • b (ofLex a).1)
                (fun a => decide (degree (ofLex a).1 % 2 = 1)) cor₂ b
                (fun a => decide (degree a % 2 = 1)) pp d m i hsq,
              @fundamentalSolutionTangentCoefficient_eq_zero_of_not_squarefree _ _ _ _ _ _ _ _ _ _
                (effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap ω₁) _ B₁
                (fun a => ((Polynomial.X : A) ^ (ofLex a).2) • b (ofLex a).1)
                (fun a => decide (degree (ofLex a).1 % 2 = 1)) cor₁ b
                (fun a => decide (degree a % 2 = 1)) pp d m i hsq]
      have hpoly : ∀ (q q' : (Fin N × ℕ) →₀ Polynomial ℂ) (d : D) (m : M) (i : ℤ),
          fundamentalSolutionPolynomialCoefficient B₁
              (fun a => ((Polynomial.X : A) ^ (ofLex a).2) • b (ofLex a).1)
              (fun a => decide (degree (ofLex a).1 % 2 = 1)) cor₁ b
              (fun a => decide (degree a % 2 = 1)) (q + q') d m i =
            fundamentalSolutionPolynomialCoefficient B₁
              (fun a => ((Polynomial.X : A) ^ (ofLex a).2) • b (ofLex a).1)
              (fun a => decide (degree (ofLex a).1 % 2 = 1)) cor₁ b
              (fun a => decide (degree a % 2 = 1)) q d m i +
            fundamentalSolutionPolynomialCoefficient B₁
              (fun a => ((Polynomial.X : A) ^ (ofLex a).2) • b (ofLex a).1)
              (fun a => decide (degree (ofLex a).1 % 2 = 1)) cor₁ b
              (fun a => decide (degree a % 2 = 1)) q' d m i := by
        intro q q' d m i
        unfold fundamentalSolutionPolynomialCoefficient
        rw [Finsupp.sum_add_index']
        · intro a
          simp
        · intro a c₁ c₂
          by_cases h : i ≤ (a.2 : ℤ) <;> simp [h, add_smul]
      have htangadd : ∀ (d : D) (m : M),
          @fundamentalSolutionTangentCoefficient _ _ _ _ _ _ _ _ _ _
              (effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap ω₁) _ B₁
              (fun a => ((Polynomial.X : A) ^ (ofLex a).2) • b (ofLex a).1)
              (fun a => decide (degree (ofLex a).1 % 2 = 1)) cor₁ b
              (fun a => decide (degree a % 2 = 1)) (p + p') d m =
            @fundamentalSolutionTangentCoefficient _ _ _ _ _ _ _ _ _ _
              (effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap ω₁) _ B₁
              (fun a => ((Polynomial.X : A) ^ (ofLex a).2) • b (ofLex a).1)
              (fun a => decide (degree (ofLex a).1 % 2 = 1)) cor₁ b
              (fun a => decide (degree a % 2 = 1)) p d m +
            @fundamentalSolutionTangentCoefficient _ _ _ _ _ _ _ _ _ _
              (effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap ω₁) _ B₁
              (fun a => ((Polynomial.X : A) ^ (ofLex a).2) • b (ofLex a).1)
              (fun a => decide (degree (ofLex a).1 % 2 = 1)) cor₁ b
              (fun a => decide (degree a % 2 = 1)) p' d m := by
        intro d m
        funext i
        by_cases hsq : ∀ j, decide (degree (ofLex j).1 % 2 = 1) = true → m j ≤ 1
        · rw [@fundamentalSolutionTangentCoefficient_eq_sum _ _ _ _ _ _ _ _ _ _
                (effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap ω₁) _ B₁
                (fun a => ((Polynomial.X : A) ^ (ofLex a).2) • b (ofLex a).1)
                (fun a => decide (degree (ofLex a).1 % 2 = 1)) cor₁ b
                (fun a => decide (degree a % 2 = 1)) (p + p') d m i hsq, Pi.add_apply,
              @fundamentalSolutionTangentCoefficient_eq_sum _ _ _ _ _ _ _ _ _ _
                (effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap ω₁) _ B₁
                (fun a => ((Polynomial.X : A) ^ (ofLex a).2) • b (ofLex a).1)
                (fun a => decide (degree (ofLex a).1 % 2 = 1)) cor₁ b
                (fun a => decide (degree a % 2 = 1)) p d m i hsq,
              @fundamentalSolutionTangentCoefficient_eq_sum _ _ _ _ _ _ _ _ _ _
                (effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap ω₁) _ B₁
                (fun a => ((Polynomial.X : A) ^ (ofLex a).2) • b (ofLex a).1)
                (fun a => decide (degree (ofLex a).1 % 2 = 1)) cor₁ b
                (fun a => decide (degree a % 2 = 1)) p' d m i hsq,
              ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun d₁ _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun m₁ _ => ?_
          dsimp only
          erw [Pi.add_apply, Pi.add_apply, hpoly, smul_add]
        · rw [@fundamentalSolutionTangentCoefficient_eq_zero_of_not_squarefree _ _ _ _ _ _ _ _ _ _
                (effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap ω₁) _ B₁
                (fun a => ((Polynomial.X : A) ^ (ofLex a).2) • b (ofLex a).1)
                (fun a => decide (degree (ofLex a).1 % 2 = 1)) cor₁ b
                (fun a => decide (degree a % 2 = 1)) (p + p') d m i hsq, Pi.add_apply,
              @fundamentalSolutionTangentCoefficient_eq_zero_of_not_squarefree _ _ _ _ _ _ _ _ _ _
                (effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap ω₁) _ B₁
                (fun a => ((Polynomial.X : A) ^ (ofLex a).2) • b (ofLex a).1)
                (fun a => decide (degree (ofLex a).1 % 2 = 1)) cor₁ b
                (fun a => decide (degree a % 2 = 1)) p d m i hsq,
              @fundamentalSolutionTangentCoefficient_eq_zero_of_not_squarefree _ _ _ _ _ _ _ _ _ _
                (effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap ω₁) _ B₁
                (fun a => ((Polynomial.X : A) ^ (ofLex a).2) • b (ofLex a).1)
                (fun a => decide (degree (ofLex a).1 % 2 = 1)) cor₁ b
                (fun a => decide (degree a % 2 = 1)) p' d m i hsq, add_zero]
      refine masterFourierDressedSeries_mk X I g N b degree (p + p') _ ω₁ B₁ cor₁ h₁
        (fun d m => ?_)
      have hcoeffeq : (localizedRationalGiventalToSeries
            X.over I r hr codimension g ω ((R + R') m)).coeff (coord d) =
          (localizedRationalGiventalToSeries
            X.over I r hr codimension g ω (R m)).coeff (coord d) +
          (localizedRationalGiventalToSeries
            X.over I r hr codimension g ω (R' m)).coeff (coord d) := by
        rw [Pi.add_apply, map_add]
        rfl
      rw [hcoeffeq, htangadd d m]
      have h2m : BorelLoopExpansionAtInfinity F ℂ
          ((localizedRationalGiventalToSeries X.over I r hr codimension g ω (R' m)).coeff
            (coord d))
          (@fundamentalSolutionTangentCoefficient _ _ _ _ _ _ _ _ _ _
            (effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap ω₁) _ B₁
            (fun a => ((Polynomial.X : A) ^ (ofLex a).2) • b (ofLex a).1)
            (fun a => decide (degree (ofLex a).1 % 2 = 1)) cor₁ b
            (fun a => decide (degree a % 2 = 1)) p' d m) :=
        (funext fun i => htang p' d m i) ▸ hexp₂ d m
      exact borelLoopExpansionAtInfinity_add (Y := ComplexPoint W[X.over,I]) (R := ℂ)
        (hexp₁ d m) h2m
    exact masterFourierHomogeneousInput_of_weight_dressed X I r hr codimension g ω N b degree
      w (p + p') (R + R') hw hd
  have hshiftInp : ∀ (w : ℤ) (c : Fin K → Λ → M → Polynomial ℂ) (R : rat),
      (∀ t, FourierChamberScalarWeight (QW : Set Λ) wt θ (w - deg t) (c t)) →
      MasterFourierHomogeneousInput X I r hr codimension g ω N b degree w (posF c) R →
      ∃ R', MasterFourierHomogeneousInput X I r hr codimension g ω N b degree
          (w + wt (Sgen + qgen)) (posF (fun t l m => c t (l - (Sgen + qgen)) m)) R' ∧
        ∀ i j : ℕ, word (((j + 1 : ℕ)) • y) ((((i + 1 : ℕ) : ℤ)) - (((j + 1 : ℕ) : ℤ))) R =
          word (j • y) ((i : ℤ) - j) R' := by
    intro w c R hc hRin
    have hδQ : Sgen + qgen ∈ QW := hsumQ ▸ hyQ
    have hcshift : ∀ t, FourierChamberScalarWeight (QW : Set Λ) wt θ
        (w + wt (Sgen + qgen) - deg t) (fun l m => c t (l - (Sgen + qgen)) m) := by
      intro t
      obtain ⟨h1, h2⟩ := (fourierChamberScalarWeight_iff _ _ _ _ _).mp (hc t)
      refine (fourierChamberScalarWeight_iff _ _ _ _ _).mpr
        ⟨fun l m hl => ?_, fun l m k hk => ?_⟩
      · rcases hl with hl | hl
        · apply h1
          left
          intro hmem
          have hmem2 : l - (Sgen + qgen) + (Sgen + qgen) ∈ QW := QW.add_mem hmem hδQ
          rw [sub_add_cancel] at hmem2
          exact hl hmem2
        · exact h1 (l - (Sgen + qgen)) m (Or.inr hl)
      · have hk' := h2 (l - (Sgen + qgen)) m k hk
        have hwtd : wt l = wt (l - (Sgen + qgen)) + wt (Sgen + qgen) := by
          conv_lhs => rw [← sub_add_cancel l (Sgen + qgen)]
          rw [map_add]
        omega
    obtain ⟨p', R', bx, bt, cz, vx', vt', uz', hpform, hinp, -, -, -, -, -⟩ :=
      hFV (w + wt (Sgen + qgen)) _ (htransfer _ _ hcshift)
    have hposEq : posF (fun t l m => c t (l - (Sgen + qgen)) m) = p' := by
      funext d m
      apply Finsupp.ext
      rintro ⟨a, n⟩
      simp only [hformula, hpform]
    have hR' : MasterFourierHomogeneousInput X I r hr codimension g ω N b degree
        (w + wt (Sgen + qgen)) (posF (fun t l m => c t (l - (Sgen + qgen)) m)) R' := by
      rw [hposEq]; exact hinp
    refine ⟨R', hR', ?_⟩
    intro i j
    funext l m
    change masterShiftedFourierWord X I r hr codimension g ω (((j + 1 : ℕ)) • y)
        ((((i + 1 : ℕ) : ℤ)) - (((j + 1 : ℕ) : ℤ))) R l m =
      masterShiftedFourierWord X I r hr codimension g ω (j • y) ((i : ℤ) - j) R' l m
    rw [masterShiftedFourierWord_apply, masterShiftedFourierWord_apply]
    have hk : (((i + 1 : ℕ) : ℤ)) - (((j + 1 : ℕ) : ℤ)) = (i : ℤ) - (j : ℤ) := by
      push_cast
      ring
    rw [hk]
    have hδ : l - ((j + 1 : ℕ)) • y = (l - j • y) - y := by
      rw [succ_nsmul]
      abel
    rw [hδ]
    exact (masterFourierBlowupEquiv_word_translate X I r hr codimension g ω ((i : ℤ) - (j : ℤ)) y
      (R m) (R' m) (fun e => masterFourierBlowupEquiv_coeff_shift X I r hr codimension g ω N b
        degree K deg lifts posF hformula w c hc R hRin R' hR' e m) (l - j • y)).symm
  exact ⟨posF, hformula, hposadd, hexists, hdet, haddInp, hshiftInp⟩

end HodgeAtoms
