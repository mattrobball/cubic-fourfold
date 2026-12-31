module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration
public import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.blowup_map
import HodgeAtoms.Nodes.«def».iritani.quotient_tower_lim_equiv
import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece.chamber_levels
import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece.api
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_basis.words
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.api
import HodgeAtoms.Nodes.«def».iritani.fourier_positive_input_weight.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.blowup_equiv.cone_facts
import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series.api
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_continuousSMul
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_action_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.api
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs_unique
import HodgeAtoms.Nodes.change.fundamental_solution_tangent_coefficient.api
import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity.api
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_weight.api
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

import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.blowup_equiv.tangent_shift
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.blowup_equiv.coord_injective
import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup.by_curves
import Mathlib.Tactic.Abel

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


/-- The ambient coefficients of the input of the shifted scalars are the ambient coefficients
of the original input translated by `y`: at effective coordinates this is the dressed-series
coefficient relation (the tangent coefficient of the shifted positive series is the shifted
tangent coefficient), and off the effective coordinates both sides vanish. -/
theorem masterFourierBlowupEquiv_coeff_shift (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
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
    let pos := D → M → ((Fin N × ℕ) →₀ A)
    let rat := M → localizedRationalGiventalSpace X.over I r hr codimension g ω
    ∀ (b : Module.Basis (Fin N) A H) (degree : Fin N → ℕ),
      let θ (a : J) : ℤ := 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)
      let input : ℤ → pos → rat → Prop :=
        MasterFourierHomogeneousInput X I r hr codimension g ω N b degree
      ∀ (K : ℕ) (deg : Fin K → ℕ) (lifts : Fin K → H)
        (posF : (Fin K → Λ → M → Polynomial ℂ) → pos),
        (∀ (c : Fin K → Λ → M → Polynomial ℂ) (d : D) (m : M) (a : Fin N) (n : ℕ),
          posF c d m (a, n) =
            ∑ t, Polynomial.C ((c t (coord d) m).coeff n) * b.repr (lifts t) a) →
        ∀ (w : ℤ) (c : Fin K → Λ → M → Polynomial ℂ),
          (∀ t, FourierChamberScalarWeight (QW : Set Λ) wt θ (w - deg t) (c t)) →
          ∀ (R : rat), input w (posF c) R →
            ∀ (R' : rat), input (w + wt (Sgen + qgen))
                (posF (fun t l m => c t (l - (Sgen + qgen)) m)) R' →
              ∀ (e : L) (m : M),
                (intoAmbientLocalizedGiventalSpace X.over I r hr codimension g ω (R' m)).coeff e =
                  (intoAmbientLocalizedGiventalSpace X.over I r hr codimension g ω (R m)).coeff
                    (e - y) := by
  intro F A H J M Λ L D lat QW Ct wt coord y Sgen qgen pos rat b degree θ input K deg lifts
    posF hposF w c hc R hR R' hR'
  haveI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  haveI : IsProper (W[X.over,I]).hom := inferInstance
  letI : ModObj (T).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  letI : Module A H := Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
  obtain ⟨-, -, -, hyQ, hsumQ, -, -, -, -⟩ :=
    masterFourierBlowupEquiv_coneFacts X I r hr codimension g
  have hδQ : Sgen + qgen ∈ QW := by rw [hsumQ]; exact hyQ
  have hcoordInj : Function.Injective coord :=
    masterFourierBlowupEquiv_coord_injective X I r hr codimension g
  have hcoordaddval : ∀ d₁ d₂ : D, (coord (d₁ + d₂)).val =
      (coord d₁).val + (coord d₂).val := by
    intro d₁ d₂
    show lat.1.2.1 (masterBlowupCurveEquiv X.over I (d₁ + d₂).val) =
      lat.1.2.1 (masterBlowupCurveEquiv X.over I d₁.val) +
        lat.1.2.1 (masterBlowupCurveEquiv X.over I d₂.val)
    rw [show (d₁ + d₂).val = d₁.val + d₂.val from rfl]
    simp only [map_add]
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
  obtain ⟨dδ, hdδ⟩ := hcoord ⟨Sgen + qgen, hδQ⟩
  have hdδval : (coord dδ).val = Sgen + qgen := congrArg Subtype.val hdδ
  have hc1 : ∀ t, ∀ l m, l ∉ (QW : Set Λ) ∨ (∃ j, Odd (θ j) ∧ 1 < m j) → c t l m = 0 :=
    fun t => ((fourierChamberScalarWeight_iff _ _ _ _ _).mp (hc t)).1
  have hshiftp : ∀ (e : D) (m₁ : M),
      posF (fun t l m => c t (l - (Sgen + qgen)) m) (e + dδ) m₁ = posF c e m₁ := by
    intro e m₁
    apply Finsupp.ext
    rintro ⟨a, n⟩
    rw [hposF, hposF]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hcd : (↑(coord (e + dδ)) : Λ) = (coord e).val + (Sgen + qgen) := by
      have h1 : (coord (e + dδ)).val = (coord e).val + (coord dδ).val :=
        hcoordaddval e dδ
      rw [hdδval] at h1
      exact h1
    rw [hcd, add_sub_cancel_right]
  have hzerop : ∀ (d₁ : D) (m₁ : M), (∀ e, d₁ ≠ e + dδ) →
      posF (fun t l m => c t (l - (Sgen + qgen)) m) d₁ m₁ = 0 := by
    intro d₁ m₁ h1
    apply Finsupp.ext
    rintro ⟨a, n⟩
    rw [hposF]
    have hnotmem : ((coord d₁).val - (Sgen + qgen)) ∉ QW := by
      intro hmem
      obtain ⟨e, he⟩ := hcoord ⟨(coord d₁).val - (Sgen + qgen), hmem⟩
      have hval : (coord (e + dδ)).val = (coord d₁).val := by
        rw [hcoordaddval, hdδval, congrArg Subtype.val he, sub_add_cancel]
      exact h1 e (hcoordInj (Subtype.ext hval)).symm
    simp [hc1 _ _ _ (Or.inl hnotmem)]
  have hdR := masterFourierHomogeneousInput_dressed X I r hr codimension g ω N b degree w
    (posF c) R hR
  have hdR' := masterFourierHomogeneousInput_dressed X I r hr codimension g ω N b degree
    (w + wt (Sgen + qgen)) (posF (fun t l m => c t (l - (Sgen + qgen)) m)) R' hR'
  obtain ⟨ω₁, B₁, cor₁, h₁, hexp₁⟩ :=
    masterFourierDressedSeries_exists X I g N b degree (posF c) _ hdR
  obtain ⟨ω₂, B₂, cor₂, h₂, hexp₂⟩ :=
    masterFourierDressedSeries_exists X I g N b degree
      (posF (fun t l m => c t (l - (Sgen + qgen)) m)) _ hdR'
  letI : ModObj (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))).X
      (masterEquivariantTarget X I).over := masterTargetModObj g
  letI : MulAction ℂˣ (ComplexPoint (masterEquivariantTarget X I).over) :=
    masterTargetMulAction g
  letI : ContinuousSMul ℂˣ (ComplexPoint (masterEquivariantTarget X I).over) :=
    masterTarget_continuousSMul g
  obtain ⟨hB, hcor⟩ := geometricBorelFundamentalSolutionInputs_unique
    (masterEquivariantTarget X I) (masterTarget_action_coordinates g) B₁ B₂ cor₁ cor₂ h₁ h₂
  have hTCtrans : ∀ (d : D) (m : M) (i : ℤ),
      @fundamentalSolutionTangentCoefficient _ _ _ _ _ _ _ _ _ _
          (effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap ω₂) _ B₂
          (fun a => ((Polynomial.X : A) ^ (ofLex a).2) • b (ofLex a).1)
          (fun a => decide (degree (ofLex a).1 % 2 = 1)) cor₂ b
          (fun a => decide (degree a % 2 = 1))
          (posF (fun t l m => c t (l - (Sgen + qgen)) m)) d m i =
        @fundamentalSolutionTangentCoefficient _ _ _ _ _ _ _ _ _ _
          (effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap ω₁) _ B₁
          (fun a => ((Polynomial.X : A) ^ (ofLex a).2) • b (ofLex a).1)
          (fun a => decide (degree (ofLex a).1 % 2 = 1)) cor₁ b
          (fun a => decide (degree a % 2 = 1))
          (posF (fun t l m => c t (l - (Sgen + qgen)) m)) d m i := by
    intro d m i
    by_cases hsq : ∀ j, decide (degree (ofLex j).1 % 2 = 1) = true → m j ≤ 1
    · rw [@fundamentalSolutionTangentCoefficient_eq_sum _ _ _ _ _ _ _ _ _ _
            (effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap ω₂) _ B₂
            (fun a => ((Polynomial.X : A) ^ (ofLex a).2) • b (ofLex a).1)
            (fun a => decide (degree (ofLex a).1 % 2 = 1)) cor₂ b
            (fun a => decide (degree a % 2 = 1))
            (posF (fun t l m => c t (l - (Sgen + qgen)) m)) d m i hsq,
          @fundamentalSolutionTangentCoefficient_eq_sum _ _ _ _ _ _ _ _ _ _
            (effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap ω₁) _ B₁
            (fun a => ((Polynomial.X : A) ^ (ofLex a).2) • b (ofLex a).1)
            (fun a => decide (degree (ofLex a).1 % 2 = 1)) cor₁ b
            (fun a => decide (degree a % 2 = 1))
            (posF (fun t l m => c t (l - (Sgen + qgen)) m)) d m i hsq]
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
          (fun a => decide (degree a % 2 = 1))
          (posF (fun t l m => c t (l - (Sgen + qgen)) m)) d m i hsq,
        @fundamentalSolutionTangentCoefficient_eq_zero_of_not_squarefree _ _ _ _ _ _ _ _ _ _
          (effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap ω₁) _ B₁
          (fun a => ((Polynomial.X : A) ^ (ofLex a).2) • b (ofLex a).1)
          (fun a => decide (degree (ofLex a).1 % 2 = 1)) cor₁ b
          (fun a => decide (degree a % 2 = 1))
          (posF (fun t l m => c t (l - (Sgen + qgen)) m)) d m i hsq]
  have hinjδ : Function.Injective (· + dδ : D → D) :=
    fun a b hab => Subtype.ext (add_right_cancel (congrArg Subtype.val hab))
  have hTCshift : ∀ (d' : D) (m : M) (i : ℤ),
      @fundamentalSolutionTangentCoefficient _ _ _ _ _ _ _ _ _ _
          (effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap ω₁) _ B₁
          (fun a => ((Polynomial.X : A) ^ (ofLex a).2) • b (ofLex a).1)
          (fun a => decide (degree (ofLex a).1 % 2 = 1)) cor₁ b
          (fun a => decide (degree a % 2 = 1))
          (posF (fun t l m => c t (l - (Sgen + qgen)) m)) ((d' + dδ : D)) m i =
        @fundamentalSolutionTangentCoefficient _ _ _ _ _ _ _ _ _ _
          (effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap ω₁) _ B₁
          (fun a => ((Polynomial.X : A) ^ (ofLex a).2) • b (ofLex a).1)
          (fun a => decide (degree (ofLex a).1 % 2 = 1)) cor₁ b
          (fun a => decide (degree a % 2 = 1)) (posF c) d' m i :=
    fun d' m i => @masterFourierBlowupEquiv_tangent_shift _ _ _ _ _ _ _ _ _ _
      (effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap ω₁) _
      _ _ _ _ _ _ dδ hinjδ _ _ hshiftp hzerop d' m i
  have hTCzero : ∀ (d : D) (m : M), (coord d).val - (Sgen + qgen) ∉ QW → ∀ i,
      @fundamentalSolutionTangentCoefficient _ _ _ _ _ _ _ _ _ _
          (effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap ω₁) _ B₁
          (fun a => ((Polynomial.X : A) ^ (ofLex a).2) • b (ofLex a).1)
          (fun a => decide (degree (ofLex a).1 % 2 = 1)) cor₁ b
          (fun a => decide (degree a % 2 = 1))
          (posF (fun t l m => c t (l - (Sgen + qgen)) m)) d m i = 0 := by
    intro d m hmem i
    by_cases hsq : ∀ j, decide (degree (ofLex j).1 % 2 = 1) = true → m j ≤ 1
    · rw [@fundamentalSolutionTangentCoefficient_eq_sum _ _ _ _ _ _ _ _ _ _
          (effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap ω₁) _ B₁
          (fun a => ((Polynomial.X : A) ^ (ofLex a).2) • b (ofLex a).1)
          (fun a => decide (degree (ofLex a).1 % 2 = 1)) cor₁ b
          (fun a => decide (degree a % 2 = 1))
          (posF (fun t l m => c t (l - (Sgen + qgen)) m)) d m i hsq]
      refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun powers _ => ?_
      have hd1 : ∀ e : D, x.1 ≠ e + dδ := by
        intro e he
        apply hmem
        have hcd : (coord x.1).val + (coord x.2).val = (coord d).val :=
          (hcoordaddval x.1 x.2).symm.trans
            (congrArg (fun z => (coord z).val) ((@Finset.HasAntidiagonal.mem_antidiagonal _ _ (effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap ω₁) _ _).mp hx))
        have hcd1 : (coord x.1).val = (coord e).val + (Sgen + qgen) := by
          rw [he, hcoordaddval, hdδval]
        have hval : (coord d).val - (Sgen + qgen) = (coord e).val + (coord x.2).val := by
          rw [← hcd, hcd1]; abel
        rw [hval]
        exact QW.add_mem (coord e).property (coord x.2).property
      rw [hzerop x.1 powers.1 hd1]
      dsimp only
      simp only [fundamentalSolutionPolynomialCoefficient, Finsupp.sum_zero_index, smul_zero]
    · exact @fundamentalSolutionTangentCoefficient_eq_zero_of_not_squarefree _ _ _ _ _ _ _ _ _ _
        (effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap ω₁) _ B₁
        (fun a => ((Polynomial.X : A) ^ (ofLex a).2) • b (ofLex a).1)
        (fun a => decide (degree (ofLex a).1 % 2 = 1)) cor₁ b
        (fun a => decide (degree a % 2 = 1))
        (posF (fun t l m => c t (l - (Sgen + qgen)) m)) d m i hsq
  have hlast : ∀ d : D, ((coord d).val - (Sgen + qgen)).2 2 = 0 := by
    intro d
    show (coord d).val.2 2 - (Sgen + qgen).2 2 = 0
    rw [show (coord d).val.2 2 = 0 from rfl, show (Sgen + qgen).2 2 = 0 from rfl]
    exact sub_self 0
  have hrel : ∀ (d : D) (m : M),
      (localizedRationalGiventalToSeries X.over I r hr codimension g ω (R' m)).coeff (coord d) =
        (intoAmbientLocalizedGiventalSpace X.over I r hr codimension g ω (R m)).coeff
          ⟨(coord d).val - (Sgen + qgen), hlast d⟩ := by
    intro d m
    have hexp₂' : BorelLoopExpansionAtInfinity F ℂ
        ((localizedRationalGiventalToSeries X.over I r hr codimension g ω (R' m)).coeff (coord d))
        (@fundamentalSolutionTangentCoefficient _ _ _ _ _ _ _ _ _ _
          (effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap ω₁) _ B₁
          (fun a => ((Polynomial.X : A) ^ (ofLex a).2) • b (ofLex a).1)
          (fun a => decide (degree (ofLex a).1 % 2 = 1)) cor₁ b
          (fun a => decide (degree a % 2 = 1))
          (posF (fun t l m => c t (l - (Sgen + qgen)) m)) d m) :=
      (funext fun i => hTCtrans d m i) ▸ hexp₂ d m
    by_cases hmem : (coord d).val - (Sgen + qgen) ∈ QW
    · obtain ⟨d', hd'⟩ := hcoord ⟨(coord d).val - (Sgen + qgen), hmem⟩
      have hd'd : d = d' + dδ := hcoordInj (Subtype.ext (by
        rw [hcoordaddval, hdδval, congrArg Subtype.val hd', sub_add_cancel]))
      have hTCeq : (@fundamentalSolutionTangentCoefficient _ _ _ _ _ _ _ _ _ _
            (effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap ω₁) _ B₁
            (fun a => ((Polynomial.X : A) ^ (ofLex a).2) • b (ofLex a).1)
            (fun a => decide (degree (ofLex a).1 % 2 = 1)) cor₁ b
            (fun a => decide (degree a % 2 = 1))
            (posF (fun t l m => c t (l - (Sgen + qgen)) m)) d m) =
          (@fundamentalSolutionTangentCoefficient _ _ _ _ _ _ _ _ _ _
            (effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap ω₁) _ B₁
            (fun a => ((Polynomial.X : A) ^ (ofLex a).2) • b (ofLex a).1)
            (fun a => decide (degree (ofLex a).1 % 2 = 1)) cor₁ b
            (fun a => decide (degree a % 2 = 1)) (posF c) d' m) := by
        funext i
        rw [hd'd]
        exact hTCshift d' m i
      have hcoeff1 : (localizedRationalGiventalToSeries X.over I r hr codimension g ω
          (R' m)).coeff (coord d) =
          (localizedRationalGiventalToSeries X.over I r hr codimension g ω (R m)).coeff (coord d') :=
        borelLoopExpansionAtInfinity_eq_of_same F ℂ (hTCeq ▸ hexp₂') (hexp₁ d' m)
      have h1 := (masterOrdinarySeries_by_curves X I r hr codimension g ω (R m)).2.1 d'
      have h2 : (⟨(coord d).val - (Sgen + qgen), hlast d⟩ : L) = ⟨(coord d').val, rfl⟩ :=
        Subtype.ext (congrArg Subtype.val hd').symm
      rw [hcoeff1, ← h1, h2]
    · have hcoeff0 : (localizedRationalGiventalToSeries X.over I r hr codimension g ω
          (R' m)).coeff (coord d) = 0 :=
        borelLoopExpansionAtInfinity_eq_of_same F ℂ
          ((funext fun i => hTCzero d m hmem i) ▸ hexp₂') (borelLoopExpansionAtInfinity_zero F ℂ)
      have hnotrange : (⟨(coord d).val - (Sgen + qgen), hlast d⟩ : L) ∉
          Set.range (fun d : D => (⟨(coord d).val, rfl⟩ : L)) := by
        rintro ⟨d'', hd''⟩
        apply hmem
        have hv : (coord d'').val = (coord d).val - (Sgen + qgen) :=
          congrArg Subtype.val hd''
        rw [← hv]
        exact (coord d'').property
      have h0 := (masterOrdinarySeries_by_curves X I r hr codimension g ω (R m)).2.2
        ⟨(coord d).val - (Sgen + qgen), hlast d⟩ hnotrange
      rw [hcoeff0, h0]
  have hyv : y.val = Sgen + qgen := by
    show ((0, ![0, 1, 0]) : Λ) = (0, ![0, 0, 1]) + (0, ![0, 1, -1])
    apply Prod.ext
    · simp
    · funext i
      fin_cases i <;> simp [Pi.add_apply]
  intro e m
  have hbc := masterOrdinarySeries_by_curves X I r hr codimension g ω
  by_cases he : e ∈ Set.range (fun d : D => (⟨(coord d).val, rfl⟩ : L))
  · obtain ⟨d, hd⟩ := he
    have hed : e = ⟨(coord d).val, rfl⟩ := hd.symm
    have hsub : e - y = ⟨(coord d).val - (Sgen + qgen), hlast d⟩ := by
      apply Subtype.ext
      show e.val - y.val = (coord d).val - (Sgen + qgen)
      rw [congrArg Subtype.val hed, hyv]
    rw [hsub, hed,
      show (intoAmbientLocalizedGiventalSpace X.over I r hr codimension g ω (R' m)).coeff
          ⟨(coord d).val, rfl⟩ =
        (localizedRationalGiventalToSeries X.over I r hr codimension g ω (R' m)).coeff (coord d)
        from (hbc (R' m)).2.1 d]
    exact hrel d m
  · have h0 := (hbc (R' m)).2.2 e he
    have hnot : e - y ∉ Set.range (fun d : D => (⟨(coord d).val, rfl⟩ : L)) := by
      rintro ⟨d'', hd''⟩
      apply he
      refine ⟨d'' + dδ, ?_⟩
      apply Subtype.ext
      show (coord (d'' + dδ)).val = e.val
      rw [hcoordaddval, hdδval]
      have hv : (coord d'').val = (e - y).val := congrArg Subtype.val hd''
      rw [hv]
      show e.val - y.val + (Sgen + qgen) = e.val
      rw [hyv]
      exact sub_add_cancel _ _
    have h0' := (hbc (R m)).2.2 (e - y) hnot
    rw [h0, h0']

end HodgeAtoms
