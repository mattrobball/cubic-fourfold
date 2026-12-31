module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_parameter_space
public import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece
public import HodgeAtoms.Nodes.«def».iritani.fourier_projection_maps
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_to_complex_homology
import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections.exists_input.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series.unique
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.divisor_derivative.constant_sections
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.divisor_derivative.divisor_character
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.divisor_derivative.weight
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.divisor_derivative.tangent
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.divisor_derivative.divisor_multiplier_expansion
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.exists.curve_weight
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.carrier_words
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.normal_regular
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetModObj
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetMulAction
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_continuousSMul

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj BigOperators TensorProduct
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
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
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "W[" X "," I "]" => masterBlowup X I
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

open scoped Classical in
/-- Given a homogeneous input `R` of weight `w` and a degree-two equivariant class `ξ` with
matching additive weight `dη`, there exists a homogeneous input `R'` of weight `w + 2` (and
source element `t'` representing its zero word) whose slices are `(dη(d) z + ξ) R`. -/
theorem masterFourierHomogeneousInput_divisor_derivative
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass C[X.over,I].blowUp) (h : DegenerationHyperplaneClasses g) (N : ℕ) :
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
    let bulk (degree : Fin N → ℕ) (a : J) : ℤ := 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)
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
    let incl (l : Λ) : Λ × ℤ := (l, 0)
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let Z := (masterCenterNormalData X I r hr codimension).1
    let curves := borelGeneratedCurveSubgroup W[X.over,I]
    let K := equivariantDivisorPairingKernel F curves
    let pack (v : MasterCurveCoordinate N₁[X.over]) : Λ := MasterCurveCoordinate.finAddEquiv _ v
    let M := J →₀ ℕ
    let pos := D → M → ((Fin N × ℕ) →₀ A)
    let rat := M → localizedRationalGiventalSpace X.over I r hr codimension g ω
    let V := L → M → LocalizedBorelLoopCohomology F ℂ
    let word : L → ℤ → rat → V := @masterShiftedFourierWord X I _ _ r hr codimension g ω M
    let slice (R : rat) (d : D) (m : M) : LocalizedBorelLoopCohomology F ℂ :=
      (localizedRationalGiventalToSeries X.over I r hr codimension g ω (R m)).coeff (coord d)
    let chamber (l : Λ × ℤ) := l.1 ∈ Ct ∧ l.2 = 0
    let laurent (l : Λ × ℤ) := l.1 ∈ QW
    let chamberDegree (l : Λ × ℤ) := wt l.1
    let lauDegree (l : Λ × ℤ) := wt l.1 + l.2 * (if Even (r : ℤ) then -2 else -1)
    ∀ (b : Module.Basis (Fin N) A H) (one : Fin N) (degree : Fin N → ℕ),
      b one = 1 → (∀ i k, k ≠ degree i → (b i) k = 0) →
      ∀ (P : MasterFourierParameterSpace X I r hr codimension g (bulk degree))
        (maps : FourierProjectionMaps (masterFourierSourceFiltration X I r hr codimension g ω N b degree)
          (fourierTargetPositivePiece (ComplexPoint Xt.over) Λ J chamber chamberDegree (bulk degree))
          (fourierTargetPositivePiece (ComplexPoint X.over) Λ J laurent lauDegree (bulk degree))
          (fourierTargetPositivePiece (ComplexPoint Z.over) Λ J laurent lauDegree (bulk degree)) r),
        CompletedFourierProjections X I r hr codimension g ω h N b degree P maps →
        ∀ (w : ℤ) (p : pos) (R : rat) (ξ : borelCohomology (ModuleCat.of ℂ ℂ) F 2)
          (dη : Λ × ℤ →+ ℂ),
          (∀ β : curves, dη (incl (pack (masterCurveCoordinates X.over I r hr codimension g
              (QuotientAddGroup.mk' K β)))) =
            (TopCat.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ)
              (borelApproximation F 2) ℂ 2 ξ).hom
                (integralToComplexHomology (borelApproximation F 2) 2 β.val)) →
          MasterFourierHomogeneousInput X I r hr codimension g ω N b degree w p R →
          ∃ (p' : pos) (R' : rat)
            (t' : (masterFourierSourceFiltration X I r hr codimension g ω N b degree).1 (w + 2)),
            MasterFourierHomogeneousInput X I r hr codimension g ω N b degree (w + 2) p' R' ∧
            t'.val = word 0 0 R' ∧
            ∀ d m, slice R' d m = (dη (incl (coord d).val) • localizedZ F +
              (1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
                (Polynomial.C (DirectSum.of _ 2 ξ) : BorelLoopCohomologyRing F ℂ)) * slice R d m := by
  dsimp only
  intro b one degree hone hdeg P maps hmaps w p R ξ dη hη hR
  let : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  have : IsProper (W[X.over,I]).hom := inferInstance
  let : ModObj (T).X W[X.over,I] := g.action
  let : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  let F := ComplexPoint W[X.over,I]
  let A := Polynomial ℂ
  let H := BorelCohomologyRing F ℂ
  let : Module A H := Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
  let J := Fin N ×ₗ ℕ
  let θ : J → ℤ := fun a => 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)
  let Λ := N₁[X.over] × (Fin 3 → ℤ)
  let L := masterOrdinaryCoordinateSubgroup N₁[X.over]
  let D := effectiveNumericalCurveClasses (W[X.over,I]).hom
  let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
  let QW := lat.2.1.1
  let wt := lat.1.2.2.2
  let coord (d : D) : QW :=
    ⟨lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val),
      ⟨masterBlowupCurveEquiv X.over I d.val,
        masterBlowupCurveEquiv_mem_effective X.over I d.property, rfl⟩⟩
  let incl (l : Λ) : Λ × ℤ := (l, 0)
  let slice (R : (J →₀ ℕ) → localizedRationalGiventalSpace X.over I r hr codimension g ω)
      (d : D) (m : J →₀ ℕ) : LocalizedBorelLoopCohomology F ℂ :=
    (localizedRationalGiventalToSeries X.over I r hr codimension g ω (R m)).coeff (coord d)
  have hfpw : FourierPositiveInputWeight (fun d => wt (coord d).val) θ degree w p :=
    masterFourierHomogeneousInput_fpw X I r hr codimension g ω N b degree w p R hR
  have hdressed : MasterFourierDressedSeries X I g N b degree p (slice R) :=
    masterFourierHomogeneousInput_dressed X I r hr codimension g ω N b degree w p R hR
  obtain ⟨ωW, B, cor, hgeo, hexp⟩ :=
    (masterFourierDressedSeries_iff X I g N b degree p (slice R)).mp hdressed
  let : Finset.HasAntidiagonal D := effectiveCurveAntidiagonal (W[X.over,I]).hom ωW
  let : Finset.HasAntidiagonal (effectiveNumericalCurveClasses (W[X.over,I]).hom) :=
    effectiveCurveAntidiagonal (W[X.over,I]).hom ωW
  let : Finset.HasAntidiagonal
      (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap) :=
    effectiveCurveAntidiagonal (W[X.over,I]).hom ωW
  let : ModObj (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))).X
      (masterEquivariantTarget X I).over := masterTargetModObj g
  let : MulAction ℂˣ (ComplexPoint (masterEquivariantTarget X I).over) :=
    masterTargetMulAction g
  let : ContinuousSMul ℂˣ (ComplexPoint (masterEquivariantTarget X I).over) :=
    masterTarget_continuousSMul g
  obtain ⟨q, hq0, hqw, hqde⟩ :=
    masterConstantSections_divisor_qde X I g ωW N b one degree hone hdeg B cor hgeo ξ
  have hdeg_eq : (fun d : D => wt (coord d).val) =
      novikovCurveDegree (masterEquivariantTarget X I) := by
    funext d
    exact masterCurveCoordinate_degree_eq X I r hr codimension g d
  have hcoord0 : (coord 0).val = 0 := by
    change lat.1.2.1 (masterBlowupCurveEquiv X.over I (0 : D).val) = 0
    rw [show (0 : D).val = 0 from rfl, map_zero, map_zero]
  have hcoord_add : ∀ x y : D, (coord (x + y)).val = (coord x).val + (coord y).val := by
    intro x y
    change lat.1.2.1 (masterBlowupCurveEquiv X.over I (x + y).val) =
      lat.1.2.1 (masterBlowupCurveEquiv X.over I x.val) +
        lat.1.2.1 (masterBlowupCurveEquiv X.over I y.val)
    rw [show (x + y).val = x.val + y.val from rfl, map_add, map_add]
  have hcurve_add : ∀ x y : D,
      novikovCurveDegree (masterEquivariantTarget X I) (x + y) =
        novikovCurveDegree (masterEquivariantTarget X I) x +
          novikovCurveDegree (masterEquivariantTarget X I) y := by
    intro x y
    rw [← hdeg_eq]
    change wt (coord (x + y)).val = wt (coord x).val + wt (coord y).val
    rw [hcoord_add, map_add]
  have hchar : ∀ d : D, dη (incl (coord d).val) =
      equivariantDegreeTwoCharacter (masterEquivariantTarget X I) ξ d := by
    intro d
    exact masterFourierDivisorCharacter X I r hr codimension g ω N ξ
      (dη.comp (AddMonoidHom.inl Λ ℤ)) hη d
  let c : D → A := fun d => Polynomial.C (equivariantDegreeTwoCharacter (masterEquivariantTarget X I) ξ d)
  let p' : D → (J →₀ ℕ) → ((Fin N × ℕ) →₀ A) := divisorDerivativeInput θ c q p
  have hfpw' : FourierPositiveInputWeight (fun d => wt (coord d).val) θ degree (w + 2) p' := by
    rw [hdeg_eq]
    have hp_nov : FourierPositiveInputWeight (novikovCurveDegree (masterEquivariantTarget X I))
        θ degree w p := by
      rwa [← hdeg_eq]
    exact fourierPositiveInputWeight_divisorDerivativeInput
      (novikovCurveDegree (masterEquivariantTarget X I)) hcurve_add θ degree
      (equivariantDegreeTwoCharacter (masterEquivariantTarget X I) ξ) q hqw w p hp_nov
  obtain ⟨R', hR'⟩ :=
    completedFourierProjections_exists_input X I r hr codimension g ω h N b degree P maps hmaps
      (w + 2) p' hfpw'
  have hmem : masterShiftedFourierWord X I r hr codimension g ω (0 : L) (0 : ℤ) R' ∈
      (masterFourierSourceFiltration X I r hr codimension g ω N b degree).1 (w + 2) := by
    rw [mem_masterFourierSourceFiltration_carrier]
    apply Submodule.subset_span
    refine ⟨0, R', ⟨p', ?_⟩, ?_⟩
    · simpa using hR'
    · simp
  let t' : (masterFourierSourceFiltration X I r hr codimension g ω N b degree).1 (w + 2) :=
    ⟨masterShiftedFourierWord X I r hr codimension g ω (0 : L) (0 : ℤ) R', hmem⟩
  refine ⟨p', R', t', hR', rfl, ?_⟩
  have hdressed' : MasterFourierDressedSeries X I g N b degree p' (slice R') :=
    masterFourierHomogeneousInput_dressed X I r hr codimension g ω N b degree (w + 2) p' R' hR'
  let ξH : H := DirectSum.of
    (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F k : Type)) 2 ξ
  let Xmul : H →ₗ[A] H :=
    { toFun := fun x => ξH * x
      map_add' := fun x y => mul_add ξH x y
      map_smul' := fun r0 x => by
        change ξH * (Polynomial.aeval (R := ℂ) (borelLambda F ℂ) r0 * x) =
          Polynomial.aeval (R := ℂ) (borelLambda F ℂ) r0 * (ξH * x)
        calc ξH * (Polynomial.aeval (R := ℂ) (borelLambda F ℂ) r0 * x)
            = (ξH * Polynomial.aeval (R := ℂ) (borelLambda F ℂ) r0) * x := by rw [mul_assoc]
          _ = (Polynomial.aeval (R := ℂ) (borelLambda F ℂ) r0 * ξH) * x :=
              congrArg (· * x) (Commute.eq (borelLambda_aeval_commute F r0 ξH)).symm
          _ = Polynomial.aeval (R := ℂ) (borelLambda F ℂ) r0 * (ξH * x) := by rw [mul_assoc] }
  have hCsmul : ∀ (a : ℂ) (x : H), (Polynomial.C a : A) • x = a • x := by
    intro a x
    change Polynomial.aeval (R := ℂ) (borelLambda F ℂ) (Polynomial.C a) * x = a • x
    rw [Polynomial.aeval_C, Algebra.smul_def]
  have hc0 : c 0 = 0 := by
    dsimp only [c]
    rw [← hchar 0, hcoord0]
    change Polynomial.C (dη 0) = 0
    rw [map_zero, map_zero]
  have hcadd : ∀ x y : D, c (x + y) = c x + c y := by
    intro x y
    dsimp only [c]
    rw [← hchar (x + y), ← hchar x, ← hchar y, hcoord_add]
    change Polynomial.C (dη ((coord x).val + (coord y).val, 0)) =
      Polynomial.C (dη ((coord x).val, 0)) + Polynomial.C (dη ((coord y).val, 0))
    rw [show ((coord x).val + (coord y).val, (0 : ℤ)) =
        ((coord x).val, 0) + ((coord y).val, 0) by ext <;> simp, map_add, map_add]
  have hodd : ∀ a : J, decide (degree (ofLex a).1 % 2 = 1) = decide (Odd (θ a)) := by
    intro a
    have hiff : degree (ofLex a).1 % 2 = 1 ↔ Odd (θ a) := by
      rw [← Nat.odd_iff, ← Int.odd_natCast (degree (ofLex a).1)]
      change Odd (degree (ofLex a).1 : ℤ) ↔
        Odd (2 - (degree (ofLex a).1 : ℤ) - 2 * ((ofLex a).2 : ℤ))
      constructor
      · rintro ⟨k, hk⟩; exact ⟨-k - ((ofLex a).2 : ℤ), by omega⟩
      · rintro ⟨k, hk⟩; exact ⟨-k - ((ofLex a).2 : ℤ), by omega⟩
    by_cases h1 : degree (ofLex a).1 % 2 = 1
    · simp [h1, hiff.mp h1]
    · simp [h1, mt hiff.mpr h1]
  let target : D → (J →₀ ℕ) → LocalizedBorelLoopCohomology F ℂ :=
    fun d m => (dη (incl (coord d).val) • localizedZ F +
      (1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
        (Polynomial.C ξH : BorelLoopCohomologyRing F ℂ)) * slice R d m
  have hdressed_target : MasterFourierDressedSeries X I g N b degree p' target := by
    rw [masterFourierDressedSeries_iff]
    refine ⟨ωW, B, cor, hgeo, fun d m => ?_⟩
    have hexp_mul := borelLoopExpansionAtInfinity_divisor_multiplier F
      (dη (incl (coord d).val)) ξ (hexp d m)
    have hseq :
        (fun i : ℤ => dη (incl (coord d).val) •
            fundamentalSolutionTangentCoefficient B
              (fun a : J => ((Polynomial.X : A) ^ (ofLex a).2) • b (ofLex a).1)
              (fun a : J => decide (degree (ofLex a).1 % 2 = 1)) cor b
              (fun a => decide (degree a % 2 = 1)) p d m (i - 1) +
          ξH * fundamentalSolutionTangentCoefficient B
              (fun a : J => ((Polynomial.X : A) ^ (ofLex a).2) • b (ofLex a).1)
              (fun a : J => decide (degree (ofLex a).1 % 2 = 1)) cor b
              (fun a => decide (degree a % 2 = 1)) p d m i) =
        fundamentalSolutionTangentCoefficient B
          (fun a : J => ((Polynomial.X : A) ^ (ofLex a).2) • b (ofLex a).1)
          (fun a : J => decide (degree (ofLex a).1 % 2 = 1)) cor b
          (fun a => decide (degree a % 2 = 1)) p' d m := by
      funext i
      rw [hchar d, ← hCsmul]
      exact fundamentalSolutionTangentCoefficient_divisor_derivative_of_qde
        B (fun a : J => ((Polynomial.X : A) ^ (ofLex a).2) • b (ofLex a).1)
        (fun a : J => decide (degree (ofLex a).1 % 2 = 1)) cor b
        (fun a => decide (degree a % 2 = 1)) θ hodd c hc0 hcadd Xmul q hq0 hqde p d m i
    rw [hseq] at hexp_mul
    exact hexp_mul
  have heq : slice R' = target :=
    masterFourierDressedSeries_unique X I g N b degree p' (slice R') target hdressed' hdressed_target
  intro d m
  exact congrFun (congrFun heq d) m

end HodgeAtoms
