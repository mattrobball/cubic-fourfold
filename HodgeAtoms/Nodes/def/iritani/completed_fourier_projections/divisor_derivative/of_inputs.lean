module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections
public import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_divisor_derivative.divisor_prime
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_flat_equations
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.lambda_phase
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_to_complex_homology
public import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_weight
public import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex
public import HodgeAtoms.Nodes.«def».iritani.fourier_projection_maps
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.h_scalar
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_amplitude
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_phase
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_substitution_coordinates
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_parameter_space
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
public import HodgeAtoms.Nodes.«def».iritani.fourier_positive_input_weight
public import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde
public import HodgeAtoms.Nodes.«def».iritani.fourier_projection_maps.values

import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections.divisor_derivative
import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections.divisor_derivative.common_weight
import HodgeAtoms.Nodes.«def».iritani.master_degree_two_character.exponent_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.m_divisor_ordinary.divisor_of_inputs

public section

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
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I

local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

open scoped Classical in
/-- The completed Fourier images commute with the divisor derivative. Let `ξ` be an equivariant degree-two
class of `W` and `dη` the additive weight of the common exponents that gives the pairing of `ξ` with the
curve classes. If a source element `R'` has the slices `(z dη + ξ) R`, then on `X` and on the blowup the
image of `R'` is `z dη V + (dη τ + D) ⋆_τ V` for the image `V` of `R`, where `D` is the restriction of `ξ`
and `τ` the actual Fourier parameter in the common exponents. On a branch of the centre a multiple of the
translate of `V` by one step of the Laurent exponent is subtracted. -/
theorem completedFourierProjections_divisor_derivative_of_inputs (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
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
    let s := ramificationIndex (r : ℤ) (by exact_mod_cast hr)
    let stride : ℤ := (s : ℤ) / ((r : ℤ)-1)
    let ampPower : ℤ := ((r : ℤ) * s) / (2 * ((r : ℤ)-1))
    let sub := blowupSubstitutionCoordinates N₁[X.over] s
    let incl (l : Λ) : Λ × ℤ := (l,0)
    let la (l : Λ) : Λ × ℤ := (sub.1 l,sub.2 l)
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let Z := (masterCenterNormalData X I r hr codimension).1
    let ex := masterFourierNovikovExponents X I r hr codimension g
    let kir := equivariantRestrictionMaps g h (masterCenterNormalData X I r hr codimension).2.2.2.2.2.2.2.2.2.2.2.2 r hr
    let curves := borelGeneratedCurveSubgroup W[X.over,I]
    let K := equivariantDivisorPairingKernel F curves
    let pack (v : MasterCurveCoordinate N₁[X.over]) : Λ := MasterCurveCoordinate.finAddEquiv _ v
    let q : Λ := (0, ![0,1,-1])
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
    exact ∀ (b : Module.Basis (Fin N) A H) (one : Fin N) (degree : Fin N → ℕ),
      b one = 1 → (∀ i k, k ≠ degree i → (b i) k = 0) →
      ∀ (P : MasterFourierParameterSpace X I r hr codimension g (bulk degree)),
      GeometricFourierUnitFactorization X I r hr codimension g N b one degree P →
      let θ := bulk degree
      let input : ℤ → pos → rat → Prop := MasterFourierHomogeneousInput X I r hr codimension g ω N b degree
      let G := masterFourierSourceFiltration X I r hr codimension g ω N b degree
      let XT := fourierTargetPositivePiece (ComplexPoint Xt.over) Λ J chamber chamberDegree θ
      let XB := fourierTargetPositivePiece (ComplexPoint X.over) Λ J laurent lauDegree θ
      let ZB := fourierTargetPositivePiece (ComplexPoint Z.over) Λ J laurent lauDegree θ
      ∀ maps : FourierProjectionMaps G XT XB ZB r,
        CompletedFourierProjections X I r hr codimension g ω h N b degree P maps →
        ∀ (w w' : ℤ) (p p' : pos) (R R' : rat) (ξ : borelCohomology (ModuleCat.of ℂ ℂ) F 2)
          (dη : Λ × ℤ →+ ℂ),
          (∀ β : curves, dη (incl (pack (masterCurveCoordinates X.over I r hr codimension g
              (QuotientAddGroup.mk' K β)))) =
            (TopCat.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ)
              (borelApproximation F 2) ℂ 2 ξ).hom (integralToComplexHomology (borelApproximation F 2) 2 β.val)) →
          dη (0, (s : ℤ)) = -dη (incl q) →
          input w p R → input w' p' R' →
          (∀ d m, slice R' d m = (dη (incl (coord d).val) • localizedZ F +
            (1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
              (Polynomial.C (DirectSum.of _ 2 ξ) : BorelLoopCohomologyRing F ℂ)) * slice R d m) →
          ∀ (t : G.1 w) (t' : G.1 w'), t.val = word 0 0 R → t'.val = word 0 0 R' →
          let DX : OrdinaryCohomologyRing (ComplexPoint X.over) ℂ :=
            DirectSum.of _ 2 (ConcreteCategory.hom (kir.1 2) ξ)
          let DXt : OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ :=
            DirectSum.of _ 2 (ConcreteCategory.hom (kir.2.1 2) ξ)
          let DZ : OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ :=
            DirectSum.of _ 2 (ConcreteCategory.hom kir.2.2 ξ)
          (∀ {K : ℕ} (c : Module.Basis (Fin K) ℂ (OrdinaryCohomologyRing (ComplexPoint X.over) ℂ))
            (deg : Fin K → ℕ), (∀ i, ∃ e, c i = DirectSum.of _ (deg i) e) →
            ∀ B cor, OrdinaryFundamentalSolutionInputs X B cor →
            ∀ τ, FourierCoefficientReindex la P.source.primary τ →
              (maps.baseValue w' t') =
                divisorVPrime X θ (fun d => la (ex.1 d)) (fun _ => 1) c deg B cor dη DX τ
                  (maps.baseValue w t)) ∧
          (∀ {K : ℕ} (c : Module.Basis (Fin K) ℂ (OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ))
            (deg : Fin K → ℕ), (∀ i, ∃ e, c i = DirectSum.of _ (deg i) e) →
            ∀ B cor, OrdinaryFundamentalSolutionInputs Xt B cor →
            ∀ τ, FourierCoefficientReindex incl P.blowup.primary τ →
              (maps.blowupValue w' t') =
                divisorVPrime Xt θ (fun d => incl (ex.2.1 d)) (fun _ => 1) c deg B cor dη DXt τ
                  (maps.blowupValue w t)) ∧
          ∀ j : Fin (r - 1), let scale (l : Λ × ℤ) : Λ × ℤ := (l.1, stride * l.2)
          (∀ {K : ℕ} (c : Module.Basis (Fin K) ℂ (OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ))
            (deg : Fin K → ℕ), (∀ i, ∃ e, c i = DirectSum.of _ (deg i) e) →
            ∀ B cor, OrdinaryFundamentalSolutionInputs Z B cor →
            ∀ τ, FourierCoefficientReindex scale (P.center j).primary τ →
              ∀ l m, (maps.centerValue j w' t') l m =
                divisorVPrime Z θ (fun d => scale (ex.2.2 d)) (fun d => Complex.exp (hScalar r j.val * ((ex.2.2 d).2 : ℂ))) c deg B cor dη DZ τ
                  (maps.centerValue j w t) l m -
                (dη (incl q) * lambdaPhase r j.val) • (maps.centerValue j w t) (l.1, l.2 + stride) m)) := by
  intro F A H J bulk Λ L D lat QW Ct wt coord s stride ampPower sub incl la Xt Z ex kir curves K pack q M pos
    rat V word slice chamber laurent chamberDegree lauDegree b one degree hone hdeg P hP θ input G
    XT XB ZB maps hmaps w w' p p' R R' ξ dη hη hηq hR hR' hslice t t' ht ht' DX DXt DZ
  have hpair := masterCharacter_exponent_pairing X I r hr codimension g h ξ
    (dη.comp (AddMonoidHom.inl Λ ℤ)) hη
  have main := completedFourierProjections_divisor_derivative X I r hr codimension g ω h N b one degree
    hone hdeg P hP maps hmaps w w' p p' R R' ξ dη hη hηq hR hR' hslice t t' ht ht'
  refine ⟨fun {K} c deg hc B cor hIn τ hτ => main.1 c deg hc B cor hIn (fun t d Q n => ?_) τ hτ,
    fun {K} c deg hc B cor hIn τ hτ => main.2.1 c deg hc B cor hIn (fun t d Q n => ?_) τ hτ,
    fun j {K} c deg hc B cor hIn τ hτ => main.2.2 j c deg hc B cor hIn (fun t d Q n => ?_) τ hτ⟩
  · have e := (fourierCommonWeight_substitution s dη hηq (ex.1 d)).trans (hpair.1 d)
    refine (genusZeroFundamentalSolution_divisor X c deg hc B cor hIn _ t d Q n).trans ?_
    exact congrArg (fun a : ℂ => a • genusZeroFundamentalSolution B c
      (fun j => decide (deg j % 2 = 1)) cor (c t) (decide (deg t % 2 = 1)) d Q (n + 1) + DX * _) e.symm
  · refine (genusZeroFundamentalSolution_divisor Xt c deg hc B cor hIn _ t d Q n).trans ?_
    exact congrArg (fun a : ℂ => a • genusZeroFundamentalSolution B c
      (fun j => decide (deg j % 2 = 1)) cor (c t) (decide (deg t % 2 = 1)) d Q (n + 1) + DXt * _)
        (hpair.2.1 d).symm
  · have e := ((fourierCommonWeight_ramification r hr dη hηq).1 (ex.2.2 d).1 (ex.2.2 d).2).trans
      (hpair.2.2 d)
    refine (genusZeroFundamentalSolution_divisor Z c deg hc B cor hIn _ t d Q n).trans ?_
    exact congrArg (fun a : ℂ => a • genusZeroFundamentalSolution B c
      (fun j => decide (deg j % 2 = 1)) cor (c t) (decide (deg t % 2 = 1)) d Q (n + 1) + DZ * _) e.symm

end HodgeAtoms
