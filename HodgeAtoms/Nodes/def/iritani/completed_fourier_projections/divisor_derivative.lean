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
import HodgeAtoms.Nodes.«def».iritani.master_fourier_flat_equations.api
import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece.api
import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization.primary_zero
import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization.center_bound.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.finite_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.clause_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.string_divisor_pullback.novikov_substitution_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_amplitude.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_phase.api
import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections.bulk_derivative.zero_word
import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections.bulk_derivative.zero_word_images
import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections.divisor_derivative.common_weight
import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections.divisor_derivative.character_ext
import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections.divisor_derivative.images
import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections.divisor_derivative.center_image
public import HodgeAtoms.Nodes.«def».iritani.fourier_projection_maps.values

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
translate of `V` by one step of the Laurent exponent is subtracted. The divisor equation of the fundamental
solution of each of the three targets is a hypothesis. -/
theorem completedFourierProjections_divisor_derivative (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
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
              (∀ (t : Fin K) (d : effectiveNumericalCurveClasses X.structureMap) (Q : Fin K →₀ ℕ) (n : ℕ),
                ∑ i, c.repr DX i • (((fourierLeftBulkCoefficient
                    (fun k => if decide (deg k % 2 = 1) then (1 : ℤ) else 0) i Q : ℤ) : ℂ) •
                  genusZeroFundamentalSolution B c (fun j => decide (deg j % 2 = 1)) cor (c t)
                    (decide (deg t % 2 = 1)) d (Q + Finsupp.single i 1) (n + 1)) =
                  dη (la (ex.1 d)) • genusZeroFundamentalSolution B c (fun j => decide (deg j % 2 = 1)) cor (c t)
                    (decide (deg t % 2 = 1)) d Q (n + 1) +
                  DX * genusZeroFundamentalSolution B c (fun j => decide (deg j % 2 = 1)) cor (c t)
                    (decide (deg t % 2 = 1)) d Q n) →
            ∀ τ, FourierCoefficientReindex la P.source.primary τ →
              (maps.baseValue w' t') =
                divisorVPrime X θ (fun d => la (ex.1 d)) (fun _ => 1) c deg B cor dη DX τ
                  (maps.baseValue w t)) ∧
          (∀ {K : ℕ} (c : Module.Basis (Fin K) ℂ (OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ))
            (deg : Fin K → ℕ), (∀ i, ∃ e, c i = DirectSum.of _ (deg i) e) →
            ∀ B cor, OrdinaryFundamentalSolutionInputs Xt B cor →
              (∀ (t : Fin K) (d : effectiveNumericalCurveClasses Xt.structureMap) (Q : Fin K →₀ ℕ) (n : ℕ),
                ∑ i, c.repr DXt i • (((fourierLeftBulkCoefficient
                    (fun k => if decide (deg k % 2 = 1) then (1 : ℤ) else 0) i Q : ℤ) : ℂ) •
                  genusZeroFundamentalSolution B c (fun j => decide (deg j % 2 = 1)) cor (c t)
                    (decide (deg t % 2 = 1)) d (Q + Finsupp.single i 1) (n + 1)) =
                  dη (incl (ex.2.1 d)) • genusZeroFundamentalSolution B c (fun j => decide (deg j % 2 = 1)) cor (c t)
                    (decide (deg t % 2 = 1)) d Q (n + 1) +
                  DXt * genusZeroFundamentalSolution B c (fun j => decide (deg j % 2 = 1)) cor (c t)
                    (decide (deg t % 2 = 1)) d Q n) →
            ∀ τ, FourierCoefficientReindex incl P.blowup.primary τ →
              (maps.blowupValue w' t') =
                divisorVPrime Xt θ (fun d => incl (ex.2.1 d)) (fun _ => 1) c deg B cor dη DXt τ
                  (maps.blowupValue w t)) ∧
          ∀ j : Fin (r - 1), let scale (l : Λ × ℤ) : Λ × ℤ := (l.1, stride * l.2)
          (∀ {K : ℕ} (c : Module.Basis (Fin K) ℂ (OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ))
            (deg : Fin K → ℕ), (∀ i, ∃ e, c i = DirectSum.of _ (deg i) e) →
            ∀ B cor, OrdinaryFundamentalSolutionInputs Z B cor →
              (∀ (t : Fin K) (d : effectiveNumericalCurveClasses Z.structureMap) (Q : Fin K →₀ ℕ) (n : ℕ),
                ∑ i, c.repr DZ i • (((fourierLeftBulkCoefficient
                    (fun k => if decide (deg k % 2 = 1) then (1 : ℤ) else 0) i Q : ℤ) : ℂ) •
                  genusZeroFundamentalSolution B c (fun j => decide (deg j % 2 = 1)) cor (c t)
                    (decide (deg t % 2 = 1)) d (Q + Finsupp.single i 1) (n + 1)) =
                  dη (scale (ex.2.2 d)) • genusZeroFundamentalSolution B c (fun j => decide (deg j % 2 = 1)) cor (c t)
                    (decide (deg t % 2 = 1)) d Q (n + 1) +
                  DZ * genusZeroFundamentalSolution B c (fun j => decide (deg j % 2 = 1)) cor (c t)
                    (decide (deg t % 2 = 1)) d Q n) →
            ∀ τ, FourierCoefficientReindex scale (P.center j).primary τ →
              ∀ l m, (maps.centerValue j w' t') l m =
                divisorVPrime Z θ (fun d => scale (ex.2.2 d)) (fun d => Complex.exp (hScalar r j.val * ((ex.2.2 d).2 : ℂ))) c deg B cor dη DZ τ
                  (maps.centerValue j w t) l m -
                (dη (incl q) * lambdaPhase r j.val) • (maps.centerValue j w t) (l.1, l.2 + stride) m)) := by
  intro F A H J bulk Λ L D lat QW Ct wt coord s stride ampPower sub incl la Xt Z ex kir curves K pack q M pos
    rat V word slice chamber laurent chamberDegree lauDegree b one degree hone hdeg P hP θ input G
    XT XB ZB maps hmaps w w' p p' R R' ξ dη hη hηq hR hR' hslice t t' ht ht' DX DXt DZ
  obtain ⟨bx, bt, cz, vx, vt, uz, -, hFlat, hvx, hvt, hX, hXt, hZ, hrT, hrB, hrZ⟩ :=
    completedFourierProjections_zero_word X I r hr codimension g ω h N b degree P maps hmaps w p R hR
      t ht
  obtain ⟨χ, hχ, hder⟩ := ((masterFourierFlatEquations_iff X I r hr codimension g h θ w (slice R) bx bt
    cz).mp hFlat).2.1 ξ
  obtain rfl : χ = dη.comp (AddMonoidHom.inl Λ ℤ) := by
    refine masterCharacter_ext X I r hr codimension g _ _ fun β => ?_
    exact (hχ β).trans (hη β).symm
  have hs : slice R' = _ := funext fun d => funext fun m => hslice d m
  have cg : ∀ {ρ ρ' bx bt cz}, ρ = ρ' → MasterFourierImages X I r hr codimension g M ρ bx bt cz →
      MasterFourierImages X I r hr codimension g M ρ' bx bt cz := fun h H => h ▸ H
  obtain ⟨vx', vt', uz', hvx', hvt', hX', hXt', hZ', hrT', hrB', hrZ'⟩ :=
    completedFourierProjections_zero_word_of_images X I r hr codimension g ω h N b degree P maps hmaps _
      p' R' hR' t' ht' _ _ _ (cg hs.symm hder)
  obtain ⟨h0X, h0T, -⟩ := geometricFourierUnitFactorization_primary_zero X I r hr codimension g ω N
    b one degree hdeg P hP
  have hs0 : s ≠ 0 := ramificationIndex_ne_zero_of_two_le _ _
  refine ⟨fun {K} c deg hc B cor hIn hDiv τ hτ => ?_, fun {K} c deg hc B cor hIn hDiv τ hτ => ?_,
    fun j => ?_⟩
  · have hla : ∀ l : Λ, dη (l, 0) = dη ((sub.1.prod sub.2) l) := fun l =>
      (fourierCommonWeight_substitution s dη hηq l).symm
    have e : (fun (l : Λ) (m : M) (z : ℤ) => dη (l, 0) • bx l m (z - 1) + DX * bx l m z) =
        fun l m z => dη ((sub.1.prod sub.2) l) • bx l m (z - 1) + DX * bx l m z :=
      funext fun l => funext fun m => funext fun z =>
        congrArg (fun a : ℂ => a • bx l m (z - 1) + DX * bx l m z) (hla l)
    have hX'' : OrdinaryFourierSolutionValue X θ ex.1 (fun _ => 1) P.source.primary vx'
        (fun l m z => dη ((sub.1.prod sub.2) l) • bx l m (z - 1) + DX * bx l m z) := by
      exact (congrArg (fun ρ => OrdinaryFourierSolutionValue X θ ex.1 (fun _ => 1) P.source.primary vx' ρ)
        e).mp hX'
    exact masterFourierBaseImage_eq_divisorVPrime X I r hr codimension g θ P h0X vx vx' bx
      (fun l m hl => (hvx l m hl).1) (fun l m hl => (hvx' l m hl).1) hX c deg hc B cor hIn
      (sub.1.prod sub.2) (blowupSubstitutionCoordinates_injective _ s hs0) dη DX hDiv hX'' τ _ _ hτ hrB
      hrB'
      (fun l m hj => (mem_fourierTargetPositivePiece_iff.mp (maps.baseValue_mem w t)).1 l m
        (Or.inr hj))
      fun l m hj => (mem_fourierTargetPositivePiece_iff.mp (maps.baseValue_mem w' t')).1 l m
        (Or.inr hj)
  · exact masterFourierBlowupImage_eq_divisorVPrime X I r hr codimension g θ P h0T vt vt' bt
      (fun l m hl => (hvt l m hl).1) (fun l m hl => (hvt' l m hl).1) hXt c deg hc B cor hIn
      (AddMonoidHom.inl Λ ℤ) (fun x y h => (Prod.mk.inj (show (x, (0 : ℤ)) = (y, 0) from h)).1) dη DXt hDiv hXt' τ _ _ hτ hrT
      hrT'
      (fun l m hj => (mem_fourierTargetPositivePiece_iff.mp (maps.blowupValue_mem w t)).1 l m
        (Or.inr hj))
      fun l m hj => (mem_fourierTargetPositivePiece_iff.mp (maps.blowupValue_mem w' t')).1 l m
        (Or.inr hj)
  · intro scale K c deg hc B cor hIn hDiv τ hτ
    have hstride : 1 ≤ stride := by
      have h1 : (if Even (r : ℤ) then (-2 : ℤ) else -1) * stride = -2 := du_mul_stride r hr
      split_ifs at h1 <;> omega
    have hκ : (qAmplitude r : ℂ) * qPhase r j.val ≠ 0 := by
      refine mul_ne_zero (Complex.ofReal_ne_zero.mpr ?_) ?_
      · rw [qAmplitude_def]
        have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
        exact (inv_pos.mpr (Real.sqrt_pos.mpr (by linarith))).ne'
      · rw [qPhase_def]
        exact Complex.exp_ne_zero _
    obtain ⟨bound, hb0, -, hpole, hexb, horig⟩ :=
      geometricFourierUnitFactorization_center_bound X I r hr codimension g N b one degree P hP j
    have hmem := mem_fourierTargetPositivePiece_iff.mp (maps.centerValue_mem j w t)
    have hmem' := mem_fourierTargetPositivePiece_iff.mp (maps.centerValue_mem j w' t')
    obtain ⟨hw, hamp⟩ := fourierCommonWeight_ramification r hr dη hηq
    have e : (fun (l : Λ × ℤ) (m : M) (z : ℤ) =>
        (dη (l.1, 0) - dη (q, 0) * (l.2 : ℂ) / ((r : ℂ) - 1) - dη (q, 0) * ((r : ℂ) / 2) / ((r : ℂ) - 1)) •
          cz j l m (z - 1) + DZ * cz j l m z -
            (dη (q, 0) * lambdaPhase r j.val) • cz j (l.1, l.2 + 1) m z) =
        fun l m z => (dη (l.1, stride * l.2) + dη (0, ampPower)) • cz j l m (z - 1) + DZ * cz j l m z -
          (dη (q, 0) * lambdaPhase r j.val) • cz j (l.1, l.2 + 1) m z := by
      refine funext fun l => funext fun m => funext fun z => ?_
      refine congrArg (fun a : ℂ => a • cz j l m (z - 1) + DZ * cz j l m z -
        (dη (q, 0) * lambdaPhase r j.val) • cz j (l.1, l.2 + 1) m z) ?_
      rw [sub_eq_add_neg _ (dη (q, 0) * ((r : ℂ) / 2) / ((r : ℂ) - 1))]
      exact congrArg₂ (· + ·) (hw l.1 l.2).symm hamp.symm
    have hZ'' : OrdinaryFourierSolutionValue Z θ ex.2.2
        (fun d => Complex.exp (hScalar r j.val * ((ex.2.2 d).2 : ℂ))) (P.center j).primary (uz' j)
        (fun l m z => (dη (l.1, stride * l.2) + dη (0, ampPower)) • cz j l m (z - 1) + DZ * cz j l m z -
          (dη (q, 0) * lambdaPhase r j.val) • cz j (l.1, l.2 + 1) m z) := by
      exact (congrArg (fun ρ => OrdinaryFourierSolutionValue Z θ ex.2.2
        (fun d => Complex.exp (hScalar r j.val * ((ex.2.2 d).2 : ℂ))) (P.center j).primary (uz' j) ρ)
        e).mp (hZ' j)
    exact masterFourierCenterImage_eq_divisorVPrime X I r hr codimension g ω θ P j bound hb0
      (fun l m k hk => (hpole l m k hk).1) hexb (fun k hk => (horig k hk).1) (uz j) (uz' j) (cz j)
      (hZ j) c deg hc B cor hIn stride ampPower hstride _ hκ dη DZ hDiv _ hZ'' τ _ _ hτ (hrZ j) (hrZ' j)
      hmem.1 hmem'.1 hmem.2.1 hmem'.2.1

end HodgeAtoms
