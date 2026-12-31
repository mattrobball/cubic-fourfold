module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections
public import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_flat_equations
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
import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections.bulk_derivative.zero_word
import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections.bulk_derivative.zero_word_images
import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections.bulk_derivative.images
import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections.bulk_derivative.center_image
import HodgeAtoms.Nodes.«def».iritani.master_fourier_flat_equations.api
import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece.api
import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization.primary_zero
import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization.center_bound.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.finite_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.clause_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.string_divisor_pullback.novikov_substitution_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_amplitude.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_phase.api
public import HodgeAtoms.Nodes.«def».iritani.fourier_projection_maps.values

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj BigOperators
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
/-- The completed Fourier images commute with the bulk derivative: if a source element `R'` has the
slices `z ∂_a R`, then on `X`, on the blowup and on every center branch the image of `R'` is
`z ∂_a V + (∂_a τ) ⋆_τ V` for the image `V` of `R`, where `τ` is the actual Fourier parameter in the
common exponents. -/
theorem completedFourierProjections_bulk_derivative (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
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
    let sub := blowupSubstitutionCoordinates N₁[X.over] s
    let incl (l : Λ) : Λ × ℤ := (l,0)
    let la (l : Λ) : Λ × ℤ := (sub.1 l,sub.2 l)
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let Z := (masterCenterNormalData X I r hr codimension).1
    let ex := masterFourierNovikovExponents X I r hr codimension g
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
        ∀ (w : ℤ) (p p' : pos) (R R' : rat) (a : J), input w p R → input (w + 2 - θ a) p' R' →
          (∀ d m, slice R' d m = fourierLeftBulkCoefficient θ a m •
            (localizedZ F * slice R d (m + Finsupp.single a 1))) →
          ∀ (t : G.1 w) (t' : G.1 (w + 2 - θ a)), t.val = word 0 0 R → t'.val = word 0 0 R' →
          (∀ {K : ℕ} (c : Module.Basis (Fin K) ℂ (OrdinaryCohomologyRing (ComplexPoint X.over) ℂ))
            (deg : Fin K → ℕ), (∀ i, ∃ e, c i = DirectSum.of _ (deg i) e) →
            ∀ B cor, OrdinaryFundamentalSolutionInputs X B cor →
            ∀ τ, FourierCoefficientReindex la P.source.primary τ →
              (maps.baseValue _ t') =
                bulkVPrime X θ (fun d => la (ex.1 d)) (fun _ => 1) c deg B cor τ
                  (maps.baseValue w t) a) ∧
          (∀ {K : ℕ} (c : Module.Basis (Fin K) ℂ (OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ))
            (deg : Fin K → ℕ), (∀ i, ∃ e, c i = DirectSum.of _ (deg i) e) →
            ∀ B cor, OrdinaryFundamentalSolutionInputs Xt B cor →
            ∀ τ, FourierCoefficientReindex incl P.blowup.primary τ →
              (maps.blowupValue _ t') =
                bulkVPrime Xt θ (fun d => incl (ex.2.1 d)) (fun _ => 1) c deg B cor τ
                  (maps.blowupValue w t) a) ∧
          ∀ j : Fin (r - 1), let scale (l : Λ × ℤ) : Λ × ℤ := (l.1, stride * l.2)
          (∀ {K : ℕ} (c : Module.Basis (Fin K) ℂ (OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ))
            (deg : Fin K → ℕ), (∀ i, ∃ e, c i = DirectSum.of _ (deg i) e) →
            ∀ B cor, OrdinaryFundamentalSolutionInputs Z B cor →
            ∀ τ, FourierCoefficientReindex scale (P.center j).primary τ →
              (maps.centerValue j _ t') =
                bulkVPrime Z θ (fun d => scale (ex.2.2 d)) (fun d => Complex.exp (hScalar r j.val * ((ex.2.2 d).2 : ℂ))) c deg B cor τ
                  (maps.centerValue j w t) a)) := by
  intro F A H J bulk Λ L D lat QW Ct wt coord s stride sub incl la Xt Z ex M pos rat V word slice
    chamber laurent chamberDegree lauDegree b one degree hone hdeg P hP θ input G XT XB ZB
    maps hmaps w p p' R R' a hR hR' hslice t t' ht ht'
  obtain ⟨bx, bt, cz, vx, vt, uz, -, hFlat, hvx, hvt, hX, hXt, hZ, hrT, hrB, hrZ⟩ :=
    completedFourierProjections_zero_word X I r hr codimension g ω h N b degree P maps hmaps w p R hR
      t ht
  have hder := ((masterFourierFlatEquations_iff X I r hr codimension g h θ w (slice R) bx bt cz).mp
    hFlat).1 a
  have hs : slice R' = _ := funext fun d => funext fun m => hslice d m
  rw [← hs] at hder
  obtain ⟨vx', vt', uz', hvx', hvt', hX', hXt', hZ', hrT', hrB', hrZ'⟩ :=
    completedFourierProjections_zero_word_of_images X I r hr codimension g ω h N b degree P maps hmaps _
      p' R' hR' t' ht' _ _ _ hder
  obtain ⟨h0X, h0T, -⟩ := geometricFourierUnitFactorization_primary_zero X I r hr codimension g ω N
    b one degree hdeg P hP
  refine ⟨fun {K} c deg hc B cor hIn τ hτ => ?_, fun {K} c deg hc B cor hIn τ hτ => ?_, fun j => ?_⟩
  · exact masterFourierBaseImage_eq_bulkVPrime X I r hr codimension g θ P h0X vx vx' bx
      (fun l m hl => (hvx l m hl).1) (fun l m hl => (hvx' l m hl).1) hX c deg hc B cor hIn a hX'
      (sub.1.prod sub.2) (blowupSubstitutionCoordinates_injective _ s
        (ramificationIndex_ne_zero_of_two_le _ _)) τ _ _ hτ hrB hrB'
      fun l m hj => (mem_fourierTargetPositivePiece_iff.mp (maps.baseValue_mem _ t')).1 l m
        (Or.inr hj)
  · exact masterFourierBlowupImage_eq_bulkVPrime X I r hr codimension g θ P h0T vt vt' bt
      (fun l m hl => (hvt l m hl).1) (fun l m hl => (hvt' l m hl).1) hXt c deg hc B cor hIn a hXt'
      (AddMonoidHom.inl Λ ℤ) (fun x y h => (Prod.mk.inj (show (x, (0 : ℤ)) = (y, 0) from h)).1) τ _ _ hτ hrT hrT'
      fun l m hj => (mem_fourierTargetPositivePiece_iff.mp (maps.blowupValue_mem _ t')).1 l m
        (Or.inr hj)
  · intro scale K c deg hc B cor hIn τ hτ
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
    have hmem' := mem_fourierTargetPositivePiece_iff.mp (maps.centerValue_mem j _ t')
    exact masterFourierCenterImage_eq_bulkVPrime X I r hr codimension g ω θ P j bound hb0
      (fun l m k hk => (hpole l m k hk).1) hexb (fun k hk => (horig k hk).1) (uz j) (uz' j) (cz j)
      (hZ j) c deg hc B cor hIn a (hZ' j) stride _ hstride _ hκ τ _ _ hτ (hrZ j) (hrZ' j)
      (fun l m hl => hmem.1 l m (Or.inl hl)) hmem'.1 hmem.2.1 hmem'.2.1

end HodgeAtoms
