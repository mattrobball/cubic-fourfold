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
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.values_phi
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.values.exponent_facts
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.blowup_rho
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.center_unique
import HodgeAtoms.Nodes.«def».iritani.master_fourier_images.cone_finite
import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex.api
import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections.divisor_derivative.targets
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_divisor_derivative.reindex_translate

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
/-- On the base: if the solution value of `v'` is the divisor derivative of the solution value of `v` for the
class `D` and the weight `dη` of the common exponents, then after the change of the Novikov exponents the
family of `v'` is `z dη V + (dη T + D) ⋆_T V` for the family `V` of `v`. -/
theorem masterFourierBaseImage_eq_divisorVPrime
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    {N : ℕ} (θ : (Fin N ×ₗ ℕ) → ℤ) (P : MasterFourierParameterSpace X I r hr codimension g θ)
    (h00 : P.source.primary 0 0 = 0)
    (v v' : (N₁[X.over] × (Fin 3 → ℤ)) → ((Fin N ×ₗ ℕ) →₀ ℕ) →
      Polynomial (OrdinaryCohomologyRing (ComplexPoint X.over) ℂ))
    (out : (N₁[X.over] × (Fin 3 → ℤ)) → ((Fin N ×ₗ ℕ) →₀ ℕ) → ℤ →
      OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)
    (hv : ∀ l m, l ∉ (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.2.1 → v l m = 0)
    (hv' : ∀ l m, l ∉ (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.2.1 → v' l m = 0)
    (hout : OrdinaryFourierSolutionValue X θ
      (masterFourierNovikovExponents X I r hr codimension g).1 (fun _ => 1)
      P.source.primary v out)
    {K : ℕ} (c : Module.Basis (Fin K) ℂ (OrdinaryCohomologyRing (ComplexPoint X.over) ℂ))
    (deg : Fin K → ℕ) (hc : ∀ i, ∃ e, c i = DirectSum.of _ (deg i) e)
    (B : OrdinaryCohomologyRing (ComplexPoint X.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint X.over) ℂ))
    (cor : effectiveNumericalCurveClasses X.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint X.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint X.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs X B cor)
    (ψ : (N₁[X.over] × (Fin 3 → ℤ)) →+ (N₁[X.over] × (Fin 3 → ℤ)) × ℤ) (hψ : Function.Injective ψ)
    (dη : (N₁[X.over] × (Fin 3 → ℤ)) × ℤ →+ ℂ)
    (D : OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)
    (hDiv : ∀ (t : Fin K) (d : effectiveNumericalCurveClasses X.structureMap) (Q : Fin K →₀ ℕ) (n : ℕ),
      ∑ i, c.repr D i • (((fourierLeftBulkCoefficient
          (fun k => if decide (deg k % 2 = 1) then (1 : ℤ) else 0) i Q : ℤ) : ℂ) •
        genusZeroFundamentalSolution B c (fun j => decide (deg j % 2 = 1)) cor (c t)
          (decide (deg t % 2 = 1)) d (Q + Finsupp.single i 1) (n + 1)) =
        dη (ψ ((masterFourierNovikovExponents X I r hr codimension g).1 d)) • genusZeroFundamentalSolution B c (fun j => decide (deg j % 2 = 1)) cor (c t)
          (decide (deg t % 2 = 1)) d Q (n + 1) +
        D * genusZeroFundamentalSolution B c (fun j => decide (deg j % 2 = 1)) cor (c t)
          (decide (deg t % 2 = 1)) d Q n)
    (hout' : OrdinaryFourierSolutionValue X θ
      (masterFourierNovikovExponents X I r hr codimension g).1 (fun _ => 1)
      P.source.primary v'
      (fun l m z => dη (ψ l) • out l m (z - 1) + D * out l m z))
    (T' : (N₁[X.over] × (Fin 3 → ℤ)) × ℤ → ((Fin N ×ₗ ℕ) →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)
    (V V' : (N₁[X.over] × (Fin 3 → ℤ)) × ℤ → ((Fin N ×ₗ ℕ) →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint X.over) ℂ))
    (hT : FourierCoefficientReindex ψ P.source.primary T') (hV : FourierCoefficientReindex ψ v V)
    (hV' : FourierCoefficientReindex ψ v' V')
    (hoddV : ∀ l m, (∃ j, Odd (θ j) ∧ 1 < m j) → V l m = 0)
    (hodd : ∀ l m, (∃ j, Odd (θ j) ∧ 1 < m j) → V' l m = 0) :
    V' = divisorVPrime X θ (fun d => ψ ((masterFourierNovikovExponents X I r hr codimension g).1 d))
      (fun _ => 1) c deg B cor dη D T' V := by
  refine eq_divisorVPrime_of_reindex X θ _ (fun _ => 1) c deg B cor hIn P.source.primary v v'
    (fun l m hj => (fourierCoefficientReindex_apply_of_injective hV hψ l m).symm.trans (hoddV _ m hj))
    (dη.comp ψ) D ψ hψ dη (fun _ => rfl) T' V V' hT ?_ hV hV'
  refine masterFourierBaseValue_eq_divisorVPrime X I r hr codimension g θ P h00 v v' out hv
    (fun l m hl => ?_) hout c deg hc B cor hIn (dη.comp ψ) D hDiv hout'
  rcases hl with hl | hl
  · exact hv' l m hl
  · exact (fourierCoefficientReindex_apply_of_injective hV' hψ l m).symm.trans (hodd _ m hl)

open scoped Classical in
/-- On the blowup: if the solution value of `v'` is the divisor derivative of the solution value of `v` for
the class `D` and the weight `dη` of the common exponents, then after the change of the Novikov exponents the
family of `v'` is `z dη V + (dη T + D) ⋆_T V` for the family `V` of `v`. -/
theorem masterFourierBlowupImage_eq_divisorVPrime
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    {N : ℕ} (θ : (Fin N ×ₗ ℕ) → ℤ) (P : MasterFourierParameterSpace X I r hr codimension g θ)
    (h00 : P.blowup.primary 0 0 = 0)
    (v v' : (N₁[X.over] × (Fin 3 → ℤ)) → ((Fin N ×ₗ ℕ) →₀ ℕ) →
      Polynomial (OrdinaryCohomologyRing (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ))
    (out : (N₁[X.over] × (Fin 3 → ℤ)) → ((Fin N ×ₗ ℕ) →₀ ℕ) → ℤ →
      OrdinaryCohomologyRing (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ)
    (hv : ∀ l m, l ∉ (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.2.2 → v l m = 0)
    (hv' : ∀ l m, l ∉ (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.2.2 → v' l m = 0)
    (hout : OrdinaryFourierSolutionValue (smoothCenterBlowupVariety X I r hr codimension) θ
      (masterFourierNovikovExponents X I r hr codimension g).2.1 (fun _ => 1)
      P.blowup.primary v out)
    {K : ℕ} (c : Module.Basis (Fin K) ℂ (OrdinaryCohomologyRing (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ))
    (deg : Fin K → ℕ) (hc : ∀ i, ∃ e, c i = DirectSum.of _ (deg i) e)
    (B : OrdinaryCohomologyRing (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ))
    (cor : effectiveNumericalCurveClasses (smoothCenterBlowupVariety X I r hr codimension).structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs (smoothCenterBlowupVariety X I r hr codimension) B cor)
    (ψ : (N₁[X.over] × (Fin 3 → ℤ)) →+ (N₁[X.over] × (Fin 3 → ℤ)) × ℤ) (hψ : Function.Injective ψ)
    (dη : (N₁[X.over] × (Fin 3 → ℤ)) × ℤ →+ ℂ)
    (D : OrdinaryCohomologyRing (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ)
    (hDiv : ∀ (t : Fin K) (d : effectiveNumericalCurveClasses (smoothCenterBlowupVariety X I r hr codimension).structureMap) (Q : Fin K →₀ ℕ) (n : ℕ),
      ∑ i, c.repr D i • (((fourierLeftBulkCoefficient
          (fun k => if decide (deg k % 2 = 1) then (1 : ℤ) else 0) i Q : ℤ) : ℂ) •
        genusZeroFundamentalSolution B c (fun j => decide (deg j % 2 = 1)) cor (c t)
          (decide (deg t % 2 = 1)) d (Q + Finsupp.single i 1) (n + 1)) =
        dη (ψ ((masterFourierNovikovExponents X I r hr codimension g).2.1 d)) • genusZeroFundamentalSolution B c (fun j => decide (deg j % 2 = 1)) cor (c t)
          (decide (deg t % 2 = 1)) d Q (n + 1) +
        D * genusZeroFundamentalSolution B c (fun j => decide (deg j % 2 = 1)) cor (c t)
          (decide (deg t % 2 = 1)) d Q n)
    (hout' : OrdinaryFourierSolutionValue (smoothCenterBlowupVariety X I r hr codimension) θ
      (masterFourierNovikovExponents X I r hr codimension g).2.1 (fun _ => 1)
      P.blowup.primary v'
      (fun l m z => dη (ψ l) • out l m (z - 1) + D * out l m z))
    (T' : (N₁[X.over] × (Fin 3 → ℤ)) × ℤ → ((Fin N ×ₗ ℕ) →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ)
    (V V' : (N₁[X.over] × (Fin 3 → ℤ)) × ℤ → ((Fin N ×ₗ ℕ) →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ))
    (hT : FourierCoefficientReindex ψ P.blowup.primary T') (hV : FourierCoefficientReindex ψ v V)
    (hV' : FourierCoefficientReindex ψ v' V')
    (hoddV : ∀ l m, (∃ j, Odd (θ j) ∧ 1 < m j) → V l m = 0)
    (hodd : ∀ l m, (∃ j, Odd (θ j) ∧ 1 < m j) → V' l m = 0) :
    V' = divisorVPrime (smoothCenterBlowupVariety X I r hr codimension) θ (fun d => ψ ((masterFourierNovikovExponents X I r hr codimension g).2.1 d))
      (fun _ => 1) c deg B cor dη D T' V := by
  refine eq_divisorVPrime_of_reindex (smoothCenterBlowupVariety X I r hr codimension) θ _ (fun _ => 1) c deg B cor hIn P.blowup.primary v v'
    (fun l m hj => (fourierCoefficientReindex_apply_of_injective hV hψ l m).symm.trans (hoddV _ m hj))
    (dη.comp ψ) D ψ hψ dη (fun _ => rfl) T' V V' hT ?_ hV hV'
  refine masterFourierBlowupValue_eq_divisorVPrime X I r hr codimension g θ P h00 v v' out hv
    (fun l m hl => ?_) hout c deg hc B cor hIn (dη.comp ψ) D hDiv hout'
  rcases hl with hl | hl
  · exact hv' l m hl
  · exact (fourierCoefficientReindex_apply_of_injective hV' hψ l m).symm.trans (hodd _ m hl)

end HodgeAtoms
