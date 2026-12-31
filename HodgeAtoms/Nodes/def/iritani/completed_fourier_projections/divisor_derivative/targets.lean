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
import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections.bulk_derivative.targets
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_divisor_derivative.explicit
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_divisor_derivative.pole_cone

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
/-- On the base: if the solution value of `v'` is the divisor derivative of the solution value of `v` for
the class `D` and the weight `dη`, then `v'` is `z dη v + (dη τ + D) ⋆_τ v`. -/
theorem masterFourierBaseValue_eq_divisorVPrime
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
    (hv' : ∀ l m, (l ∉ (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.2.1 ∨ ∃ j, Odd (θ j) ∧ 1 < m j) → v' l m = 0)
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
    (dη : (N₁[X.over] × (Fin 3 → ℤ)) →+ ℂ)
    (D : OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)
    (hDiv : ∀ (t : Fin K) (d : effectiveNumericalCurveClasses X.structureMap) (Q : Fin K →₀ ℕ) (n : ℕ),
      ∑ i, c.repr D i • (((fourierLeftBulkCoefficient
          (fun k => if decide (deg k % 2 = 1) then (1 : ℤ) else 0) i Q : ℤ) : ℂ) •
        genusZeroFundamentalSolution B c (fun j => decide (deg j % 2 = 1)) cor (c t)
          (decide (deg t % 2 = 1)) d (Q + Finsupp.single i 1) (n + 1)) =
        dη ((masterFourierNovikovExponents X I r hr codimension g).1 d) • genusZeroFundamentalSolution B c (fun j => decide (deg j % 2 = 1)) cor (c t)
          (decide (deg t % 2 = 1)) d Q (n + 1) +
        D * genusZeroFundamentalSolution B c (fun j => decide (deg j % 2 = 1)) cor (c t)
          (decide (deg t % 2 = 1)) d Q n)
    (hout' : OrdinaryFourierSolutionValue X θ
      (masterFourierNovikovExponents X I r hr codimension g).1 (fun _ => 1)
      P.source.primary v'
      (fun l m z => dη l • out l m (z - 1) + D * out l m z)) :
    v' = divisorVPrime X θ (masterFourierNovikovExponents X I r hr codimension g).1
      (fun _ => 1) c deg B cor dη D
      P.source.primary v := by
  haveI : IsProjective X.over.hom := X.projective
  haveI : IsProper X.over.hom := inferInstance
  haveI : IsProper (X.over.left ↘ Spec (.of ℂ)) := inferInstanceAs (IsProper X.over.hom)
  haveI : SmoothOfRelativeDimension (TopologicalSpace.dim X.over.left)
      (X.over.left ↘ Spec (.of ℂ)) := SmoothOfRelativeDimension.of_isIntegral X.over.hom
  obtain ⟨φ, -, hφpos, hφfin, -, -⟩ := coneWeights_exists X I r hr codimension g
  obtain ⟨hadd, hzero, hfib, hmem, heven⟩ := sourceExponentFacts X I r hr codimension g
  exact eq_divisorVPrime_of_cone X θ _ (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.2.1 φ hφpos hφfin hadd
    hzero hfib hmem _ (fun l m hl => (P.source.support l m (Or.inl hl)).1) h00
    (fun l m n hn => odd_iff_odd_of_even_weight (heven l) (P.source.primary_degree l m n hn))
    v v' out hv (fun l m hl => hv' l m (Or.inl hl)) (fun l m hj => hv' l m (Or.inr hj)) hout c deg
    hc B cor hIn dη D hDiv hout'

open scoped Classical in
/-- On the blowup: if the solution value of `v'` is the divisor derivative of the solution value of `v` for
the class `D` and the weight `dη`, then `v'` is `z dη v + (dη τ + D) ⋆_τ v`. -/
theorem masterFourierBlowupValue_eq_divisorVPrime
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
    (hv' : ∀ l m, (l ∉ (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.2.2 ∨ ∃ j, Odd (θ j) ∧ 1 < m j) → v' l m = 0)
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
    (dη : (N₁[X.over] × (Fin 3 → ℤ)) →+ ℂ)
    (D : OrdinaryCohomologyRing (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ)
    (hDiv : ∀ (t : Fin K) (d : effectiveNumericalCurveClasses (smoothCenterBlowupVariety X I r hr codimension).structureMap) (Q : Fin K →₀ ℕ) (n : ℕ),
      ∑ i, c.repr D i • (((fourierLeftBulkCoefficient
          (fun k => if decide (deg k % 2 = 1) then (1 : ℤ) else 0) i Q : ℤ) : ℂ) •
        genusZeroFundamentalSolution B c (fun j => decide (deg j % 2 = 1)) cor (c t)
          (decide (deg t % 2 = 1)) d (Q + Finsupp.single i 1) (n + 1)) =
        dη ((masterFourierNovikovExponents X I r hr codimension g).2.1 d) • genusZeroFundamentalSolution B c (fun j => decide (deg j % 2 = 1)) cor (c t)
          (decide (deg t % 2 = 1)) d Q (n + 1) +
        D * genusZeroFundamentalSolution B c (fun j => decide (deg j % 2 = 1)) cor (c t)
          (decide (deg t % 2 = 1)) d Q n)
    (hout' : OrdinaryFourierSolutionValue (smoothCenterBlowupVariety X I r hr codimension) θ
      (masterFourierNovikovExponents X I r hr codimension g).2.1 (fun _ => 1)
      P.blowup.primary v'
      (fun l m z => dη l • out l m (z - 1) + D * out l m z)) :
    v' = divisorVPrime (smoothCenterBlowupVariety X I r hr codimension) θ (masterFourierNovikovExponents X I r hr codimension g).2.1
      (fun _ => 1) c deg B cor dη D
      P.blowup.primary v := by
  let Xt := smoothCenterBlowupVariety X I r hr codimension
  haveI : IsProjective Xt.over.hom := Xt.projective
  haveI : IsProper Xt.over.hom := inferInstance
  haveI : IsProper (Xt.over.left ↘ Spec (.of ℂ)) := inferInstanceAs (IsProper Xt.over.hom)
  haveI : SmoothOfRelativeDimension (TopologicalSpace.dim Xt.over.left)
      (Xt.over.left ↘ Spec (.of ℂ)) := SmoothOfRelativeDimension.of_isIntegral Xt.over.hom
  obtain ⟨-, φ, -, -, hφpos, hφfin⟩ := coneWeights_exists X I r hr codimension g
  obtain ⟨hadd, hzero, hfib, hmem, heven⟩ := blowupExponentFacts X I r hr codimension g
  exact eq_divisorVPrime_of_cone Xt θ _ (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.2.2 φ hφpos hφfin hadd
    hzero hfib hmem _ (fun l m hl => (P.blowup.support l m (Or.inl hl)).1) h00
    (fun l m n hn => odd_iff_odd_of_even_weight (heven l) (P.blowup.primary_degree l m n hn))
    v v' out hv (fun l m hl => hv' l m (Or.inl hl)) (fun l m hj => hv' l m (Or.inr hj)) hout c deg
    hc B cor hIn dη D hDiv hout'

open scoped Classical in
/-- On a branch of the centre: if the solution value of `v'` is the divisor derivative of the solution value
of `v` for the class `D` and the weight `dη`, plus a constant multiple of the value one loop mode higher and
minus a multiple of the value at the next Laurent exponent, then `v'` is `z dη v + (dη τ + D) ⋆_τ v` with
the same two corrections. -/
theorem masterFourierCenterValue_eq_divisorVPrime
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass C[X.over,I].blowUp)
    {N : ℕ} (θ : (Fin N ×ₗ ℕ) → ℤ) (P : MasterFourierParameterSpace X I r hr codimension g θ)
    (j : Fin (r - 1)) (bound : (N₁[X.over] × (Fin 3 → ℤ)) → ((Fin N ×ₗ ℕ) →₀ ℕ) → ℕ) (hbound0 : bound 0 0 = 0)
    (hpole : ∀ l m k, k < -(bound l m : ℤ) → (P.center j).primary (l, k) m = 0)
    (hexpLow : ∀ d, -(bound ((masterFourierNovikovExponents X I r hr codimension g).2.2 d).1 0 : ℤ) ≤
      ((masterFourierNovikovExponents X I r hr codimension g).2.2 d).2)
    (h0 : ∀ k : ℤ, k ≤ 0 → (P.center j).primary (0, k) 0 = 0)
    (v v' : (N₁[X.over] × (Fin 3 → ℤ)) × ℤ → ((Fin N ×ₗ ℕ) →₀ ℕ) →
      Polynomial (OrdinaryCohomologyRing (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over) ℂ))
    (out : (N₁[X.over] × (Fin 3 → ℤ)) × ℤ → ((Fin N ×ₗ ℕ) →₀ ℕ) → ℤ →
      OrdinaryCohomologyRing (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over) ℂ)
    (hv : ∀ l m, (l.1 ∉ (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1 ∨ ∃ j, Odd (θ j) ∧ 1 < m j) → v l m = 0)
    (hv' : ∀ l m, (l.1 ∉ (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1 ∨ ∃ j, Odd (θ j) ∧ 1 < m j) → v' l m = 0)
    (hvlow : ∀ l m, ∃ low : ℤ, ∀ k < low, v (l, k) m = 0)
    (hvlow' : ∀ l m, ∃ low : ℤ, ∀ k < low, v' (l, k) m = 0)
    (hout : OrdinaryFourierSolutionValue (masterCenterNormalData X I r hr codimension).1 θ
      (masterFourierNovikovExponents X I r hr codimension g).2.2 (fun d => Complex.exp (hScalar r j.val *
        (((masterFourierNovikovExponents X I r hr codimension g).2.2 d).2 : ℂ)))
      (P.center j).primary v out)
    {K : ℕ} (c : Module.Basis (Fin K) ℂ (OrdinaryCohomologyRing (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over) ℂ))
    (deg : Fin K → ℕ) (hc : ∀ i, ∃ e, c i = DirectSum.of _ (deg i) e)
    (B : OrdinaryCohomologyRing (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over) ℂ))
    (cor : effectiveNumericalCurveClasses (masterCenterNormalData X I r hr codimension).1.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs (masterCenterNormalData X I r hr codimension).1 B cor)
    (dη : (N₁[X.over] × (Fin 3 → ℤ)) × ℤ →+ ℂ)
    (D : OrdinaryCohomologyRing (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over) ℂ)
    (hDiv : ∀ (t : Fin K) (d : effectiveNumericalCurveClasses (masterCenterNormalData X I r hr codimension).1.structureMap) (Q : Fin K →₀ ℕ) (n : ℕ),
      ∑ i, c.repr D i • (((fourierLeftBulkCoefficient
          (fun k => if decide (deg k % 2 = 1) then (1 : ℤ) else 0) i Q : ℤ) : ℂ) •
        genusZeroFundamentalSolution B c (fun j => decide (deg j % 2 = 1)) cor (c t)
          (decide (deg t % 2 = 1)) d (Q + Finsupp.single i 1) (n + 1)) =
        dη ((masterFourierNovikovExponents X I r hr codimension g).2.2 d) • genusZeroFundamentalSolution B c (fun j => decide (deg j % 2 = 1)) cor (c t)
          (decide (deg t % 2 = 1)) d Q (n + 1) +
        D * genusZeroFundamentalSolution B c (fun j => decide (deg j % 2 = 1)) cor (c t)
          (decide (deg t % 2 = 1)) d Q n)
    (c₁ κ₁ : ℂ)
    (hout' : OrdinaryFourierSolutionValue (masterCenterNormalData X I r hr codimension).1 θ
      (masterFourierNovikovExponents X I r hr codimension g).2.2 (fun d => Complex.exp (hScalar r j.val *
        (((masterFourierNovikovExponents X I r hr codimension g).2.2 d).2 : ℂ)))
      (P.center j).primary v'
      (fun l m z => (dη l + c₁) • out l m (z - 1) + D * out l m z -
        κ₁ • out (l.1, l.2 + 1) m z))
    (l : (N₁[X.over] × (Fin 3 → ℤ)) × ℤ) (m : (Fin N ×ₗ ℕ) →₀ ℕ) :
    v' l m = divisorVPrime (masterCenterNormalData X I r hr codimension).1 θ (masterFourierNovikovExponents X I r hr codimension g).2.2
      (fun d => Complex.exp (hScalar r j.val *
        (((masterFourierNovikovExponents X I r hr codimension g).2.2 d).2 : ℂ))) c deg B cor dη D
      (P.center j).primary v l m + c₁ • (Polynomial.X * v l m) - κ₁ • v (l.1, l.2 + 1) m := by
  let Z := (masterCenterNormalData X I r hr codimension).1
  haveI : IsProjective Z.over.hom := Z.projective
  haveI : IsProper Z.over.hom := inferInstance
  haveI : IsProper (Z.over.left ↘ Spec (.of ℂ)) := inferInstanceAs (IsProper Z.over.hom)
  haveI : SmoothOfRelativeDimension (TopologicalSpace.dim Z.over.left)
      (Z.over.left ↘ Spec (.of ℂ)) := SmoothOfRelativeDimension.of_isIntegral Z.over.hom
  obtain ⟨ρ, -, hρpos, -, hρfin⟩ := blowup_exists_rho X I r hr codimension g ω N
  obtain ⟨hadd, -, hfib, hmem, -⟩ := centerExponentFacts X I r hr codimension g
  obtain ⟨-, -, -, -, heven⟩ := sourceExponentFacts X I r hr codimension g
  have hsub : ∀ l, l ∈ (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1 →
      l ∈ (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.2.2 := fun l hl => by
    rw [fourierInputCt_eq]
    exact AddSubmonoid.mem_sup_left (AddSubmonoid.mem_sup_left hl)
  have hchar : ∀ d d', Complex.exp (hScalar r j.val *
      (((masterFourierNovikovExponents X I r hr codimension g).2.2 (d + d')).2 : ℂ)) =
      Complex.exp (hScalar r j.val * (((masterFourierNovikovExponents X I r hr codimension g).2.2 d).2 : ℂ)) *
        Complex.exp (hScalar r j.val * (((masterFourierNovikovExponents X I r hr codimension g).2.2 d').2 : ℂ)) := by
    intro d d'
    rw [hadd d d', Prod.snd_add, Int.cast_add, mul_add, Complex.exp_add]
  have hchar0 : Complex.exp (hScalar r j.val *
      (((masterFourierNovikovExponents X I r hr codimension g).2.2 0).2 : ℂ)) = 1 := by
    rw [(masterFourierCenterExponent_ne_zero X I r hr codimension g).2, Prod.snd_zero, Int.cast_zero,
      mul_zero, Complex.exp_zero]
  exact eq_divisorVPrime_of_pole_cone Z θ _ _ hchar0 hchar (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1 ρ
    (fun l m hl h => hρpos l m (hsub l hl) h)
    (fun C => (hρfin C).subset fun p hp => ⟨hsub _ hp.1, hp.2⟩) hadd
    (masterFourierCenterExponent_ne_zero X I r hr codimension g).1 hfib hmem bound hbound0 hexpLow _
    (fun l m hl => ((P.center j).support l m (Or.inl fun h => hl h.1)).1) hpole h0
    (fun l m n hn => odd_iff_odd_of_even_weight ((heven l.1).sub (even_two_mul l.2))
      ((P.center j).primary_degree l m n hn))
    v v' out (fun l m hl => hv l m (Or.inl hl)) (fun l m hl => hv' l m (Or.inl hl)) hvlow hvlow'
    (fun l m hj => hv l m (Or.inr hj)) (fun l m hj => hv' l m (Or.inr hj))
    hout c deg hc B cor hIn dη D hDiv c₁ κ₁ 1 hout' l m

end HodgeAtoms
