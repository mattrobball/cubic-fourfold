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
import Mathlib.Tactic.Linarith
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
/-- On a branch of the centre: if the solution value of `v'` is the divisor derivative of the solution value of
`v` for the class `D` and the weight `dη` of the common exponents, with the weight of the shift `amp` added and
a multiple of the value at the next Laurent exponent subtracted, and the families are scaled by a nonzero
constant and carried to rescaled and shifted Laurent exponents, then the family of `v'` is
`z dη V + (dη T + D) ⋆_T V` minus the same multiple of the translate of `V` by one step of the Laurent
exponent. -/
theorem masterFourierCenterImage_eq_divisorVPrime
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
    (stride amp : ℤ) (hstride : 1 ≤ stride) (κ : ℂ) (hκ : κ ≠ 0)
    (dη : (N₁[X.over] × (Fin 3 → ℤ)) × ℤ →+ ℂ)
    (D : OrdinaryCohomologyRing (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over) ℂ)
    (hDiv : ∀ (t : Fin K) (d : effectiveNumericalCurveClasses (masterCenterNormalData X I r hr codimension).1.structureMap) (Q : Fin K →₀ ℕ) (n : ℕ),
      ∑ i, c.repr D i • (((fourierLeftBulkCoefficient
          (fun k => if decide (deg k % 2 = 1) then (1 : ℤ) else 0) i Q : ℤ) : ℂ) •
        genusZeroFundamentalSolution B c (fun j => decide (deg j % 2 = 1)) cor (c t)
          (decide (deg t % 2 = 1)) d (Q + Finsupp.single i 1) (n + 1)) =
        dη (((masterFourierNovikovExponents X I r hr codimension g).2.2 d).1,
          stride * ((masterFourierNovikovExponents X I r hr codimension g).2.2 d).2) • genusZeroFundamentalSolution B c (fun j => decide (deg j % 2 = 1)) cor (c t)
          (decide (deg t % 2 = 1)) d Q (n + 1) +
        D * genusZeroFundamentalSolution B c (fun j => decide (deg j % 2 = 1)) cor (c t)
          (decide (deg t % 2 = 1)) d Q n)
    (κ₁ : ℂ)
    (hout' : OrdinaryFourierSolutionValue (masterCenterNormalData X I r hr codimension).1 θ
      (masterFourierNovikovExponents X I r hr codimension g).2.2 (fun d => Complex.exp (hScalar r j.val *
        (((masterFourierNovikovExponents X I r hr codimension g).2.2 d).2 : ℂ)))
      (P.center j).primary v'
      (fun l m z => (dη (l.1, stride * l.2) + dη (0, amp)) • out l m (z - 1) + D * out l m z -
        κ₁ • out (l.1, l.2 + 1) m z))
    (T' : (N₁[X.over] × (Fin 3 → ℤ)) × ℤ → ((Fin N ×ₗ ℕ) →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over) ℂ)
    (V V' : (N₁[X.over] × (Fin 3 → ℤ)) × ℤ → ((Fin N ×ₗ ℕ) →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over) ℂ))
    (hT : FourierCoefficientReindex (fun l : (N₁[X.over] × (Fin 3 → ℤ)) × ℤ => (l.1, stride * l.2))
      (P.center j).primary T')
    (hV : FourierCoefficientReindex
      (fun l : (N₁[X.over] × (Fin 3 → ℤ)) × ℤ => (l.1, stride * l.2 + amp)) (fun l m => κ • v l m) V)
    (hV' : FourierCoefficientReindex
      (fun l : (N₁[X.over] × (Fin 3 → ℤ)) × ℤ => (l.1, stride * l.2 + amp)) (fun l m => κ • v' l m) V')
    (hVs : ∀ l m, (l.1 ∉ (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1 ∨ ∃ j, Odd (θ j) ∧ 1 < m j) → V l m = 0)
    (hVs' : ∀ l m, (l.1 ∉ (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1 ∨ ∃ j, Odd (θ j) ∧ 1 < m j) → V' l m = 0)
    (hVl : ∀ l m, ∃ low : ℤ, ∀ k < low, V (l, k) m = 0)
    (hVl' : ∀ l m, ∃ low : ℤ, ∀ k < low, V' (l, k) m = 0)
    (l' : (N₁[X.over] × (Fin 3 → ℤ)) × ℤ) (m : (Fin N ×ₗ ℕ) →₀ ℕ) :
    V' l' m = divisorVPrime (masterCenterNormalData X I r hr codimension).1 θ
      (fun d => (((masterFourierNovikovExponents X I r hr codimension g).2.2 d).1,
        stride * ((masterFourierNovikovExponents X I r hr codimension g).2.2 d).2))
      (fun d => Complex.exp (hScalar r j.val *
        (((masterFourierNovikovExponents X I r hr codimension g).2.2 d).2 : ℂ))) c deg B cor dη D T' V l' m -
      κ₁ • V (l'.1, l'.2 + stride) m := by
  let ψ : (N₁[X.over] × (Fin 3 → ℤ)) × ℤ →+ (N₁[X.over] × (Fin 3 → ℤ)) × ℤ := (AddMonoidHom.id (N₁[X.over] × (Fin 3 → ℤ))).prodMap (AddMonoidHom.mulLeft stride)
  have hψ : Function.Injective ψ := fun x y h => by
    have h0 : (x.1, stride * x.2) = (y.1, stride * y.2) := h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h0
    exact Prod.ext h1 (mul_left_cancel₀ (by omega : stride ≠ 0) h2)
  have he : (fun l : (N₁[X.over] × (Fin 3 → ℤ)) × ℤ => (l.1, stride * l.2 + amp)) = fun l => ψ l + (0, amp) :=
    funext fun l => Prod.ext (add_zero l.1).symm rfl
  rw [he] at hV hV'
  have hψs : Function.Injective fun l : (N₁[X.over] × (Fin 3 → ℤ)) × ℤ => ψ l + (0, amp) := fun x y h => hψ (add_right_cancel h)
  have hzero : ∀ {u o : (N₁[X.over] × (Fin 3 → ℤ)) × ℤ → ((Fin N ×ₗ ℕ) →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over) ℂ)},
      FourierCoefficientReindex (fun l : (N₁[X.over] × (Fin 3 → ℤ)) × ℤ => ψ l + (0, amp)) (fun l m => κ • u l m) o →
      ∀ l m, o (ψ l + (0, amp)) m = 0 → u l m = 0 := by
    intro u o ho l m h0
    have h1 := (fourierCoefficientReindex_apply_of_injective ho hψs l m).symm.trans h0
    exact (smul_eq_zero.mp h1).resolve_left hκ
  have hlow : ∀ {u o : (N₁[X.over] × (Fin 3 → ℤ)) × ℤ → ((Fin N ×ₗ ℕ) →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over) ℂ)},
      FourierCoefficientReindex (fun l : (N₁[X.over] × (Fin 3 → ℤ)) × ℤ => ψ l + (0, amp)) (fun l m => κ • u l m) o →
      (∀ l m, ∃ low : ℤ, ∀ k < low, o (l, k) m = 0) →
      ∀ l m, ∃ low : ℤ, ∀ k < low, u (l, k) m = 0 := by
    intro u o ho hl l m
    obtain ⟨low, hl⟩ := hl l m
    refine ⟨min 0 (low - amp), fun k hk => hzero ho (l, k) m ?_⟩
    have h1 := lt_of_lt_of_le hk (min_le_left _ _)
    have h2 := lt_of_lt_of_le hk (min_le_right _ _)
    have h3 : ψ (l, k) + (0, amp) = (l, stride * k + amp) := Prod.ext (add_zero l) rfl
    rw [h3]
    exact hl _ (by nlinarith)
  have hfst : ∀ l : (N₁[X.over] × (Fin 3 → ℤ)) × ℤ, (ψ l + (0, amp)).1 = l.1 := fun l => add_zero l.1
  have hψT : FourierCoefficientReindex ψ (P.center j).primary T' := hT
  have hu : l' + ψ (0, 1) = (l'.1, l'.2 + stride) :=
    Prod.ext (add_zero l'.1) (congrArg (l'.2 + ·) (mul_one stride))
  have hor : ∀ (l : (N₁[X.over] × (Fin 3 → ℤ)) × ℤ) (m : (Fin N ×ₗ ℕ) →₀ ℕ),
      (l.1 ∉ (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1 ∨ ∃ j, Odd (θ j) ∧ 1 < m j) →
      ((ψ l + (0, amp)).1 ∉ (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1 ∨
        ∃ j, Odd (θ j) ∧ 1 < m j) := by
    intro l m hl
    rwa [hfst]
  rw [← hu]
  refine divisorVPrime_reindex_translate (masterCenterNormalData X I r hr codimension).1 θ
    (masterFourierNovikovExponents X I r hr codimension g).2.2 _ c deg B cor hIn (P.center j).primary v v'
    (fun l m hj => hzero hV l m (hVs _ m (Or.inr hj))) (dη.comp ψ) D ψ hψ dη (fun _ => rfl) T' V V' hψT
    (0, amp) κ κ₁ (0, 1) (fun (l : (N₁[X.over] × (Fin 3 → ℤ)) × ℤ) m => ?_) hV hV' l' m
  have e := masterFourierCenterValue_eq_divisorVPrime X I r hr codimension g ω θ P j bound hbound0 hpole
    hexpLow h0 v v' out (fun l m hl => hzero hV l m (hVs _ m (hor l m hl)))
    (fun l m hl => hzero hV' l m (hVs' _ m (hor l m hl)))
    (hlow hV hVl) (hlow hV' hVl') hout c deg hc B cor hIn (dη.comp ψ) D hDiv (dη (0, amp)) κ₁ hout' l m
  have h1 : l + ((0, 1) : (N₁[X.over] × (Fin 3 → ℤ)) × ℤ) = (l.1, l.2 + 1) := Prod.ext (add_zero l.1) rfl
  rw [h1]
  exact e

end HodgeAtoms
