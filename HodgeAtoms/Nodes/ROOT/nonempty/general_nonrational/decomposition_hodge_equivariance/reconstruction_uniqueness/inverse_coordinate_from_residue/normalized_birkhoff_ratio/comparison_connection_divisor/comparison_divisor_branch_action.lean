module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.euler_weight_op
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.reconstruction_input_series
public import HodgeAtoms.Nodes.«def».iritani.descendant_power_series_evaluation
public import HodgeAtoms.Nodes.«def».iritani.coordinate_inverse
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_connection_data
public import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_divisor_derivative.divisor_prime
public import TauCeti.RingTheory.SuperMvPowerSeries.Derivative
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_blowup_map
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_base_map
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_restriction_coefficient
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_master_coordinates
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
public import TauCeti.RingTheory.HahnSeries.Map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_divisor.divisor_star_matrix
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_divisor.divisor_star_matrix_chain
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_divisor.branch_action.slice_finiteness_x
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_divisor.branch_action.slice_finiteness_z
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_divisor.branch_action.block_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_divisor.branch_action.divisor_outside
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_divisor.branch_action.signed_column
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.bulk_star_matrix
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.source_comparison.cohomology_bases
import HodgeAtoms.Nodes.change.ordinary_primary_hessian_columns.homogeneous_basis_inputs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.signed_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_origin
import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.regular_comparison
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.ordinary_cohomology_pullback_of
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.quantum.right_linear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_bounds
public noncomputable section

open TauCeti.AlgebraicGeometry.Chow (cyclesOfDimension cycleClass mem_cyclesOfDimension_iff mem_pointsOfDimension)
open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory CategoryTheory.Limits
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj DirectSum BigOperators Classical AlgebraicGeometry ContDiff Manifold TensorProduct
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q
local notation "unitClass" => fun (B : TopCat) =>
  (B.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ 0
    (B.constSingularCocycle ℂ (𝟙 _))

local notation "Idx(" a "," b "," r ")" => (Σ q, a q) ⊕ (Σ q, Fin (r - 1) × b q)
local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
local notation "A∞" => LaurentSeries (LaurentPolynomial ℂ)

private theorem comparison_branch_row_coeff {R H : Type} (coef : R → ℤ → ℂ)
    {x y : R} (h : x = y) (sgn : ℕ → ℂ) {q q' : ℕ} (hd : q = q')
    (c c' : H → ℂ) (hc : ∀ a, c a = c' a) (v : ℕ → H)
    (hneg : ∀ z, z < 0 → coef y z = 0)
    (hpos : ∀ n : ℕ, coef y n = sgn q * c (v n)) (z : ℤ) :
    coef x z = if 0 ≤ z then sgn q' * c' (v z.toNat) else 0 := by
  rw [h]
  split
  next hz =>
    have he := hpos z.toNat
    rw [Int.toNat_of_nonneg hz, hd, hc] at he
    exact he
  next hz => exact hneg z (lt_of_not_ge hz)

open TauCeti in
/-- The ordinary connection on one summand, before and after substitution. -/
private theorem comparison_branch_divisor_pair
    (Y : SmoothProjectiveComplexVariety)
    {Λ K : Type} [AddCommGroup Λ] [Fintype K] [LinearOrder K]
    (Wdeg : AddSubmonoid Λ) (eW : Wdeg →+ ℝ)
    (hpos : ∀ d : Wdeg, d ≠ 0 → 0 < eW d) (hfin_eW : ∀ c : ℝ, {d : Wdeg | eW d < c}.Finite)
    (p : K → ZMod 2) (degK : K → ℤ) (hp : ∀ i, Odd (degK i) ↔ p i = 1)
    (ex : effectiveNumericalCurveClasses Y.structureMap → Λ × ℤ)
    (ch : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    {N : ℕ} (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ) (hb : ∀ i, ∃ x, b i = DirectSum.of _ (deg i) x)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (u : K → 𝒮(p, eW, LaurentSeries ℂ))
    (hu : ∀ i, ((u i).coeff 0).coeff 0 = 0)
    (hpar_u : ∀ i d m, ((u i).coeff d).coeff m ≠ 0 → (oddDegree p m : ZMod 2) = p i)
    (σ : 𝒮(p, eW, A∞) →+* 𝒮(p, eW, A∞))
    (hσ : ∀ f, IsLoopBulkSubstitution p eW u f (σ f))
    (D_L : K → 𝒮(p, eW, A∞) →ₗ[A∞] 𝒮(p, eW, A∞))
    (hDL : ∀ (a : K) (x : 𝒮(p, eW, A∞)) (d : Wdeg),
      (D_L a x).coeff d =
        if p a = 1 then
          SuperMvPowerSeries.twist p (AlgHom.id A∞ A∞)
            (SuperMvPowerSeries.pderiv p (AlgHom.id A∞ A∞) a (x.coeff d))
        else SuperMvPowerSeries.pderiv p (AlgHom.id A∞ A∞) a (x.coeff d))
    (τ_slice τ_target : (Λ × ℤ) → (K →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (τ_slice_RW τ_target_RW : Fin N → 𝒮(p, eW, A∞))
    (hτ_slice_RW : ∀ t d m k z,
      ((((τ_slice_RW t).coeff d).coeff m).coeff k).coeff z =
        if z = 0 ∧ OddSquarefree p m then b.repr (τ_slice (d.val, k) m) t else 0)
    (hτ_target_RW : ∀ t d m k z,
      ((((τ_target_RW t).coeff d).coeff m).coeff k).coeff z =
        if z = 0 ∧ OddSquarefree p m then b.repr (τ_target (d.val, k) m) t else 0)
    (hσ_τ : ∀ t : Fin N, σ (τ_slice_RW t) = τ_target_RW t)
    (v₀ : K → (Λ × ℤ) → (K →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hv_supp₀ : ∀ j l m, l.1 ∉ Wdeg → v₀ j l m = 0)
    (V_mat₀ : Matrix (Fin N) K (𝒮(p, eW, A∞)))
    (hV_coef₀ : ∀ (α : Fin N) (j : K) (d : Wdeg) (ν : K →₀ ℕ) (k z : ℤ),
      ((((V_mat₀ α j).coeff d).coeff ν).coeff k).coeff z =
        if 0 ≤ z ∧ OddSquarefree p ν then
          ((-1 : ℂ) ^ (TauCeti.oddDegree p ν * deg α)) *
            b.repr ((v₀ j (d.val, k) ν).coeff z.toNat) α
        else 0)
    (v₁ : K → (Λ × ℤ) → (K →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hv_supp₁ : ∀ j l m, l.1 ∉ Wdeg → v₁ j l m = 0)
    (V_mat₁ : Matrix (Fin N) K (𝒮(p, eW, A∞)))
    (hV_coef₁ : ∀ (α : Fin N) (j : K) (d : Wdeg) (ν : K →₀ ℕ) (k z : ℤ),
      ((((V_mat₁ α j).coeff d).coeff ν).coeff k).coeff z =
        if 0 ≤ z ∧ OddSquarefree p ν then
          ((-1 : ℂ) ^ (TauCeti.oddDegree p ν * deg α)) *
            b.repr ((v₁ j (d.val, k) ν).coeff z.toNat) α
        else 0)
    (hexMem : ∀ dd, (ex dd).1 ∈ Wdeg)
    (hτs : ∀ l m, l.1 ∉ Wdeg → τ_slice l m = 0)
    (hτt : ∀ l m, l.1 ∉ Wdeg → τ_target l m = 0)
    (hps : ∀ l m q, (τ_slice l m) q ≠ 0 → (Odd q ↔ Odd (m.sum fun i e => (e : ℤ) * degK i)))
    (hpt : ∀ l m q, (τ_target l m) q ≠ 0 → (Odd q ↔ Odd (m.sum fun i e => (e : ℤ) * degK i)))
    (hfM : ∀ a l m, {s : effectiveNumericalCurveClasses Y.structureMap × ((Λ × ℤ) × (K →₀ ℕ)) × List ((Λ × ℤ) × (K →₀ ℕ)) |
      (ex s.1, 0) + s.2.1 + s.2.2.sum = (l, m) ∧
      τ_slice s.2.1.1 (s.2.1.2 + Finsupp.single a 1) ≠ 0 ∧
      ∀ y ∈ s.2.2, τ_slice y.1 y.2 ≠ 0}.Finite)
    (hlM : ∀ a (d : Wdeg) m, ∃ low : ℤ, ∀ k < low,
      ∀ (dd : effectiveNumericalCurveClasses Y.structureMap)
        (φ : (Λ × ℤ) × (K →₀ ℕ)) (Λ₁ : List ((Λ × ℤ) × (K →₀ ℕ))),
      (ex dd, 0) + φ + Λ₁.sum = ((d.val, k), m) →
      τ_slice φ.1 (φ.2 + Finsupp.single a 1) ≠ 0 →
      (∀ y ∈ Λ₁, τ_slice y.1 y.2 ≠ 0) → False)
    (hfB : ∀ j a l m, {s : effectiveNumericalCurveClasses Y.structureMap × ((Λ × ℤ) × (K →₀ ℕ)) × ((Λ × ℤ) × (K →₀ ℕ)) × List ((Λ × ℤ) × (K →₀ ℕ)) |
      (ex s.1, 0) + s.2.1 + s.2.2.1 + s.2.2.2.sum = (l, m) ∧
      v₀ j s.2.1.1 s.2.1.2 ≠ 0 ∧
      τ_slice s.2.2.1.1 (s.2.2.1.2 + Finsupp.single a 1) ≠ 0 ∧
      ∀ y ∈ s.2.2.2, τ_slice y.1 y.2 ≠ 0}.Finite)
    (hfs : ∀ l m, {s : effectiveNumericalCurveClasses Y.structureMap × ((Λ × ℤ) × (K →₀ ℕ)) × List ((Λ × ℤ) × (K →₀ ℕ)) |
      (ex s.1, 0) + s.2.1 + s.2.2.sum = (l, m) ∧
      (τ_slice s.2.1.1 s.2.1.2 ≠ 0 ∨ s.2.1 = (0, 0)) ∧
      ∀ y ∈ s.2.2, τ_slice y.1 y.2 ≠ 0}.Finite)
    (hft : ∀ l m, {s : effectiveNumericalCurveClasses Y.structureMap × ((Λ × ℤ) × (K →₀ ℕ)) × List ((Λ × ℤ) × (K →₀ ℕ)) |
      (ex s.1, 0) + s.2.1 + s.2.2.sum = (l, m) ∧
      (τ_target s.2.1.1 s.2.1.2 ≠ 0 ∨ s.2.1 = (0, 0)) ∧
      ∀ y ∈ s.2.2, τ_target y.1 y.2 ≠ 0}.Finite)
    (hls : ∀ (d : Wdeg) m, ∃ low : ℤ, ∀ k < low,
      ∀ (dd : effectiveNumericalCurveClasses Y.structureMap)
        (φ : (Λ × ℤ) × (K →₀ ℕ)) (Λ₁ : List ((Λ × ℤ) × (K →₀ ℕ))),
      (ex dd, 0) + φ + Λ₁.sum = ((d.val, k), m) →
      (τ_slice φ.1 φ.2 ≠ 0 ∨ φ = (0, 0)) →
      (∀ y ∈ Λ₁, τ_slice y.1 y.2 ≠ 0) → False)
    (hlt : ∀ (d : Wdeg) m, ∃ low : ℤ, ∀ k < low,
      ∀ (dd : effectiveNumericalCurveClasses Y.structureMap)
        (φ : (Λ × ℤ) × (K →₀ ℕ)) (Λ₁ : List ((Λ × ℤ) × (K →₀ ℕ))),
      (ex dd, 0) + φ + Λ₁.sum = ((d.val, k), m) →
      (τ_target φ.1 φ.2 ≠ 0 ∨ φ = (0, 0)) →
      (∀ y ∈ Λ₁, τ_target y.1 y.2 ≠ 0) → False)
    (hfvs : ∀ j l m, {s : effectiveNumericalCurveClasses Y.structureMap × ((Λ × ℤ) × (K →₀ ℕ)) × ((Λ × ℤ) × (K →₀ ℕ)) × List ((Λ × ℤ) × (K →₀ ℕ)) |
      (ex s.1, 0) + s.2.1 + s.2.2.1 + s.2.2.2.sum = (l, m) ∧
      v₀ j s.2.1.1 s.2.1.2 ≠ 0 ∧
      (τ_slice s.2.2.1.1 s.2.2.1.2 ≠ 0 ∨ s.2.2.1 = (0, 0)) ∧
      ∀ y ∈ s.2.2.2, τ_slice y.1 y.2 ≠ 0}.Finite)
    (hfvt : ∀ j l m, {s : effectiveNumericalCurveClasses Y.structureMap × ((Λ × ℤ) × (K →₀ ℕ)) × ((Λ × ℤ) × (K →₀ ℕ)) × List ((Λ × ℤ) × (K →₀ ℕ)) |
      (ex s.1, 0) + s.2.1 + s.2.2.1 + s.2.2.2.sum = (l, m) ∧
      v₁ j s.2.1.1 s.2.1.2 ≠ 0 ∧
      (τ_target s.2.2.1.1 s.2.2.1.2 ≠ 0 ∨ s.2.2.1 = (0, 0)) ∧
      ∀ y ∈ s.2.2.2, τ_target y.1 y.2 ≠ 0}.Finite) :
    let RW := 𝒮(p, eW, A∞)
    let coefW (x : RW) d m k z := (((x.coeff d).coeff m).coeff k).coeff z
    let sgn (m : K →₀ ℕ) (q : ℕ) : ℂ := (-1 : ℂ) ^ (TauCeti.oddDegree p m * q)
    let zS : A∞ := HahnSeries.single (0 : ℤ) (LaurentPolynomial.T 1)
    let D_mat (a : K) (U : Matrix (Fin N) K RW) : Matrix (Fin N) K RW :=
      fun o j => (if p a = 1 ∧ (deg o : ZMod 2) = 1 then (-1 : ℤˣ) else 1) • (zS • D_L a (U o j))
    let H := OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
    ∀ {I : Type} [Fintype I] (e : I ≃ Fin N) (row : I → K) (q : I → ℕ)
      (φ : I → H) (coord : H → I → ℂ) (Φ Ψ : Matrix K K RW),
    (∀ i, b (e i) = φ i) → (∀ x i, b.repr x (e i) = coord x i) →
    (∀ i, deg (e i) = q i) → (∀ i, p (row i) = (q i : ZMod 2)) →
    (∀ i j, V_mat₀ (e i) j = Φ (row i) j) →
    (∀ i j, V_mat₁ (e i) j = Ψ (row i) j) →
    (∀ m i, sgn m i * sgn m i = 1) →
    let der (a : K) : Matrix K K RW := fun i j =>
      (if p a = 1 ∧ p i = 1 then (-1 : ℤˣ) else 1) • (zS • D_L a (Φ i j))
    ∃ M : K → Matrix (Fin N) (Fin N) RW,
    (∀ a (A : Matrix K K RW), (∀ i j, (A * Φ) (row i) j = (M a * V_mat₀) (e i) j) →
      ∀ i j d m k z, coefW ((der a + A * Φ) (row i) j) d m k z =
        if 0 ≤ z then sgn m (q i) * coord
          ((bulkVPrime Y degK ex ch b deg B cor τ_slice (v₀ j) a (d.val,k) m).coeff z.toNat) i else 0) ∧
    ∀ (wt : (Λ × ℤ) →+ ℂ) (curveWt : Wdeg →+ ℂ),
    (∀ (d : Wdeg) (k : ℤ), wt (d.val, k) = curveWt d) →
    ∀ ξ : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ, (∀ q, ξ q ≠ 0 → Even q) →
    let coeffEmb : ℂ →+* A∞ :=
      (HahnSeries.C : LaurentPolynomial ℂ →+* A∞).comp (LaurentPolynomial.C : ℂ →+* LaurentPolynomial ℂ)
    let DcurveWt := eulerWeightOp p eW coeffEmb (curveWt.comp (AddMonoidHom.fst _ (K →₀ ℕ)))
    let E_mat (U : Matrix (Fin N) K RW) : Matrix (Fin N) K RW :=
      fun o j => zS • DcurveWt (U o j)
    ∃ MD_slice MD_target : Matrix (Fin N) (Fin N) RW,
    let E (U : Matrix K K RW) : Matrix K K RW := fun i j => zS • DcurveWt (U i j)
    (∀ A : Matrix K K RW, (∀ i j, (A * Φ) (row i) j = (MD_slice * V_mat₀) (e i) j) →
      ∀ i j d m k z, coefW ((E Φ + A * Φ) (row i) j) d m k z =
        if 0 ≤ z then sgn m (q i) * coord
          ((divisorVPrime Y degK ex ch b deg B cor wt ξ τ_slice (v₀ j) (d.val,k) m).coeff z.toNat) i else 0) ∧
    (∀ A : Matrix K K RW, (∀ i j, (A * Ψ) (row i) j = (MD_target * V_mat₁) (e i) j) →
      ∀ j l m n, (divisorVPrime Y degK ex ch b deg B cor wt ξ τ_target (v₁ j) l m).coeff n =
        ∑ i, (if h : l.1 ∈ Wdeg then sgn m (q i) *
          coefW ((E Ψ + A * Ψ) (row i) j) ⟨l.1,h⟩ m l.2 n else 0) • φ i) ∧
    ∀ W : K → RW, (∀ i d m, ((W i).coeff d).coeff m =
      HahnSeries.mapRingHom (LaurentPolynomial.C : ℂ →+* LaurentPolynomial ℂ)
        (((u i).coeff d).coeff m)) →
    let J_div (a : K) : Matrix (Fin N) (Fin N) RW :=
      Matrix.diagonal fun o =>
        (if p a = 1 ∧ (deg o : ZMod 2) = 1 then (-1 : ℤˣ) else 1) • DcurveWt (W a)
    MD_slice.map σ + ∑ a : K, J_div a * (M a).map σ = MD_target := by
  intro RW coefW sgn zS D_mat H I fi e row q φ coord Φ Ψ hbφ hc hd hpq hΦ hΨ hsq der
  refine (exists_bulkStarMatrix Y Wdeg eW p degK hp ex ch b deg hb B cor hIn τ_slice hps
    (fun a _ _ d m => (hlM a d m).imp fun _ h k hk dd φ l _ _ he _ hφ hl _ =>
      h k hk dd φ l he hφ hl) hfin_eW).elim fun M hm => ?_
  have bulk := bulkVPrime_eq_matrix_deriv_add_mul Y Wdeg eW hpos hfin_eW p degK hp ex ch
    b deg hb B cor hIn τ_slice hτs hps hexMem hfM D_L hDL M hm.1 hm.2 v₀ hv_supp₀
    V_mat₀ hV_coef₀ (fun a j => hfB j a)
  refine ⟨M, ?_, ?_⟩
  · intro a A hA i j d m k z
    have hrow : (der a + A * Φ) (row i) j = (D_mat a V_mat₀ + M a * V_mat₀) (e i) j := by
      refine congrArg₂ (· + ·) ?_ (hA i j)
      simp only [der, D_mat, hΦ, hd, hpq]
    exact comparison_branch_row_coeff (fun x z => coefW x d m k z) hrow (sgn m) (hd i)
      (fun y => b.repr y (e i)) _ (fun y => hc y i) _
      (bulk.1 a (e i) j d m k) (bulk.2 a (e i) j d m k) z
  intro wt curveWt hwt ξ heven coeffEmb DcurveWt E_mat
  have hdiv_letter_ne : ∀ {Y : SmoothProjectiveComplexVariety}
      (D_cls : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
      (τ' : (Λ × ℤ) → (K →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
      (φ : (Λ × ℤ) × (K →₀ ℕ)),
      divisorLetterFamily (Y := Y) (L := Λ × ℤ) (J := K) wt D_cls τ' φ.1 φ.2 ≠ 0 →
        (τ' φ.1 φ.2 ≠ 0 ∨ φ = (0, 0)) := by
    intro Y D_cls τ' φ hne
    by_cases h0 : φ = (0, 0)
    · exact Or.inr h0
    · left; intro hτ0
      apply hne
      rw [divisorLetterFamily_def (Y := Y) (L := Λ × ℤ) (J := K), hτ0, smul_zero, zero_add]
      by_cases hcond : (φ.1, φ.2) = 0
      · exfalso
        exact h0 (Prod.ext (congrArg Prod.fst hcond) (congrArg Prod.snd hcond))
      · rw [ite_eq_right hcond]
  refine (exists_divisorStarMatrix Y Wdeg eW p degK hp ex ch b deg hb B cor hIn wt ξ heven
    τ_slice hps (fun _ _ d m => (hls d m).imp fun _ h k hk dd φ l _ _ he _ hφ hl _ =>
      h k hk dd φ l he (hdiv_letter_ne ξ τ_slice φ hφ) hl) hfin_eW).elim fun MD_slice hms => ?_
  have acts := divisorVPrime_eq_matrix_deriv_add_mul Y Wdeg eW hpos hfin_eW p degK hp
    ex ch b deg hb B cor hIn wt curveWt hwt ξ heven τ_slice hτs hps hexMem MD_slice hms.1
    v₀ hv_supp₀ V_mat₀ hV_coef₀ (fun j l m => (hfvs j l m).subset fun s hs =>
      ⟨hs.1, hs.2.1, hdiv_letter_ne ξ τ_slice s.2.2.1 hs.2.2.1, hs.2.2.2⟩)
  refine (exists_divisorStarMatrix Y Wdeg eW p degK hp ex ch b deg hb B cor hIn wt ξ heven
    τ_target hpt (fun _ _ d m => (hlt d m).imp fun _ h k hk dd φ l _ _ he _ hφ hl _ =>
      h k hk dd φ l he (hdiv_letter_ne ξ τ_target φ hφ) hl) hfin_eW).elim fun MD_target hmt => ?_
  have actt := divisorVPrime_eq_matrix_deriv_add_mul Y Wdeg eW hpos hfin_eW p degK hp
    ex ch b deg hb B cor hIn wt curveWt hwt ξ heven τ_target hτt hpt hexMem MD_target hmt.1
    v₁ hv_supp₁ V_mat₁ hV_coef₁ (fun j l m => (hfvt j l m).subset fun s hs =>
      ⟨hs.1, hs.2.1, hdiv_letter_ne ξ τ_target s.2.2.1 hs.2.2.1, hs.2.2.2⟩)
  refine ⟨MD_slice, MD_target, ?_⟩
  intro E
  refine ⟨?_, ?_, ?_⟩
  · intro A hA i j d m k z
    have hrow : (E Φ + A * Φ) (row i) j = (E_mat V_mat₀ + MD_slice * V_mat₀) (e i) j := by
      refine congrArg₂ (· + ·) ?_ (hA i j)
      simp only [E, E_mat, hΦ]
    exact comparison_branch_row_coeff (fun x z => coefW x d m k z) hrow (sgn m) (hd i)
      (fun y => b.repr y (e i)) _ (fun y => hc y i) _
      (acts.1 (e i) j d m k) (acts.2 (e i) j d m k) z
  · intro A hA j l m n
    refine comparison_signed_readback Wdeg eW p e b φ hbφ q sgn
      (fun m i => hsq m i) row (E Ψ + A * Ψ) (E_mat V_mat₁ + MD_target * V_mat₁)
      (fun j => divisorVPrime Y degK ex ch b deg B cor wt ξ τ_target (v₁ j))
      (fun j => divisorVPrime_outside Wdeg degK wt ex hexMem ch b deg B cor hIn ξ τ_target
        hτt (v₁ j) (hv_supp₁ j)) ?_ j l m n ?_
    · intro o j d m k n
      rw [← hd, Equiv.apply_symm_apply]
      exact actt.2 o j d m k n
    · intro i
      refine congrArg₂ (· + ·) ?_ (hA i j)
      simp only [E, E_mat, hΨ]
  intro W hW
  exact divisorStarMatrix_subst_chain Y Wdeg eW hpos hfin_eW p degK hp ex hexMem ch b deg B cor
    wt curveWt hwt ξ u hu hpar_u σ hσ D_L hDL W hW τ_slice τ_target hτs hτt hfM
    (fun a _ _ d m => (hlM a d m).imp fun _ h k hk dd φ l _ _ he _ hφ hl _ =>
      h k hk dd φ l he hφ hl)
    (fun l m => (hfs l m).subset fun s hs =>
      ⟨hs.1, hdiv_letter_ne ξ τ_slice s.2.1 hs.2.1, hs.2.2⟩)
    (fun _ _ d m => (hls d m).imp fun _ h k hk dd φ l _ _ he _ hφ hl _ =>
      h k hk dd φ l he (hdiv_letter_ne ξ τ_slice φ hφ) hl)
    (fun l m => (hft l m).subset fun s hs =>
      ⟨hs.1, hdiv_letter_ne ξ τ_target s.2.1 hs.2.1, hs.2.2⟩)
    τ_slice_RW τ_target_RW hτ_slice_RW hτ_target_RW hσ_τ M hm.1 MD_slice MD_target hms.1 hmt.1

private theorem comparison_branch_input_coeff {G K I H : Type} [AddCommGroup G] [Semiring H]
    [Module ℂ H] {n : ℕ} (Wdeg : AddSubmonoid G) (eW : Wdeg →+ ℝ) (p : K → ZMod 2)
    (e : I ≃ Fin n) (c : Module.Basis (Fin n) ℂ H) (r : H → I → ℂ)
    (hc : ∀ x i, c.repr x (e i) = r x i) (q : I → ℕ)
    (sgn : (K →₀ ℕ) → ℕ → ℂ) (row : I → K) :
    let RW := 𝒮(p,eW,A∞)
    let coef (x : RW) d m k z := (((x.coeff d).coeff m).coeff k).coeff z
    ∀ (U : Matrix K K RW) (B : K → Wdeg → (K →₀ ℕ) → ℤ → Polynomial H)
      (_ : ∀ i j d m k z, coef (U (row i) j) d m k z =
        if 0 ≤ z then sgn m (q i) * r ((B j d m k).coeff z.toNat) i else 0),
    let v (j : K) (l : G × ℤ) (m : K →₀ ℕ) :=
      if h : l.1 ∈ Wdeg then B j ⟨l.1,h⟩ m l.2 else 0
    ∀ α j d m k z, coef (U (row (e.symm α)) j) d m k z =
      if 0 ≤ z ∧ TauCeti.OddSquarefree p m then
        sgn m (q (e.symm α)) * c.repr ((v j (d.val,k) m).coeff z.toNat) α else 0 := by
  intro RW coef U B h v α j d m k z
  by_cases hs : TauCeti.OddSquarefree p m
  · rw [h]
    have h' := hc ((B j d m k).coeff z.toNat) (e.symm α)
    rw [Equiv.apply_symm_apply] at h'
    simp only [v, dite_eq_left d.property, hs, and_true, h']
  · rw [ite_eq_right (fun h => hs h.2)]
    dsimp only [coef]
    rw [TauCeti.SuperMvPowerSeries.coeff_eq_zero_of_not_oddSquarefree _ hs, HahnSeries.coeff_zero,
      AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]

private theorem comparison_branch_reindex {I H : Type} [Semiring H] [Module ℂ H] {n : ℕ}
    (e : I ≃ Fin n) (c : Module.Basis (Fin n) ℂ H) (r : H → I → ℂ)
    (hc : ∀ x i, c.repr x (e i) = r x i) (k : Fin n) {P : Prop} [Decidable P]
    {a : ℂ} {x : H} (h : a = if P then r x (e.symm k) else 0) :
    a = if P then c.repr x k else 0 := by
  have h' := hc x (e.symm k)
  rw [Equiv.apply_symm_apply] at h'
  rw [h, h']

@[blueprint "HodgeAtoms.comparison_divisor_branch_action"]
theorem comparison_divisor_branch_action
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ampleX : AmpleRealDivisorClass X.scheme)
    (ampleW : AmpleRealDivisorClass C[X.over,I].blowUp)
    (h : DegenerationHyperplaneClasses g)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (Hℂ (TopCat.of (ComplexPoint X.over)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q))
    (hUnitX : ∃ i, bX 0 i = unitClass (TopCat.of (ComplexPoint X.over)))
    (hUnitZ : ∃ i, bZ 0 i = unitClass (TopCat.of (ComplexPoint Z[X.over,I])))
    {N : ℕ} (frame : MasterEquivariantFrame X I g N)
    (P : MasterFourierParameterSpace X I r hr codimension g
      (fun (a : Fin N ×ₗ ℕ) => 2 - (frame.degree a.1 : ℤ) - 2 * (a.2 : ℤ)))
    (one : Fin N) (hOne : frame.basis one = 1)
    (hP : GeometricFourierUnitFactorization X I r hr codimension g N frame.basis one frame.degree P)
    [Fintype (Idx(ιX,ιZ,r))] [LinearOrder (Idx(ιX,ιZ,r))]
    [Fintype (Σ q, ιX q)] [Fintype (Σ q, ιZ q)]
    (bXt : Module.Basis (Idx(ιX,ιZ,r)) ℂ (OrdinaryCohomologyRing
      (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ)) :
    let K := Idx(ιX,ιZ,r)
    let IX := Σ d, ιX d
    let IZ := Σ d, ιZ d
    let p : K → ZMod 2 := Sum.elim (fun i => i.1) (fun i => i.1)
    let deg : K → ℤ := Sum.elim (fun i => i.1) (fun i => i.1)
    let uX := hUnitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm
    let uZ := hUnitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let cn := masterCenterNormalData X I r hr codimension
    let maps := finiteSliceNormalizedSeries X I r hr codimension g h bX bZ uX uZ N
      frame.basis one frame.degree hOne frame.homogeneous P hP bXt ampleW
    let target := Sum.elim maps.2.1 (fun i : Σ d, Fin (r - 1) × ιZ d =>
      maps.2.2 i.2.1 ⟨i.1, i.2.2⟩)
    let Wdeg := (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1
    let eW := masterEffectiveEnergy X.over I r hr codimension g
      (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g) ampleW
    let stride : ℕ := if Even r then 1 else 2
    let ex := masterFourierNovikovExponents X I r hr codimension g
    let S₀W := 𝒮(p,eW,LaurentSeries ℂ)
    let RW := 𝒮(p,eW,LaurentSeries (LaurentPolynomial ℂ))
    let coefW (a : RW) d m k z := (((a.coeff d).coeff m).coeff k).coeff z
    let sgn (m : K →₀ ℕ) (i : ℕ) : ℂ := (-1) ^ (TauCeti.oddDegree p m * i)
    let L := (N₁[X.over] × (Fin 3 → ℤ)) × ℤ
    let HX := OrdinaryCohomologyRing (ComplexPoint X.over) ℂ
    let HY := OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ
    let HZ := OrdinaryCohomologyRing (ComplexPoint cn.1.over) ℂ
    let φX (i : IX) : HX := DirectSum.of _ i.1 (bX i.1 i.2)
    let φZ (i : IZ) : HZ := ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
      (DirectSum.of _ i.1 (bZ i.1 i.2))
    (∀ i, bXt i = finiteSliceKirwanClasses X I r hr codimension g h bX bZ uX uZ i) →
    ∀ A B C, ∀ (Aθ Φθ ΨW : Matrix K K RW) (Tθ Vθ : K → S₀W),
    IritaniFiniteSliceComparisonColumns X I r hr codimension g ampleW h bX bZ hUnitX hUnitZ frame P A B C →
    (∀ i d m k, (((Tθ i).coeff d).coeff m).coeff k =
      if (stride : ℤ) ∣ k then (((maps.1 i).coeff d).coeff m).coeff (k / stride) else 0) →
    IsAdmissibleCoordinateInverse p eW Tθ Vθ →
    (∀ i j d m k z, coefW (Aθ i j) d m k z =
      if 0 ≤ z then sgn m (Sum.elim (fun a => a.1) (fun a => a.1) i) *
        bXt.repr ((A j d m k).coeff z.toNat) i else 0) →
    (∀ (i : IX) j d m k z, coefW (Φθ (.inl i) j) d m k z =
      if 0 ≤ z then sgn m i.1 *
        (bX i.1).repr (((B j d m k).coeff z.toNat) i.1) i.2 else 0) →
    (∀ (l : Fin (r - 1)) (i : IZ) j d m k z, coefW (Φθ (.inr ⟨i.1,l,i.2⟩) j) d m k z =
      if 0 ≤ z then sgn m i.1 *
        (bZ i.1).repr ((ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)
          ((C l j d m k).coeff z.toNat)) i.1) i.2 else 0) →
    IsUnit Aθ →
    (∀ i j, IsLoopBulkSubstitution p eW Vθ ((Φθ * Ring.inverse Aθ) i j) (ΨW i j)) →
    letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
    letI : IsLocallyNoetherian X.over.left := inferInstanceAs (IsLocallyNoetherian X.scheme)
    letI : IsProjective X.over.hom := X.projective
    letI : LocallyOfFiniteType (X.over.left ↘ Spec (CommRingCat.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType X.structureMap)
    letI : SecondCountableTopology (ComplexPoint X.over) := ComplexPoint.secondCountableTopology X.over
    let chow := (cycleClass (X := X.over.left) (k := 1)).comp
      (AddSubgroup.inclusion (show oneCycleGroup X.over.left ≤ cyclesOfDimension X.over.left 1 from
        fun _ hZ => mem_cyclesOfDimension_iff.mpr
          (fun x hx => mem_pointsOfDimension.mpr ⟨1, hZ x hx, rfl⟩)))
    let rationalize := (TensorProduct.mk ℤ ℚ _ 1).toAddMonoidHom
    let cl := (projectiveCycleClass X.over 1).toAddMonoidHom.comp (rationalize.comp chow)
    let mk := QuotientAddGroup.mk' (⨅ L, (oneCyclePairing X.over.hom L).ker)
    ∀ V U UW : K → S₀W, IsAdmissibleCoordinateInverse p eW maps.1 V →
    (∀ i, NovikovSuperSubstitution p eW V (target i) (U i)) →
    (∀ i d m k, (((UW i).coeff d).coeff m).coeff k =
      if (stride : ℤ) ∣ k then (((U i).coeff d).coeff m).coeff (k / stride) else 0) →
    -- the points, with the constant divisor of a branch moved into the character
    let point (i : K) (l : L) (m : K →₀ ℕ) : ℂ :=
      if hl : l.1 ∈ Wdeg then (((UW i).coeff ⟨l.1, hl⟩).coeff m).coeff l.2 else 0
    let τY (l : L) (m : K →₀ ℕ) : HY := if l = 0 then ∑ a, if m = Finsupp.single a 1 then bXt a else 0 else 0
    let τX (l : L) (m : K →₀ ℕ) : HX := ∑ i, point (.inl i) l m • φX i
    let τZ (j : Fin (r - 1)) (l : L) (m : K →₀ ℕ) : HZ :=
      ∑ i : IZ, point (.inr ⟨i.1, j, i.2⟩) l m • φZ i +
        (if l = (0, -(stride : ℤ)) ∧ m = 0 then (((r - 1 : ℕ) : ℂ) * lambdaPhase r j.val) • 1 else 0) -
        (if l = 0 ∧ m = 0 then ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
          (masterCenterBranchShift X I r hr codimension j) else 0)
    -- the comparison in families: the bulk monomial is to the left of the class
    let entry (i j : K) (q : ℕ) (l : L) (m : K →₀ ℕ) (n : ℕ) : ℂ :=
      if hl : l.1 ∈ Wdeg then sgn m q * coefW (ΨW i j) ⟨l.1, hl⟩ m l.2 n else 0
    ∀ (vX : K → L → (K →₀ ℕ) → Polynomial HX) (vZ : Fin (r - 1) → K → L → (K →₀ ℕ) → Polynomial HZ),
    (∀ j l m n, (vX j l m).coeff n = ∑ i : IX, entry (.inl i) j i.1 l m n • φX i) →
    (∀ t j l m n, (vZ t j l m).coeff n = ∑ i : IZ, entry (.inr ⟨i.1, t, i.2⟩) j i.1 l m n • φZ i) →
    let sign (u m : K →₀ ℕ) : ℤ := if u ≤ m ∧ ∀ i, Odd (deg i) → m i ≤ 1 then
      bulkKoszulSign deg (u.toMultiset.sort ++ (m - u).toMultiset.sort).get else 0
    let imageX (w : L → (K →₀ ℕ) → Polynomial HY) (l : L) (m : K →₀ ℕ) : Polynomial HX :=
      ∑ᶠ s : L × (K →₀ ℕ), sign s.2 m •
        ∑ i, bXt.repr ((w s.1 s.2).coeff 0) i • vX i (l - s.1) (m - s.2)
    let imageZ (t : Fin (r - 1)) (w : L → (K →₀ ℕ) → Polynomial HY) (l : L) (m : K →₀ ℕ) : Polynomial HZ :=
      ∑ᶠ s : L × (K →₀ ℕ), sign s.2 m •
        ∑ i, bXt.repr ((w s.1 s.2).coeff 0) i • vZ t i (l - s.1) (m - s.2)
    let unitColumn (j : K) (l : L) (m : K →₀ ℕ) : Polynomial HY :=
      if l = 0 ∧ m = 0 then Polynomial.C (bXt j) else 0
    let exY (d : effectiveNumericalCurveClasses Xt.structureMap) : L :=
      (((ex.2.1 d).1, 0), (stride : ℤ) * ((r : ℤ) - 1) * (ex.2.1 d).2 2)
    let exX (d : effectiveNumericalCurveClasses X.structureMap) : L := ((d.val, 0), 0)
    let exZ (d : effectiveNumericalCurveClasses cn.1.structureMap) : L :=
      (((ex.2.2 d).1.1, 0), (stride : ℤ) * (ex.2.2 d).2)
    let chZ (t : Fin (r - 1)) (d : effectiveNumericalCurveClasses cn.1.structureMap) : ℂ :=
      Complex.exp (hScalar r t.val * ((ex.2.2 d).2 : ℂ));
    let sRam : ℤ := (ramificationIndex (r : ℤ) (by exact_mod_cast hr) : ℤ)
    let aExp : N₁[X.over] × (Fin 3 → ℤ) := (0, ![0, -1, 1])
    let τY_slice (l : L) (m : K →₀ ℕ) : HY :=
      if l.1 ∈ Wdeg ∧ sRam ∣ l.2 then
        finiteSliceBlowupMap X I r hr codimension g h bX bZ uX uZ N frame.basis frame.degree P
          inferInstance inferInstance (l.1 + (l.2 / sRam) • aExp) m
      else 0
    let τX_slice (l : L) (m : K →₀ ℕ) : HX :=
      if l.1 ∈ Wdeg ∧ sRam ∣ l.2 then
        finiteSliceBaseMap X I r hr codimension g h bX bZ uX uZ N frame.basis frame.degree P
          inferInstance inferInstance (l.1 + (l.2 / sRam) • aExp) m
      else 0
    let τZ_slice (j : Fin (r - 1)) (l : L) (m : K →₀ ℕ) : HZ :=
      if l.1 ∈ Wdeg ∧ (stride : ℤ) ∣ l.2 then
        letI : IsIntegral X.over.left := X.isIntegral
        letI : Smooth X.over.hom := X.smooth
        letI : ModObj (Torus).X W[X.over,I] := g.action
        letI : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
          CategoryTheory.Hom.mulAction (𝟙_ (Over S))
        letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
          MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
        letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
        letI : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ) :=
          Module.compHom _ (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W[X.over,I]) ℂ)).toRingHom
        finiteSliceRestrictionCoefficient p
          (finiteSliceMasterCoordinates X I r hr codimension g h bX bZ uX uZ N frame.basis)
          ((P.center j).primary (l.1, l.2 / (stride : ℤ))) m
      else 0
    let vY₀ (j : K) (l : L) (m : K →₀ ℕ) : Polynomial HY :=
      if hl : l.1 ∈ Wdeg then A j ⟨l.1, hl⟩ m l.2 else 0
    let vX₀ (j : K) (l : L) (m : K →₀ ℕ) : Polynomial HX :=
      if hl : l.1 ∈ Wdeg then B j ⟨l.1, hl⟩ m l.2 else 0
    let vZ₀ (t : Fin (r - 1)) (j : K) (l : L) (m : K →₀ ℕ) : Polynomial HZ :=
      if hl : l.1 ∈ Wdeg then C t j ⟨l.1, hl⟩ m l.2 else 0
    ∀ (D : K → RW →ₗ[A∞] RW),
    (∀ a x d, (D a x).coeff d = if p a = 1 then
      TauCeti.SuperMvPowerSeries.twist p (AlgHom.id A∞ A∞)
        (TauCeti.SuperMvPowerSeries.pderiv p (AlgHom.id A∞ A∞) a (x.coeff d))
      else TauCeti.SuperMvPowerSeries.pderiv p (AlgHom.id A∞ A∞) a (x.coeff d)) →
    let der (a : K) (M : Matrix K K RW) : Matrix K K RW :=
      fun i j => (if p a = 1 ∧ p i = 1 then (-1 : ℤˣ) else 1) •
        ((HahnSeries.single (0 : ℤ) (LaurentPolynomial.T 1) : A∞) • D a (M i j))
    let read (M : Matrix K K RW) (i j : K) (q : ℕ) (l : L) (m : K →₀ ℕ) (n : ℕ) : ℂ :=
      if hl : l.1 ∈ Wdeg then sgn m q * coefW (M i j) ⟨l.1, hl⟩ m l.2 n else 0
    let readX (M : Matrix K K RW) j l m n : HX :=
      ∑ i : IX, read M (.inl i) j i.1 l m n • φX i
    let readZ (M : Matrix K K RW) t j l m n : HZ :=
      ∑ i : IZ, read M (.inr ⟨i.1,t,i.2⟩) j i.1 l m n • φZ i
    ∀ σ : RW →+* RW, (∀ f, IsLoopBulkSubstitution p eW Vθ f (σ f)) →
    (∀ i, ((Vθ i).coeff 0).coeff 0 = 0) →
    (∀ i d m, ((Vθ i).coeff d).coeff m ≠ 0 → (TauCeti.oddDegree p m : ZMod 2) = p i) →
    ∀ (τX_slice_RW τX_RW : IX → RW) (τZ_slice_RW τZ_RW : Fin (r - 1) → IZ → RW),
      (∀ i d m k z, coefW (τX_slice_RW i) d m k z =
          if z = 0 ∧ TauCeti.OddSquarefree p m then (bX i.1).repr ((τX_slice (d.val, k) m) i.1) i.2 else 0) →
      (∀ i d m k z, coefW (τX_RW i) d m k z =
          if z = 0 ∧ TauCeti.OddSquarefree p m then (bX i.1).repr ((τX (d.val, k) m) i.1) i.2 else 0) →
      (∀ i, σ (τX_slice_RW i) = τX_RW i) →
      (∀ t i d m k z, coefW (τZ_slice_RW t i) d m k z =
          if z = 0 ∧ TauCeti.OddSquarefree p m then
            (bZ i.1).repr ((ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)
              (τZ_slice t (d.val, k) m)) i.1) i.2 else 0) →
      (∀ t i d m k z, coefW (τZ_RW t i) d m k z =
          if z = 0 ∧ TauCeti.OddSquarefree p m then
            (bZ i.1).repr ((ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)
              (τZ t (d.val, k) m)) i.1) i.2 else 0) →
      (∀ t i, σ (τZ_slice_RW t i) = τZ_RW t i) →
    ∃ (nX nZ : ℕ) (cX : Module.Basis (Fin nX) ℂ HX) (cZ : Module.Basis (Fin nZ) ℂ HZ)
      (dX : Fin nX → ℕ) (dZ : Fin nZ → ℕ)
      (BX : HX ≃ₗ[ℂ] Module.Dual ℂ HX) (BZ : HZ ≃ₗ[ℂ] Module.Dual ℂ HZ)
      (corX : effectiveNumericalCurveClasses X.structureMap → ℕ → List HX → Module.Dual ℂ HX)
      (corZ : effectiveNumericalCurveClasses cn.1.structureMap → ℕ → List HZ → Module.Dual ℂ HZ),
      (∀ i, ∃ x, cX i = DirectSum.of _ (dX i) x) ∧ (∀ i, ∃ x, cZ i = DirectSum.of _ (dZ i) x) ∧
      OrdinaryFundamentalSolutionInputs X BX corX ∧ OrdinaryFundamentalSolutionInputs cn.1 BZ corZ ∧
    ∃ M : K → Matrix K K RW,
    (∀ a (i : IX) j d u k z, coefW ((der a Φθ + M a * Φθ) (.inl i) j) d u k z =
      if 0 ≤ z then sgn u i.1 *
        (bX i.1).repr (((bulkVPrime X deg exX (fun _ => 1) cX dX BX corX τX_slice
          (vX₀ j) a (d.val,k) u).coeff z.toNat) i.1) i.2 else 0) ∧
    (∀ a (t : Fin (r - 1)) (i : IZ) j d u k z, coefW ((der a Φθ + M a * Φθ) (.inr ⟨i.1,t,i.2⟩) j) d u k z =
      if 0 ≤ z then sgn u i.1 *
        (bZ i.1).repr ((ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)
          ((bulkVPrime cn.1 deg exZ (chZ t) cZ dZ BZ corZ (τZ_slice t)
            (vZ₀ t j) a (d.val,k) u).coeff z.toNat)) i.1) i.2 else 0) ∧
    ∀ (ξ : Hℂ (TopCat.of (ComplexPoint X.over)) 2) (χ : N₁[X.over] →+ ℂ),
    (∀ β, χ (mk β) = mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint X.over)) 2 ξ (cl β)) →
    ∀ wt : L →+ ℂ, (∀ l, wt ((l, 0), 0) = χ l) → (∀ k, wt (0, k) = 0) →
      (∀ k, wt ((0, Pi.single 2 k), 0) = 0) →
    let ξX : HX := DirectSum.of _ 2 ξ
    let ξY : HY := ordinaryCohomologyPullback ℂ (Point.continuousMap
      (Over.homMk I.blowUpπ rfl : Xt.over ⟶ X.over)) ξX
    let ξZ : HZ := ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
      (ordinaryCohomologyPullback ℂ (Point.continuousMap
        (Over.homMk I.subschemeι rfl : Z[X.over,I] ⟶ X.over)) ξX)
    ∀ curveWt : Wdeg →+ ℂ, (∀ d, curveWt d = wt (d.val,0)) →
    let coeffEmb : ℂ →+* A∞ :=
      (HahnSeries.C : LaurentPolynomial ℂ →+* A∞).comp (LaurentPolynomial.C : ℂ →+* LaurentPolynomial ℂ)
    let DcurveWt := eulerWeightOp p eW coeffEmb (curveWt.comp (AddMonoidHom.fst _ (K →₀ ℕ)))
    let E (M : Matrix K K RW) : Matrix K K RW :=
      fun i j => (HahnSeries.single (0 : ℤ) (LaurentPolynomial.T 1) : A∞) • DcurveWt (M i j)
    ∃ MD : Matrix K K RW,
    (∀ (i : IX) j d u k z, coefW ((E Φθ + MD * Φθ) (.inl i) j) d u k z =
      if 0 ≤ z then sgn u i.1 *
        (bX i.1).repr (((divisorVPrime X deg exX (fun _ => 1) cX dX BX corX wt ξX τX_slice
          (vX₀ j) (d.val,k) u).coeff z.toNat) i.1) i.2 else 0) ∧
    (∀ (t : Fin (r - 1)) (i : IZ) j d u k z, coefW ((E Φθ + MD * Φθ) (.inr ⟨i.1,t,i.2⟩) j) d u k z =
      if 0 ≤ z then sgn u i.1 *
        (bZ i.1).repr ((ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)
          ((divisorVPrime cn.1 deg exZ (chZ t) cZ dZ BZ corZ wt ξZ (τZ_slice t)
            (vZ₀ t j) (d.val,k) u).coeff z.toNat)) i.1) i.2 else 0) ∧
    ∀ W : K → RW, (∀ i d m, ((W i).coeff d).coeff m =
      HahnSeries.mapRingHom (LaurentPolynomial.C : ℂ →+* LaurentPolynomial ℂ)
        (((Vθ i).coeff d).coeff m)) →
    (∀ i j d m, ((ΨW i j).coeff d).coeff m ≠ 0 →
      (TauCeti.oddDegree p m : ZMod 2) = p i + p j) →
    let J (a : K) : Matrix K K RW := Matrix.diagonal fun i =>
      (if p a = 1 ∧ p i = 1 then (-1 : ℤˣ) else 1) • DcurveWt (W a)
    ∀ j l m n,
      let R := E ΨW + (MD.map σ + ∑ b, J b * (M b).map σ) * ΨW
      (divisorVPrime X deg exX (fun _ => 1) cX dX BX corX wt ξX τX (vX j) l m).coeff n =
        readX R j l m n ∧
      ∀ t, (divisorVPrime cn.1 deg exZ (chZ t) cZ dZ BZ corZ wt ξZ (τZ t) (vZ t j) l m).coeff n =
        readZ R t j l m n := by
  intro K IX IZ p deg uX uZ Xt cn maps target Wdeg eW stride ex S₀W RW coefW sgn L HX HY HZ φX φZ
    hXt A B C Aθ Φθ ΨW Tθ Vθ hcols hTθ hAdmθ hAθ hΦinl hΦinr hIsUnit hSubLoop
    chow rationalize cl mk V0 U0 UW0 hAdm0 hNsub hUW point τY τX τZ entry
    vX vZ hvX hvZ sign imageX imageZ unitColumn exY exX exZ chZ sRam aExp
    τY_slice τX_slice τZ_slice vY₀ vX₀ vZ₀ D_L hDL der read readX readZ
    σ hσ hVθ0 hVθpar τX_slice_RW τX_RW τZ_slice_RW τZ_RW
    hτX_slice_RW hτX_RW hσX hτZ_slice_RW hτZ_RW hσZ
  classical
  let : Fintype K := inferInstanceAs (Fintype (Idx(ιX, ιZ, r)))
  let : LinearOrder K := inferInstanceAs (LinearOrder (Idx(ιX, ιZ, r)))
  let : Fintype IX := inferInstanceAs (Fintype (Σ q, ιX q))
  let : Fintype IZ := inferInstanceAs (Fintype (Σ q, ιZ q))
  let : Ring RW := inferInstanceAs (Ring (𝒮(p, eW, LaurentSeries (LaurentPolynomial ℂ))))
  have hen := masterEffectiveEnergy_pos_and_finite X.over I r hr codimension
    ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g ampleW
  have hp_iff : ∀ i : K, Odd (deg i) ↔ p i = 1 := fun i => by
    cases i with
    | inl a =>
      change Odd (a.1 : ℤ) ↔ (a.1 : ZMod 2) = 1
      rw [Int.odd_natCast, ZMod.natCast_eq_one_iff_odd]
    | inr a =>
      change Odd (a.1 : ℤ) ↔ (a.1 : ZMod 2) = 1
      rw [Int.odd_natCast, ZMod.natCast_eq_one_iff_odd]
  have hsgn_sq : ∀ (m : K →₀ ℕ) (q : ℕ), sgn m q * sgn m q = 1 := fun m q => by
    dsimp only [sgn]; rw [← pow_add, ← two_mul, pow_mul]; norm_num
  -- 1. Homogeneous `Fin`-indexed bases `cX`, `cZ` and `OrdinaryFundamentalSolutionInputs`
  let nX : ℕ := Fintype.card IX
  let nZ : ℕ := Fintype.card IZ
  let eX : IX ≃ Fin nX := Fintype.equivFin IX
  let eZ : IZ ≃ Fin nZ := Fintype.equivFin IZ
  refine (exists_directSum_basis bX).elim fun BX0 hBX0pair => ?_
  have hBX0 := hBX0pair.1
  have hBX0_repr := hBX0pair.2
  refine (exists_center_basis X I r hr codimension bZ).elim fun BZ0 hBZ0pair => ?_
  have hBZ0 := hBZ0pair.1
  have hBZ0_repr := hBZ0pair.2
  let cX : Module.Basis (Fin nX) ℂ HX := BX0.reindex eX
  let cZ : Module.Basis (Fin nZ) ℂ HZ := BZ0.reindex eZ
  let dX : Fin nX → ℕ := fun k => (eX.symm k).1
  let dZ : Fin nZ → ℕ := fun k => (eZ.symm k).1
  have hcX_apply : ∀ i : IX, cX (eX i) = φX i := fun i => by
    dsimp only [cX, φX]; rw [Module.Basis.reindex_apply, Equiv.symm_apply_apply, hBX0]
  have hcZ_apply : ∀ i : IZ, cZ (eZ i) = φZ i := fun i => by
    dsimp only [cZ, φZ]; rw [Module.Basis.reindex_apply, Equiv.symm_apply_apply, hBZ0]
  have hcX_repr : ∀ (x : HX) (i : IX), cX.repr x (eX i) = (bX i.1).repr (x i.1) i.2 := fun x i => by
    dsimp only [cX]
    have h2 : (BX0.reindex eX).repr x (eX i) = BX0.repr x i := by
      rw [Module.Basis.repr_reindex_apply, Equiv.symm_apply_apply]
    exact h2.trans (hBX0_repr x i)
  have hcZ_repr : ∀ (x : HZ) (i : IZ), cZ.repr x (eZ i) =
      (bZ i.1).repr ((ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv) x) i.1) i.2 := fun x i => by
    dsimp only [cZ]
    have h2 : (BZ0.reindex eZ).repr x (eZ i) = BZ0.repr x i := by
      rw [Module.Basis.repr_reindex_apply, Equiv.symm_apply_apply]
    exact h2.trans (hBZ0_repr x i)
  have hcX_hom : ∀ k : Fin nX, ∃ x, cX k = DirectSum.of _ (dX k) x := fun k => by
    refine ⟨bX (eX.symm k).1 (eX.symm k).2, ?_⟩
    dsimp only [cX, dX]; rw [Module.Basis.reindex_apply, hBX0]
  have hcZ_hom : ∀ k : Fin nZ, ∃ x, cZ k = DirectSum.of _ (dZ k) x := fun k => by
    dsimp only [cZ, dZ]; rw [Module.Basis.reindex_apply, hBZ0]
    rw [masterBorelSupportGysin_ordinaryCohomologyPullback_of]
    exact ⟨_, rfl⟩
  refine (exists_homogeneous_basis_inputs X).elim fun _ h1 => ?_
  refine h1.elim fun _ h2 => ?_
  refine h2.elim fun _ h3 => ?_
  refine h3.elim fun _ h4 => ?_
  refine h4.elim fun BX h5 => ?_
  refine h5.elim fun corX hInX => ?_
  refine (exists_homogeneous_basis_inputs cn.1).elim fun _ h1 => ?_
  refine h1.elim fun _ h2 => ?_
  refine h2.elim fun _ h3 => ?_
  refine h3.elim fun _ h4 => ?_
  refine h4.elim fun BZ h5 => ?_
  refine h5.elim fun corZ hInZ => ?_
  -- 2. All finiteness, support, parity, and Laurent lower bounds from `slice_finiteness_x` & `slice_finiteness_z`
  have hsX :=
    divisorBranch_slice_finiteness_X X I r hr codimension g ampleX ampleW h bX bZ hUnitX hUnitZ
      frame P one hOne hP bXt hXt A B C Aθ Φθ ΨW Tθ Vθ hcols hTθ hAdmθ hAθ hΦinl hΦinr
      hIsUnit hSubLoop V0 U0 UW0 hAdm0 hNsub hUW vX vZ hvX hvZ
  have hexX_mem := hsX.1
  have hτX_slice_supp := hsX.2.1
  have hτX_supp := hsX.2.2.1
  have hτX_slice_par := hsX.2.2.2.1
  have hτX_par := hsX.2.2.2.2.1
  have hfin_MX_slice := hsX.2.2.2.2.2.1
  have hlow_MX_slice := hsX.2.2.2.2.2.2.1
  have hfin_X_slice_v0_bulk := hsX.2.2.2.2.2.2.2.1
  have hfin_div_X_slice := hsX.2.2.2.2.2.2.2.2.1
  have hfin_div_X_target := hsX.2.2.2.2.2.2.2.2.2.1
  have hlow_div_X_slice := hsX.2.2.2.2.2.2.2.2.2.2.1
  have hlow_div_X_target := hsX.2.2.2.2.2.2.2.2.2.2.2.1
  have hfin_div_X_slice_v0 := hsX.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hfin_div_X_target_v := hsX.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hsZ :=
    divisorBranch_slice_finiteness_Z X I r hr codimension g ampleX ampleW h bX bZ hUnitX hUnitZ
      frame P one hOne hP bXt hXt A B C Aθ Φθ ΨW Tθ Vθ hcols hTθ hAdmθ hAθ hΦinl hΦinr
      hIsUnit hSubLoop V0 U0 UW0 hAdm0 hNsub hUW vX vZ hvX hvZ
  have hexZ_mem := hsZ.1
  have hτZ_slice_supp := hsZ.2.1
  have hτZ_supp := hsZ.2.2.1
  have hτZ_slice_par := hsZ.2.2.2.1
  have hτZ_par := hsZ.2.2.2.2.1
  have hfin_MZ_slice := hsZ.2.2.2.2.2.1
  have hlow_MZ_slice := hsZ.2.2.2.2.2.2.1
  have hfin_Z_slice_v0_bulk := hsZ.2.2.2.2.2.2.2.1
  have hfin_div_Z_slice := hsZ.2.2.2.2.2.2.2.2.1
  have hfin_div_Z_target := hsZ.2.2.2.2.2.2.2.2.2.1
  have hlow_div_Z_slice := hsZ.2.2.2.2.2.2.2.2.2.2.1
  have hlow_div_Z_target := hsZ.2.2.2.2.2.2.2.2.2.2.2.1
  have hfin_div_Z_slice_v0 := hsZ.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hfin_div_Z_target_v := hsZ.2.2.2.2.2.2.2.2.2.2.2.2.2
  -- 3. Nonnegativity of `ΨW` in `z` (`pos ΨW`)
  have ha0 := IritaniFiniteSliceComparisonColumns.blowupOrigin X I r hr codimension g ampleW h
    bX bZ hUnitX hUnitZ frame one hOne P A B C hcols
  have hinit := signedBlowup_isUnit (inst := inferInstanceAs (DecidableEq (Idx(ιX,ιZ,r))))
    p eW hen.1 hen.2 bXt (Sum.elim (fun i => i.1) (fun i => i.1))
    (fun j k => A j 0 0 k) (fun j k => by rw [hXt]; exact ha0 j k)
    Aθ (fun i j k z => hAθ i j 0 0 k z)
  have hpos_ΨW : ∀ i j d m k (z : ℤ), z < 0 → coefW (ΨW i j) d m k z = 0 := by
    intro i j d m k z hneg
    have key := loopComparison_nonneg p eW hen.1 hen.2 Vθ Aθ Φθ ΨW
    have hdec : (fun a b : K => LinearOrder.toDecidableEq a b) =
        (inferInstanceAs (DecidableEq (Idx(ιX,ιZ,r)))) := Subsingleton.elim _ _
    rw [hdec] at key
    refine key hIsUnit hinit.2 ?_ ?_ hSubLoop i j d m k z hneg
    · intro i j d m k z h; exact (hAθ i j d m k z).trans (ite_eq_right (not_le.mpr h))
    · rintro (i | ⟨q, l, i⟩) j d m k z h
      · exact (hΦinl i j d m k z).trans (ite_eq_right (not_le.mpr h))
      · exact (hΦinr l ⟨q, i⟩ j d m k z).trans (ite_eq_right (not_le.mpr h))
  -- 4. Block bulk matrices `MX`, `MZ` and block-diagonal `M`
  -- Helper: check `Φθ_X` and `Φθ_Z t` satisfy `hV_coef`
  let Φθ_X : Matrix (Fin nX) K RW := fun k j => Φθ (.inl (eX.symm k)) j
  let Φθ_Z (t : Fin (r - 1)) : Matrix (Fin nZ) K RW := fun k j => Φθ (.inr ⟨(eZ.symm k).1, t, (eZ.symm k).2⟩) j
  have hp_inl : ∀ i : IX, p (.inl i) = (i.1 : ZMod 2) := fun i => rfl
  have hp_inr : ∀ (t : Fin (r - 1)) (i : IZ), p (.inr ⟨i.1, t, i.2⟩) = (i.1 : ZMod 2) := fun t i => rfl
  have hdX : ∀ i : IX, dX (eX i) = i.1 := fun i => by
    dsimp only [dX]; exact congrArg Sigma.fst (Equiv.symm_apply_apply eX i)
  have hdZ : ∀ i : IZ, dZ (eZ i) = i.1 := fun i => by
    dsimp only [dZ]; exact congrArg Sigma.fst (Equiv.symm_apply_apply eZ i)
  have hΦX : ∀ (i : IX) (j : K), Φθ_X (eX i) j = Φθ (.inl i) j := fun i j => by
    dsimp only [Φθ_X]; rw [Equiv.symm_apply_apply]
  have hΦZ : ∀ (t : Fin (r - 1)) (i : IZ) (j : K),
      Φθ_Z t (eZ i) j = Φθ (.inr ⟨i.1, t, i.2⟩) j := fun t i j => by
    dsimp only [Φθ_Z]; rw [Equiv.symm_apply_apply]
  have hΦθ_X_coef := comparison_branch_input_coeff Wdeg eW p eX cX _ hcX_repr
    (fun i => i.1) sgn (fun i => .inl i) Φθ B hΦinl
  have hΦθ_Z_coef := fun t : Fin (r - 1) => comparison_branch_input_coeff Wdeg eW p eZ cZ _ hcZ_repr
    (fun i => i.1) sgn (fun i => .inr ⟨i.1,t,i.2⟩) Φθ (C t) (hΦinr t)
  let ΨW_X : Matrix (Fin nX) K RW := fun k j => ΨW (.inl (eX.symm k)) j
  let ΨW_Z (t : Fin (r - 1)) : Matrix (Fin nZ) K RW :=
    fun k j => ΨW (.inr ⟨(eZ.symm k).1, t, (eZ.symm k).2⟩) j
  have hΨX : ∀ (i : IX) (j : K), ΨW_X (eX i) j = ΨW (.inl i) j := fun i j => by
    dsimp only [ΨW_X]; rw [Equiv.symm_apply_apply]
  have hΨZ : ∀ (t : Fin (r - 1)) (i : IZ) (j : K),
      ΨW_Z t (eZ i) j = ΨW (.inr ⟨i.1, t, i.2⟩) j := fun t i j => by
    dsimp only [ΨW_Z]; rw [Equiv.symm_apply_apply]
  have hx := comparison_signed_column Wdeg eW p eX cX φX hcX_apply (fun i => i.1)
    sgn hsgn_sq (fun i => .inl i) ΨW hpos_ΨW vX hvX
  have hz := fun t : Fin (r - 1) => comparison_signed_column Wdeg eW p eZ cZ φZ hcZ_apply
    (fun i => i.1) sgn hsgn_sq (fun i => .inr ⟨i.1,t,i.2⟩) ΨW hpos_ΨW (vZ t) (hvZ t)
  have hvX_supp := hx.1
  have hvZ_supp := fun t => (hz t).1
  have hΨW_X_coef := hx.2
  have hΨW_Z_coef := fun t => (hz t).2
  refine (comparison_branch_divisor_pair X Wdeg eW hen.1 hen.2 p deg hp_iff exX (fun _ => 1)
    cX dX hcX_hom BX corX hInX Vθ hVθ0 hVθpar σ hσ D_L hDL τX_slice τX
    (fun k => τX_slice_RW (eX.symm k)) (fun k => τX_RW (eX.symm k))
    (fun k d m l z => comparison_branch_reindex eX cX _ hcX_repr k (hτX_slice_RW (eX.symm k) d m l z))
    (fun k d m l z => comparison_branch_reindex eX cX _ hcX_repr k (hτX_RW (eX.symm k) d m l z))
    (fun k => hσX (eX.symm k))
    vX₀ (fun j l m hl => by dsimp only [vX₀]; rw [dite_eq_right hl]) Φθ_X hΦθ_X_coef
    vX hvX_supp ΨW_X hΨW_X_coef hexX_mem hτX_slice_supp hτX_supp hτX_slice_par hτX_par
    hfin_MX_slice hlow_MX_slice hfin_X_slice_v0_bulk hfin_div_X_slice hfin_div_X_target
    hlow_div_X_slice hlow_div_X_target hfin_div_X_slice_v0 hfin_div_X_target_v
    eX (fun i => .inl i) (fun i => i.1) φX _ Φθ ΨW hcX_apply hcX_repr
    hdX hp_inl hΦX hΨX hsgn_sq).elim fun MX hxM => ?_
  refine (Classical.axiomOfChoice (fun t : Fin (r - 1) =>
    comparison_branch_divisor_pair cn.1 Wdeg eW hen.1 hen.2 p deg hp_iff exZ (chZ t)
      cZ dZ hcZ_hom BZ corZ hInZ Vθ hVθ0 hVθpar σ hσ D_L hDL (τZ_slice t) (τZ t)
      (fun k => τZ_slice_RW t (eZ.symm k)) (fun k => τZ_RW t (eZ.symm k))
      (fun k d m l z => comparison_branch_reindex eZ cZ _ hcZ_repr k (hτZ_slice_RW t (eZ.symm k) d m l z))
      (fun k d m l z => comparison_branch_reindex eZ cZ _ hcZ_repr k (hτZ_RW t (eZ.symm k) d m l z))
      (fun k => hσZ t (eZ.symm k))
      (vZ₀ t) (fun j l m hl => by dsimp only [vZ₀]; rw [dite_eq_right hl]) (Φθ_Z t) (hΦθ_Z_coef t)
      (vZ t) (hvZ_supp t) (ΨW_Z t) (hΨW_Z_coef t) hexZ_mem (hτZ_slice_supp t) (hτZ_supp t)
      (hτZ_slice_par t) (hτZ_par t) (hfin_MZ_slice t) (hlow_MZ_slice t) (hfin_Z_slice_v0_bulk t)
      (hfin_div_Z_slice t) (hfin_div_Z_target t) (hlow_div_Z_slice t) (hlow_div_Z_target t)
      (hfin_div_Z_slice_v0 t) (hfin_div_Z_target_v t)
      eZ (fun i => .inr ⟨i.1,t,i.2⟩) (fun i => i.1) φZ _ Φθ ΨW hcZ_apply hcZ_repr
      hdZ (hp_inr t) (hΦZ t) (hΨZ t) hsgn_sq)).elim fun MZ hzM => ?_
  have hbulkX := hxM.1
  have hbulkZ := fun t => (hzM t).1
  refine (@exists_comparison_block_mul_chain RW IX (inferInstance : Ring RW) ιZ r nX nZ
    (inferInstance : Fintype K) (inferInstance : DecidableEq K) eX eZ σ).elim fun blockMat blocks => ?_
  have hblock_mul_inl := blocks.1
  have hblock_mul_inr := blocks.2.1
  let M : K → Matrix K K RW := fun a => blockMat (MX a) (fun t => MZ t a)
  refine ⟨nX, nZ, cX, cZ, dX, dZ, BX, BZ, corX, corZ, hcX_hom, hcZ_hom, hInX, hInZ, M, ?_, ?_, ?_⟩
  · exact fun a => hbulkX a (M a) (hblock_mul_inl (MX a) (fun t => MZ t a) Φθ)
  · exact fun a t => hbulkZ t a (M a) (hblock_mul_inr (MX a) (fun t => MZ t a) Φθ t)
  · -- 6. Divisor action for arbitrary `ξ`, `χ`, `wt`, `curveWt`
    intro ξ χ hχ wt hwt_base hwt_k hwt_exc ξX ξY ξZ curveWt hcurveWt coeffEmb DcurveWt E
    have hwt_eq : ∀ (d : Wdeg) (k : ℤ), wt (d.val, k) = curveWt d := fun d k => by
      have hsplit : ((d.val, k) : L) = (d.val, 0) + (0, k) := by ext <;> simp
      rw [hsplit, map_add, hwt_k k, add_zero, ← hcurveWt d]
    have hξX_even : ∀ q : ℕ, ξX q ≠ 0 → Even q := by
      intro q hq
      have hq2 : q = 2 := by
        by_contra hne
        exact hq (DirectSum.of_eq_of_ne
          (β := fun n : ℕ => Hℂ (TopCat.of (ComplexPoint X.over)) n) 2 q ξ hne)
      rw [hq2]
      exact even_two
    have hξZ_even : ∀ q : ℕ, ξZ q ≠ 0 → Even q := by
      intro q hq
      dsimp only [ξZ, ξX] at hq
      rw [masterBorelSupportGysin_ordinaryCohomologyPullback_of,
        masterBorelSupportGysin_ordinaryCohomologyPullback_of] at hq
      have hq2 : q = 2 := by
        by_contra hne
        exact hq (DirectSum.of_eq_of_ne 2 q _ hne)
      rw [hq2]
      exact even_two
    refine (hxM.2 wt curveWt hwt_eq ξX hξX_even).elim fun MDX_slice hs => ?_
    refine hs.elim fun MDX_target hxD => ?_
    refine (Classical.axiomOfChoice fun t => (hzM t).2 wt curveWt hwt_eq ξZ hξZ_even).elim
      fun MDZ_slice hzs => ?_
    refine (Classical.axiomOfChoice hzs).elim fun MDZ_target hzD => ?_
    have hdivX_slice := hxD.1
    have hdivZ_slice := fun t => (hzD t).1
    have hdivX_target := hxD.2.1
    have hdivZ_target := fun t => (hzD t).2.1
    let MD : Matrix K K RW := blockMat MDX_slice MDZ_slice
    refine ⟨MD, ?_, ?_, ?_⟩
    · exact hdivX_slice MD (hblock_mul_inl MDX_slice MDZ_slice Φθ)
    · exact fun t => hdivZ_slice t MD (hblock_mul_inr MDX_slice MDZ_slice Φθ t)
    · -- Use the substituted connection on the target columns.
      intro W hW_coeff _hΨW_par J
      have hchainX := hxD.2.2 W hW_coeff
      have hchainZ := fun t => (hzD t).2.2 W hW_coeff
      have hMD_chain : MD.map σ + ∑ b : K, J b * (M b).map σ = blockMat MDX_target MDZ_target := by
        let cx := fun (a : K) (i : IX) =>
          (if p a = 1 ∧ (i.1 : ZMod 2) = 1 then (-1 : ℤˣ) else 1) • DcurveWt (W a)
        let cz := fun (a : K) (i : IZ) =>
          (if p a = 1 ∧ (i.1 : ZMod 2) = 1 then (-1 : ℤˣ) else 1) • DcurveWt (W a)
        have hJ : J = fun a => Matrix.diagonal
            (Sum.elim (cx a) (fun i => cz a ⟨i.1, i.2.2⟩)) := by
          funext a
          apply congrArg Matrix.diagonal
          funext i
          cases i <;> rfl
        rw [hJ]
        exact blocks.2.2 MDX_slice MDX_target MDZ_slice MDZ_target MX MZ cx cz hchainX hchainZ
      rw [hMD_chain]
      intro j l m n R
      exact ⟨hdivX_target _ (hblock_mul_inl MDX_target MDZ_target ΨW) j l m n,
        fun t => hdivZ_target t _ (hblock_mul_inr MDX_target MDZ_target ΨW t) j l m n⟩

end HodgeAtoms
