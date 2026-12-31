module

public import HodgeAtoms.Nodes.change.«649a0d19eadd9da193c153ff»
public import HodgeAtoms.Nodes.«def».iritani.divisor_shifted_fourier_solution_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_tangent_first_chern_degree
public import HodgeAtoms.Nodes.«def».iritani.master_center_chern_gaussian
public import HodgeAtoms.Nodes.«def».iritani.master_center_branch_transform
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.h_scalar
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_amplitude
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_phase
import HodgeAtoms.Nodes.«def».iritani.master_center_twisted_stationary_factors
import HodgeAtoms.Nodes.«def».iritani.master_center_twisted_stationary_factors.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading.api

public section
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice

open AlgebraicGeometry AlgebraicTopology CategoryTheory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj AlgebraicGeometry DirectSum BigOperators
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring

namespace HodgeAtoms

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
set_option quotPrecheck false
local notation "Master[" X "," I "]" => masterBlowup (SmoothProjectiveComplexVariety.over X) I
local notation "Center[" X "," I "," r "," hr "," hc "]" => (masterCenterNormalData X I r hr hc).1

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants

/-- The stationary factors of the twisted big J-function of the center, with their normalization, support,
degrees and value, in plain form. -/
theorem exists_masterCenterTwistedFactors
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧ ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    [IsProper ((Center[X,I,r,hr,codimension]).over.left ↘ Spec (.of ℂ))]
    [SmoothOfRelativeDimension (TopologicalSpace.dim (Center[X,I,r,hr,codimension]).over.left)
      ((Center[X,I,r,hr,codimension]).over.left ↘ Spec (.of ℂ))]
    {J : Type} [Fintype J] [LinearOrder J]
    (φ : Module.Basis J ℂ (⨁ n : ℕ, Singular.Cohomology ℂ
      (TopCat.of (ComplexPoint (Center[X,I,r,hr,codimension]).over)) n))
    (degree : J → ℕ) (hφ : ∀ i, ∃ a, φ i = DirectSum.of _ (degree i) a) (j : Fin (r - 1)) :
    let Z := Center[X,I,r,hr,codimension]
    let D := effectiveNumericalCurveClasses Z.structureMap
    let H := OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ
    let B := J ×ₗ (ℕ ×ₗ ℤ)
    let h : H := masterCenterBranchShift X I r hr codimension j
    let scalar : ℂ := Complex.ofReal (qAmplitude r) * qPhase r j.val
    let c1 (d : D) : ℤ := numericalTangentFirstChernDegree (k := ℂ) (X := Z.over.left)
      (TopologicalSpace.dim Z.over.left) d
    let rd (d : D) : ℤ := ((masterFourierNovikovExponents X I r hr codimension g).2.2 d).2
    let wB (b : B) : ℤ := 2 - (degree (ofLex b).1 : ℤ) - 2 * ((ofLex (ofLex b).2).1 : ℤ)
    letI : Module ℚ (LaurentPolynomial H) := Module.compHom _ (algebraMap ℚ ℂ)
    ∃ (input : D → (B →₀ ℕ) → LaurentSeries (LaurentPolynomial H))
      (τ : D × ℤ → (B →₀ ℕ) → H) (v : D × ℤ → (B →₀ ℕ) → Polynomial H),
      (∀ d m k p, ((input d m).coeff (-k)).coeff p =
        (masterCenterTwistedBigJ X I r hr codimension g φ degree hφ d m (p + 1)).coeff k) ∧
      v 0 0 = Polynomial.C (scalar • (1 : H)) ∧
      (∀ x m, x.2 < 0 ∨ (∃ b, Odd (degree (ofLex b).1 : ℤ) ∧ 1 < m b) → τ x m = 0 ∧ v x m = 0) ∧
      (∀ x m (n : ℕ), (n : ℤ) + (2 * c1 x.1 - 2 * x.2 +
        m.sum fun b n => (n : ℤ) * wB b) ≠ 2 → (τ x m) n = 0) ∧
      (∀ x m (k n : ℕ), (n : ℤ) + 2 * (k : ℤ) + (2 * c1 x.1 - 2 * x.2 +
        m.sum fun b n => (n : ℤ) * wB b) ≠ 0 → ((v x m).coeff k) n = 0) ∧
      DivisorShiftedFourierSolutionValue Z (fun b : B => (degree (ofLex b).1 : ℤ))
        (fun d => (d, (0 : ℤ))) h (fun d => hScalar r j.val * (rd d : ℂ)) τ v
        (fun x m p => (scalar • (IsNilpotent.exp
          (LaurentPolynomial.C h * LaurentPolynomial.T (-1)) *
            (masterCenterChernGaussian X I r hr codimension j (input x.1 m)).coeff
              (x.2 + (rd x.1 - m.sum fun b n => (n : ℤ) * (ofLex (ofLex b).2).2)))).coeff p) := by
  intro Z D H B h scalar c1 rd wB
  have hs := masterCenterTwistedStationaryFactors_spec X I r hr codimension g φ degree hφ j
  rw [MasterCenterTwistedStationaryFactorization_eq] at hs
  obtain ⟨-, hv0, hsupp, hτ, hv, -, -, input, hinput, hval⟩ := hs
  have hc1 : ∀ d : D, letI := smoothOfRelativeDimension_dim Z
      HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actualNovikovGrading
        Z.over (TopologicalSpace.dim Z.over.left) d = 2 * c1 d := fun d => by
    letI := smoothOfRelativeDimension_dim Z
    exact actualNovikovGrading_eq_two_mul_numericalTangentFirstChernDegree Z.over _ d
  refine ⟨input, _, _, hinput, hv0, hsupp, fun x m n hn => hτ x m n ?_,
    fun x m k n hn => hv x m k n ?_, hval⟩
  · dsimp only
    rw [hc1]
    exact hn
  · dsimp only
    rw [hc1]
    exact hn

end HodgeAtoms
