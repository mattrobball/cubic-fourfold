module

public import HodgeAtoms.Nodes.«def».iritani.master_center_twisted_stationary_factors.predicate
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_amplitude
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_phase
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.h_scalar
public import HodgeAtoms.Nodes.«def».iritani.center_ramified_reindex_public.centerAmplitudePower
public import HodgeAtoms.Nodes.«def».iritani.center_ramified_reindex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
import all HodgeAtoms.Nodes.«def».iritani.master_center_twisted_stationary_factors.predicate

public noncomputable section

open AlgebraicGeometry AlgebraicTopology CategoryTheory TauCeti.AlgebraicGeometry
open scoped DirectSum
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants

namespace HodgeAtoms

section

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (r : ℕ) (hr : 2 ≤ r)
  (codimension : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧ ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I
    ⟨TauCeti.SplitTorus.groupScheme ℂ (Fin 1), projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
  {J : Type} [Fintype J] [LinearOrder J]

set_option quotPrecheck false
local notation "Centre[" X "," I "," r "," hr "," hc "]" => (masterCenterNormalData X I r hr hc).1
local notation "Primary[" Z "," J "]" =>
  (effectiveNumericalCurveClasses (SmoothProjectiveComplexVariety.structureMap Z) × ℤ →
    ((J ×ₗ (ℕ ×ₗ ℤ)) →₀ ℕ) →
    OrdinaryCohomologyRing (ComplexPoint (SmoothProjectiveComplexVariety.over Z)) ℂ)
local notation "Regular[" Z "," J "]" =>
  (effectiveNumericalCurveClasses (SmoothProjectiveComplexVariety.structureMap Z) × ℤ →
    ((J ×ₗ (ℕ ×ₗ ℤ)) →₀ ℕ) →
    Polynomial (OrdinaryCohomologyRing (ComplexPoint (SmoothProjectiveComplexVariety.over Z)) ℂ))

variable (φ : Module.Basis J ℂ
    (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Centre[X,I,r,hr,codimension].over)) n))
  (degree : J → ℕ) (hφ : ∀ i, ∃ a, φ i = DirectSum.of _ (degree i) a)
  (j : Fin (r - 1))

/-- Unfolding equation of `MasterCenterTwistedStationaryFactorization`. -/
theorem MasterCenterTwistedStationaryFactorization_eq
    (τ : Primary[Centre[X,I,r,hr,codimension],J]) (v : Regular[Centre[X,I,r,hr,codimension],J]) :
    MasterCenterTwistedStationaryFactorization X I r hr codimension g φ degree hφ j τ v =
      (by
        classical
        let Z := Centre[X,I,r,hr,codimension]
        let D := effectiveNumericalCurveClasses Z.structureMap
        let H := OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ
        let B := J ×ₗ (ℕ ×ₗ ℤ)
        let h : H := masterCenterBranchShift X I r hr codimension j
        let scalarJ : ℂ := Complex.ofReal (qAmplitude r) * qPhase r j.val
        let monomialShift : ℤ := centerAmplitudePower r hr
        let ρd (d : D) := ((masterFourierNovikovExponents X I r hr codimension g).2.2 d).2
        let labelDegree (b : B) : ℤ := degree (ofLex b).1
        let lambdaPower (b : B) : ℤ := (ofLex (ofLex b).2).2
        let weight (b : B) : ℤ := 2 - labelDegree b - 2 * ((ofLex (ofLex b).2).1 : ℤ)
        letI := smoothOfRelativeDimension_dim Z
        let totalWeight (x : D × ℤ) (m : B →₀ ℕ) : ℤ :=
          HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actualNovikovGrading
            Z.over (TopologicalSpace.dim Z.over.left) x.1 - 2 * x.2 +
            m.sum (fun b count => (count : ℤ) * weight b)
        let A := LaurentPolynomial H
        letI : Module ℚ A := Module.compHom A (algebraMap ℚ ℂ)
        let eh : A := IsNilpotent.exp (LaurentPolynomial.C h * LaurentPolynomial.T (-1))
        let vfull : D × ℤ → (B →₀ ℕ) → Polynomial H :=
          centerRamifiedReindex r hr monomialShift (fun x m => v x m)
        exact
          τ (0, 0) 0 = h ∧ v (0, 0) 0 = Polynomial.C (scalarJ • (1 : H)) ∧
          (∀ x m, x.2 < 0 ∨ (∃ b, Odd (labelDegree b) ∧ 1 < m b) →
            τ x m = 0 ∧ v x m = 0) ∧
          (∀ x m (a : ℕ), (a : ℤ) + totalWeight x m ≠ 2 → (τ x m) a = 0) ∧
          (∀ x m (n a : ℕ), (a : ℤ) + 2 * (n : ℤ) + totalWeight x m ≠ 0 →
            ((v x m).coeff n) a = 0) ∧
          vfull (0, monomialShift) 0 = Polynomial.C (scalarJ • (1 : H)) ∧
          (∀ x m, x.2 < monomialShift → vfull x m = 0) ∧
          ∃ input : D → (B →₀ ℕ) → LaurentSeries A,
            (∀ d m k p, ((input d m).coeff (-k)).coeff p =
              (masterCenterTwistedBigJ X I r hr codimension g φ degree hφ d m (p + 1)).coeff k) ∧
            DivisorShiftedFourierSolutionValue Z labelDegree (fun d => (d, 0)) h
              (fun d => hScalar r j.val * (ρd d : ℂ)) τ v
              (fun x m p =>
                let offset := ρd x.1 - m.sum (fun b count => (count : ℤ) * lambdaPower b)
                let asymptotic :=
                  (masterCenterChernGaussian X I r hr codimension j (input x.1 m)).coeff
                    (x.2 + offset)
                (scalarJ • (eh * asymptotic)).coeff p)) := by
  rfl

end

end HodgeAtoms
