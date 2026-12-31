module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«649a0d19eadd9da193c153ff»
public import HodgeAtoms.Nodes.«def».iritani.master_center_branch_transform
public import HodgeAtoms.Nodes.«def».iritani.master_center_chern_gaussian
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents
public import HodgeAtoms.Nodes.«def».iritani.divisor_shifted_fourier_solution_value
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_amplitude
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_phase
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.h_scalar
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.masterCenterGaussian_finite.moments
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.masterCenterGaussian_finite.heat_assemble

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

/-- Finite heat evolution of a normalized ordinary solution. Here y is arbitrary
and no twisted correlators or Riemann–Roch operator enter the hypotheses. -/
theorem masterCenterGaussian_heat :
      let Z := Centre[X,I,r,hr,codimension]
      let D := effectiveNumericalCurveClasses Z.structureMap
      let H := OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ
      let B := J ×ₗ (ℕ ×ₗ ℤ)
      let scalarJ : ℂ := Complex.ofReal (qAmplitude r) * qPhase r j.val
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
      let offset (d : D) (m : B →₀ ℕ) := ρd d - m.sum (fun b count => (count : ℤ) * lambdaPower b)
        let θ := labelDegree
        let c := scalarJ
        let χ : D → ℂ := (fun d => Complex.exp (hScalar r j.val * (ρd d : ℂ)))
        let P : D × ℤ → (B →₀ ℕ) → H → Polynomial H → Prop := (fun x m (y : H) (w : Polynomial H) =>
          (∀ a : ℕ, (a : ℤ) + totalWeight x m ≠ 2 → y a = 0) ∧
          (∀ n a : ℕ, (a : ℤ) + 2 * (n : ℤ) + totalWeight x m ≠ 0 → (w.coeff n) a = 0))
        ∀ U : Finset B,
        ∀ y : D → (↥U →₀ ℕ) → ℤ → A,
        (∃ (t : D × ℤ → (↥U →₀ ℕ) → H) (v : D × ℤ → (↥U →₀ ℕ) → Polynomial H),
        t 0 0 = 0 ∧ v 0 0 = Polynomial.C (1 : H) ∧
        (∀ x m, x.2 < 0 ∨ (∃ b : ↥U, Odd (θ b.1) ∧ 1 < m b) →
          t x m = 0 ∧ v x m = 0) ∧
        (∀ x m, P x (m.embDomain (Function.Embedding.subtype _)) (t x m) (v x m)) ∧
        OrdinaryFourierSolutionValue Z (fun b : ↥U => θ b.1) (fun d => (d, 0)) (fun _ => 1) t v
          (fun x m p => ((-1 : ℂ) ^ (ρd x.1)) • (y x.1 m x.2).coeff p)) →
        ∃ (t : D × ℤ → (↥U →₀ ℕ) → H) (v : D × ℤ → (↥U →₀ ℕ) → Polynomial H),
        t 0 0 = 0 ∧ v 0 0 = Polynomial.C (c • (1 : H)) ∧
        (∀ x m, x.2 < 0 ∨ (∃ b : ↥U, Odd (θ b.1) ∧ 1 < m b) →
          t x m = 0 ∧ v x m = 0) ∧
        (∀ x m, P x (m.embDomain (Function.Embedding.subtype _)) (t x m) (v x m)) ∧
        OrdinaryFourierSolutionValue Z (fun b : ↥U => θ b.1) (fun d => (d, 0)) χ t v
          (fun x m p => (scalarJ • centerGaussianMoment X I r hr codimension j
            (offset x.1 (m.embDomain (Function.Embedding.subtype _))) x.2 (y x.1 m)).coeff p) := by
  refine fun U y hsol => Exists.elim hsol fun t₀ ht₀ => Exists.elim ht₀ fun v₀ hrest =>
    heat_center_solution X I r hr codimension g degree j U y t₀ v₀
      hrest.1 hrest.2.1 hrest.2.2.1 hrest.2.2.2.1 hrest.2.2.2.2

end

end HodgeAtoms
