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
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.masterCenterGaussian_finite.untwist
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.masterCenterGaussian_finite.heat
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.masterCenterGaussian_finite.moment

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

/-- For the twisted big J input at the master center, the shifted Gaussian coefficients restricted to any finite set of descendant labels admit a normalized ordinary Fourier solution with nonnegative exponents, no repeated odd variables and the prescribed primary and regular gradings. -/
theorem masterCenterGaussian_finite :
      let Z := Centre[X,I,r,hr,codimension]
      let D := effectiveNumericalCurveClasses Z.structureMap
      let H := OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ
      let B := J ×ₗ (ℕ ×ₗ ℤ)
      let h : H := masterCenterBranchShift X I r hr codimension j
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
      ∀ (input : D → (B →₀ ℕ) → LaurentSeries A),
        (∀ d m k p, ((input d m).coeff (-k)).coeff p =
          (masterCenterTwistedBigJ X I r hr codimension g φ degree hφ d m (p + 1)).coeff k) →
        let θ := labelDegree
        let c := scalarJ
        let χ : D → ℂ := (fun d => Complex.exp (hScalar r j.val * (ρd d : ℂ)))
        let out : D × ℤ → (B →₀ ℕ) → ℤ → H := (fun x m p =>
              (scalarJ • (masterCenterChernGaussian X I r hr codimension j (input x.1 m)).coeff
                (x.2 + (ρd x.1 - m.sum (fun b count => (count : ℤ) * lambdaPower b)))).coeff p)
        let P : D × ℤ → (B →₀ ℕ) → H → Polynomial H → Prop := (fun x m (y : H) (w : Polynomial H) =>
          (∀ a : ℕ, (a : ℤ) + totalWeight x m ≠ 2 → y a = 0) ∧
          (∀ n a : ℕ, (a : ℤ) + 2 * (n : ℤ) + totalWeight x m ≠ 0 → (w.coeff n) a = 0))
        ∀ U : Finset B,
        ∃ (t : D × ℤ → (↥U →₀ ℕ) → H) (v : D × ℤ → (↥U →₀ ℕ) → Polynomial H),
        t 0 0 = 0 ∧ v 0 0 = Polynomial.C (c • (1 : H)) ∧
        (∀ x m, x.2 < 0 ∨ (∃ b : ↥U, Odd (θ b.1) ∧ 1 < m b) →
          t x m = 0 ∧ v x m = 0) ∧
        (∀ x m, P x (m.embDomain (Function.Embedding.subtype _)) (t x m) (v x m)) ∧
        OrdinaryFourierSolutionValue Z (fun b : ↥U => θ b.1) (fun d => (d, 0)) χ t v
          (fun x m => out x (m.embDomain (Function.Embedding.subtype _))) := by
  intro Z D H B _h scalarJ ρd labelDegree lambdaPower weight totalWeight A input hi θ c χ out P U
  obtain ⟨hlower, hsol⟩ :=
    masterCenterGaussian_untwist X I r hr codimension g φ degree hφ input hi U
  let offset (d : D) (m : B →₀ ℕ) := ρd d - m.sum (fun b count => (count : ℤ) * lambdaPower b)
  let y (d : D) (m : ↥U →₀ ℕ) (l : ℤ) :=
    let m' := m.embDomain (Function.Embedding.subtype _)
    (masterCenterQrrNormalSeries X I r hr codimension * input d m').coeff (l + offset d m')
  obtain ⟨τ, v, ht, hv, hs, hd, hheat⟩ :=
    masterCenterGaussian_heat X I r hr codimension g degree j U y hsol
  refine ⟨τ, v, ht, hv, hs, hd, ?_⟩
  have hout : (fun (x : D × ℤ) (m : ↥U →₀ ℕ) => out x (m.embDomain (Function.Embedding.subtype _))) =
      (fun x m p => (scalarJ • centerGaussianMoment X I r hr codimension j
        (offset x.1 (m.embDomain (Function.Embedding.subtype _))) x.2 (y x.1 m)).coeff p) := by
    funext x m p
    exact congrArg (fun a : A => (scalarJ • a).coeff p)
      (masterCenterGaussian_moment X I r hr codimension j
        (input x.1 (m.embDomain (Function.Embedding.subtype _)))
        (offset x.1 (m.embDomain (Function.Embedding.subtype _))) x.2 (hlower x.1 m))
  rw [hout]
  exact hheat

end

end HodgeAtoms
