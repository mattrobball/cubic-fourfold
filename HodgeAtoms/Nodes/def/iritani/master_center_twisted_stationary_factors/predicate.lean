module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«649a0d19eadd9da193c153ff»
public import HodgeAtoms.Nodes.«def».iritani.master_center_branch_transform
public import HodgeAtoms.Nodes.«def».iritani.master_center_chern_gaussian
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents
public import HodgeAtoms.Nodes.«def».iritani.divisor_shifted_fourier_solution_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
import HodgeAtoms.Nodes.«def».iritani.center_ramified_reindex
import HodgeAtoms.Nodes.«def».iritani.center_ramified_reindex_public.centerAmplitudePower
import HodgeAtoms.Nodes.«def».iritani.divisor_shifted_fourier_solution_value.uniqueness
import HodgeAtoms.Nodes.«def».iritani.master_center_branch_transform.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.api
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.twist_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_amplitude.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_phase.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexBettiToTauCeti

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

/-- The normalization, grading and coefficient identity of Proposition `Fourier_bigJtw`
for the actual master-space center, in normalized form. Notation: `𝔮` is the ramified
variable of `masterCenterBranchTransform`, `S_Z = 𝔮^(-1)` (so `log S_Z = -log 𝔮` is the
polynomial variable of `masterCenterLogPrefactor`), `c_Z = -(r - 1)` is Iritani's signed
weight for `Z` (so `-c_Z = r - 1` is the denominator in that provider), and
`t_Z = 𝔮^(-1/(r-1)) = S_Z^(-1/c_Z)`. The argument `v` is the normalized factor
`v^(norm)`, indexed by powers of `t_Z`, from which the common monomial
`t_Z^(r/2) = 𝔮^(-r/(2(r-1)))` of the complete branch constant
`q_j^(full) = scalarJ * t_Z^(r/2)` has been removed; its scalar part `scalarJ` is
retained. The grading asserted here is degree zero for `v / q_j^(scalar)`, equivalently
for `vfull / q_j^(full)` where `vfull` is the distinct restored factor
`t_Z^(r/2) v`, obtained by `centerRamifiedReindex` with shift `centerAmplitudePower`
in powers of `𝔮^(-1/𝔰)`, as in `masterCenterBranchTransform`. The predicate records
the originating value and support of `vfull` at its shifted index; restoring the
identity with `vfull` in place of `v` also requires the logarithmic prefactor and
the factor `z`. The coefficient identity is divisor-shifted, not raw
substitution: writing `τ = h_j + τ₀` with `τ₀` zero at the origin, the
evaluator substitutes only `τ₀`, with Novikov character
`exp(h_j · d) = exp(hScalar r j * (ρ · d))`, and multiplies by
`exp(h_j / z)`. Raw substitution of the constant `h_j` into `M_Z` can
have infinite contribution support at a fixed scaled exponent, bulk
monomial and `z`-mode (insertions of the constant divisor at every
multiplicity); those insertions are absorbed by `exp(h_j/z)` and the
character instead. -/
def MasterCenterTwistedStationaryFactorization (τ : Primary[Centre[X,I,r,hr,codimension],J]) (v : Regular[Centre[X,I,r,hr,codimension],J]) : Prop := by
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
          (scalarJ • (eh * asymptotic)).coeff p)

end

end HodgeAtoms
