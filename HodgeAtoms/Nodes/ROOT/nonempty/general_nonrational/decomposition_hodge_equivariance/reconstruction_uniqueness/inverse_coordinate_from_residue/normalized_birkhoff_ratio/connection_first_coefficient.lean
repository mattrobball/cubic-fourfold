module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.monomial
public import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_divisor_derivative.divisor_prime
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_divisor_derivative.explicit
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_divisor_derivative.divisor_coeff
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.explicit
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.value_star
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.constant_derivative
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.primary_convolution
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.primary_shifts

public noncomputable section
open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical
namespace HodgeAtoms

/-- For a constant input, the connection in a bulk direction is the derivative of the `z⁻¹`
coefficient of the solution, and the connection in a divisor direction is the cup product with the
divisor plus the derivative of the `z⁻¹` coefficient of the solution. -/
theorem connection_constant_eq_firstCoefficient
    (Y : SmoothProjectiveComplexVariety)
    [IsProper (Y.over.left ↘ Spec (.of Complex))]
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left)
      (Y.over.left ↘ Spec (.of Complex))]
    {L J : Type} [AddCommGroup L] [LinearOrder J]
    (theta : J → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (A : AddSubmonoid (L × (J →₀ ℕ)))
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hcharAdd : ∀ d d', character (d + d') = character d * character d')
    (hexpAdd : ∀ d d', exponent (d + d') = exponent d + exponent d')
    (hexpFibFinite : ∀ x : L, {d | exponent d = x}.Finite)
    (hexpMem : ∀ d, (exponent d, 0) ∈ A)
    (hAfinite : ∀ x ∈ A, {fs : List (L × (J →₀ ℕ)) |
      (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
    (hτsupp : ∀ l m, (l, m) ∉ A → τ l m = 0)
    (hτ00 : τ 0 0 = 0)
    (hparity : ∀ (l : L) (m : J →₀ ℕ) (n : ℕ), (τ l m) n ≠ 0 →
      (Odd n ↔ Odd (m.sum fun j k => (k : ℤ) * theta j)))
    {N : ℕ} (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ) (hb : ∀ i, ∃ x, b i = DirectSum.of _ (deg i) x)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (hex : exponent 0 = 0) (hch : character 0 = 1)
    {K : Type} [Fintype K] [Nonempty K]
    (basis : Module.Basis K ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (δ : K → ℕ) (hδ : ∀ i, ∃ x, basis i = DirectSum.of _ (δ i) x)
    (col : K → L → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hc : ∀ i, OrdinaryFourierSolutionValue Y theta exponent character τ
      (fun l m => if l = 0 ∧ m = 0 then Polynomial.C (basis i) else 0) (col i))
    (j : K) :
    let unit (l : L) (m : J →₀ ℕ) : Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) :=
      if l = 0 ∧ m = 0 then Polynomial.C (basis j) else 0
    (∀ a l m, (bulkVPrime Y theta exponent character b deg B cor τ unit a l m).coeff 0 =
      fourierLeftBulkCoefficient theta a m • col j l (m + Finsupp.single a 1) (-1)) ∧
    ∀ (η : L →+ ℂ) (D : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ),
      (∀ (t : Fin N) (d : effectiveNumericalCurveClasses Y.structureMap) (P : Fin N →₀ ℕ) (n : ℕ),
      ∑ i, b.repr D i • (((fourierLeftBulkCoefficient
          (fun k => if decide (deg k % 2 = 1) then (1 : ℤ) else 0) i P : ℤ) : ℂ) •
        genusZeroFundamentalSolution B b (fun j => decide (deg j % 2 = 1)) cor (b t)
          (decide (deg t % 2 = 1)) d (P + Finsupp.single i 1) (n + 1)) =
        η (exponent d) • genusZeroFundamentalSolution B b (fun j => decide (deg j % 2 = 1)) cor (b t)
          (decide (deg t % 2 = 1)) d P (n + 1) +
        D * genusZeroFundamentalSolution B b (fun j => decide (deg j % 2 = 1)) cor (b t)
          (decide (deg t % 2 = 1)) d P n) →
      ∀ l m, (divisorVPrime Y theta exponent character b deg B cor η D τ unit l m).coeff 0 =
        η l • col j l m (-1) + D * col j l m 0 := by
  intro unit
  let H := OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
  let v (l : L) (m : J →₀ ℕ) : Polynomial H :=
    if l = 0 ∧ m = 0 then Polynomial.C (basis j) else 0
  have hv : ∀ l m, (l,m) ∉ A → v l m = 0 := by
    intro l m h
    exact ite_eq_right (by rintro ⟨rfl,rfl⟩; exact h A.zero_mem)
  have reduce (w : L → (J →₀ ℕ) → Polynomial H) (shift : J →₀ ℕ)
      (out : L → (J →₀ ℕ) → ℤ → H)
      (hw : OrdinaryFourierSolutionValue Y theta exponent character τ w out)
      (hconst : ∀ l m, w l m = Polynomial.C ((w l m).coeff 0))
      (hrep : ∀ l m, (∃ i, Odd (theta i) ∧ 1 < m i) → w l m = 0)
      (hsupp : ∀ l m, (l,m + shift) ∉ A → w l m = 0) : ∀ l m, (w l m).coeff 0 = out l m 0 := by
    let u (l : L) (m : J →₀ ℕ) := (w l m).coeff 0
    have hu : OrdinaryFourierSolutionValue Y theta exponent character τ
        (fun l m => Polynomial.C (u l m)) out := by
      have he : w = fun l m => Polynomial.C (u l m) := funext fun l => funext (hconst l)
      exact he ▸ hw
    have hmem : ∀ l m, u l m ≠ 0 → (l,m + shift) ∈ A := by
      intro l m h
      by_contra hn
      exact h (by simp [u, hsupp l m hn])
    have hfinite := fourier_primary_shifts_finite A hAfinite exponent hexpMem τ u
      (fun l m h => by by_contra hn; exact h (hτsupp l m hn)) shift hmem
    refine fun l m => ((ordinaryFourierSolutionValue_primary_convolution Y theta exponent character τ
      basis col hc δ hδ hex hch u out ?_ hfinite hu).1 l m).symm
    intro l m h i hi
    exact not_lt.mp fun hlt => h (by simp [u, hrep l m ⟨i,hi,hlt⟩])
  have hconst := fourierDerivative_constant_input Y theta exponent character b deg B cor τ hIn (basis j)
  constructor
  · intro a
    refine reduce _ (Finsupp.single a 1) _
      (ordinaryFourierSolutionValue_bulkVPrime Y theta exponent character A τ v (col j)
        hcharAdd hexpAdd hexpFibFinite hexpMem hAfinite hτsupp hv hτ00 hparity (hc j)
        b deg hb B cor hIn a) (hconst.1 a)
      (bulkVPrime_of_repeated Y theta exponent character b deg B cor τ v a) ?_
    exact fun l m => bulkVPrime_support Y theta exponent character A hAfinite hexpFibFinite
      hexpMem τ v hτsupp hv hτ00 hparity b deg hb B cor hIn a (l,m)
  · intro η D hDiv
    refine reduce _ 0 _
      (ordinaryFourierSolutionValue_divisor Y theta exponent character A τ v (col j)
        hcharAdd hexpAdd hexpFibFinite hexpMem hAfinite hτsupp hv hτ00 hparity (hc j)
        b deg hb B cor hIn η D hDiv) (hconst.2 η D)
      (divisorVPrime_of_repeated Y theta exponent character b deg B cor η D τ v) ?_
    intro l m h
    rw [add_zero] at h
    exact divisorVPrime_support Y theta exponent character A hAfinite hexpFibFinite hexpMem
      τ v hτsupp hv hτ00 b deg B cor hIn η D l m h
end HodgeAtoms
