module

public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Data.Finset.Sort
public import Mathlib.Algebra.Order.Antidiag.Finsupp
public import TauCeti.RingTheory.SuperMvPowerSeries.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_matrix_equivariance.grouped
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_matrix_equivariance.product_coeff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_matrix_equivariance.fiber_transfer

public section
open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

namespace HodgeAtoms
open TauCeti SuperMvPowerSeries

/-- Linear substitution transports ordinary Fourier values of a column
whose input is independent of the bulk variables. Both values are assumed
to exist, so no finiteness inference from cancellation is required. -/
theorem ordinaryFourierSolutionValue_linear_coeff
    (Y : SmoothProjectiveComplexVariety)
    {L J : Type} [AddCommGroup L] [Fintype J] [LinearOrder J] (bulkDegree : J → ℤ)
    (p : J → ZMod 2) (hp : ∀ i, Odd (bulkDegree i) ↔ p i = 1)
    (U : Matrix J J ℂ) (hU : ∀ i j, U i j ≠ 0 → p i = p j)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    {N : ℕ} (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (δ : Fin N → ℕ) (hδ : ∀ a, ∃ c, b a = DirectSum.of _ (δ a) c)
    (τ τ' : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (v : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hv : ∀ l m, m ≠ 0 → v l m = 0)
    {out out' : L → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ}
    (h : OrdinaryFourierSolutionValue Y bulkDegree exponent character τ v out)
    (h' : OrdinaryFourierSolutionValue Y bulkDegree exponent character τ' v out')
    (l : L) (m : J →₀ ℕ) (z : ℤ) :
    let s := fun k => Finset.finsuppAntidiag (Finset.univ : Finset J) k
    let X' := fun i => ∑ j, U i j • X p (AlgHom.id ℂ ℂ) j
    let T := fun n : J →₀ ℕ => (n.support.sort.map fun i => X' i ^ n i).prod
    (∀ l u, τ' l u = ∑ n ∈ s u.degree, (T n).coeff u • τ l n) →
    out' l m z = ∑ n ∈ s m.degree, (T n).coeff m • out l n z := by
  intro s X' T hτ
  let π (x : Fin N × L × (J →₀ ℕ)) := (x.1, x.2.1, x.2.2.degree)
  refine ordinaryFourierSolutionValue_linear_of_fibers Y bulkDegree exponent character b δ hδ
    τ τ' v h h' l m z (s m.degree) (fun n => (T n).coeff m)
    (fun t => (t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.map π)) ?_
  rintro B cor _ ⟨d, k, a, u, bs⟩
  let f (x : Fin N × L × ℕ) (n : J →₀ ℕ) := b.repr (τ x.2.1 n) x.1
  let f' (x : Fin N × L × ℕ) (n : J →₀ ℕ) := b.repr (τ' x.2.1 n) x.1
  have he (x : Fin N × L × ℕ) (n : J →₀ ℕ) :
      f' x n = ∑ v ∈ s n.degree, (T v).coeff n * f x v := by
    simp only [f', hτ, map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, f]
  have hprod := ordered_homogeneous_products_linear_coeff p U hU f f' (fun t => t.2.2) bs m he
  rw [ordinaryFourierSolutionRawTerm_grouped bulkDegree p hp exponent character b δ B cor τ' v hv
      l m z d k a u bs]
  dsimp only
  rw [hprod, Finset.sum_smul]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [ordinaryFourierSolutionRawTerm_grouped bulkDegree p hp exponent character b δ B cor τ v hv
      l n z d k a u bs, mul_smul]

end HodgeAtoms
