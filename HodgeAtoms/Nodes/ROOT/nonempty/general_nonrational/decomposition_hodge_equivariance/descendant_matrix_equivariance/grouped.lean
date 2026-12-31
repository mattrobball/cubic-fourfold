module

public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.raw_term
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
public import TauCeti.RingTheory.SuperMvPowerSeries.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Algebra.Order.Antidiag.Finsupp
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Algebra.BigOperators.Finprod
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_matrix_equivariance.raw_block
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_matrix_equivariance.prefix
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_matrix_equivariance.degree_fiber

public section
open scoped Classical
namespace HodgeAtoms
open TauCeti SuperMvPowerSeries

/-- After fixing each bulk degree in a descendant column, its Fourier sum
is a coefficient of the product of the corresponding homogeneous parts. -/
theorem ordinaryFourierSolutionRawTerm_grouped
    {H D I L J : Type} [Ring H] [Module ℂ H] [Zero D] [LinearOrder I]
    [AddCommGroup L] [Fintype J] [LinearOrder J]
    (θ : J → ℤ) (p : J → ZMod 2) (hp : ∀ j, Odd (θ j) ↔ p j = 1)
    (exponent : D → L) (character : D → ℂ)
    (b : Module.Basis I ℂ H) (δ : I → ℕ)
    (B : H ≃ₗ[ℂ] Module.Dual ℂ H)
    (cor : D → ℕ → List H → Module.Dual ℂ H)
    (τ : L → (J →₀ ℕ) → H)
    (v : L → (J →₀ ℕ) → Polynomial H)
    (hv : ∀ l m, m ≠ 0 → v l m = 0)
    (l : L) (m : J →₀ ℕ) (z : ℤ)
    (d : D) (k : ℕ) (a : I) (u : L × (J →₀ ℕ))
    (bs : List (I × L × ℕ)) :
    let π (x : I × L × (J →₀ ℕ)) := (x.1, x.2.1, x.2.2.degree)
    let labels := bs.map Prod.fst
    let c := b.repr ((v u.1 u.2).coeff k) a
    let G (t : I × L × ℕ) := ∑ n ∈ Finset.finsuppAntidiag (Finset.univ : Finset J) t.2.2,
      b.repr (τ t.2.1 n) t.1 • monomial p (AlgHom.id ℂ ℂ) n 1
    let odd (i : I) := decide (δ i % 2 = 1)
    let W := if exponent d + (u.1 + (bs.map (fun x => x.2.1)).sum) ≠ l ∨
        (k : ℤ) < z ∨ ¬ labels.Pairwise (· ≤ ·) then (0 : H)
      else character d • genusZeroFundamentalSolution B b odd cor (b a) (odd a) d
        (labels : Multiset I).toFinsupp ((k : ℤ) - z).toNat
    (∑ᶠ t : {t : D × ℕ × I × (L × (J →₀ ℕ)) × List (I × L × (J →₀ ℕ)) //
      (t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.map π) = (d, k, a, u, bs)},
      ordinaryFourierSolutionRawTerm θ exponent character b δ B cor τ v l m z t.val) =
      (bs.map G).prod.coeff m • c • W := by
  intro π labels c G odd W
  let f (x : I × L × (J →₀ ℕ)) :=
    b.repr (τ x.2.1 x.2.2) x.1 • monomial p (AlgHom.id ℂ ℂ) x.2.2 1
  let g : SuperMvPowerSeries p (AlgHom.id ℂ ℂ) →+ H :=
    { toFun := fun y => y.coeff m • c • W
      map_zero' := by rw [coeff_zero, zero_smul]
      map_add' := fun x y => by rw [coeff_add, add_smul] }
  have hf (t : I × L × ℕ) : (∑ᶠ x : {x // π x = t}, f x.val) = G t :=
    (finsum_bulk_degree_fiber t f).2
  rw [finsum_list_fiber_after_prefix π (fun t => (finsum_bulk_degree_fiber t f).1)
    d k a u bs (ordinaryFourierSolutionRawTerm θ exponent character b δ B cor τ v l m z) f g]
  · simp_rw [hf]
    rfl
  · intro xs hxs
    have hl : xs.map Prod.fst = labels := by
      dsimp only [labels]
      rw [← hxs, List.map_map]
      rfl
    have he : xs.map (fun x => x.2.1) = bs.map (fun x => x.2.1) := by
      rw [← hxs, List.map_map]
      rfl
    rw [ordinaryFourierSolutionRawTerm_eq_blockCoeff θ p hp]
    dsimp only
    rw [hl, he]
    change ((c • monomial p (AlgHom.id ℂ ℂ) u.2 1) * (xs.map f).prod).coeff m • W =
      (xs.map f).prod.coeff m • c • W
    by_cases hu : u.2 = 0
    · rw [hu, ← one_def, smul_mul_assoc, one_mul, coeff_smul, smul_eq_mul, smul_smul, mul_comm]
    · have hc : c = 0 := by simp [c, hv u.1 u.2 hu]
      rw [hc, zero_smul, zero_mul, coeff_zero, zero_smul, smul_zero]

end HodgeAtoms
