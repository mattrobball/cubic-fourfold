module

public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.raw_term
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
public import TauCeti.RingTheory.SuperMvPowerSeries.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finsupp.Multiset
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.raw_term.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_matrix_equivariance.signed_blocks

public section
open scoped Classical
namespace HodgeAtoms
open TauCeti SuperMvPowerSeries

/-- Put the monomial, sign and scalar of a raw summand into one ordered
product. Its remaining geometric factor is independent of the bulk exponents. -/
theorem ordinaryFourierSolutionRawTerm_eq_blockCoeff
    {H D I L J : Type} [Ring H] [Module ℂ H] [Zero D] [LinearOrder I]
    [AddCommGroup L] [LinearOrder J]
    (θ : J → ℤ) (p : J → ZMod 2) (hp : ∀ j, Odd (θ j) ↔ p j = 1)
    (exponent : D → L) (character : D → ℂ)
    (b : Module.Basis I ℂ H) (δ : I → ℕ)
    (B : H ≃ₗ[ℂ] Module.Dual ℂ H)
    (cor : D → ℕ → List H → Module.Dual ℂ H)
    (τ : L → (J →₀ ℕ) → H)
    (v : L → (J →₀ ℕ) → Polynomial H)
    (l : L) (m : J →₀ ℕ) (z : ℤ)
    (d : D) (k : ℕ) (a : I) (u : L × (J →₀ ℕ))
    (xs : List (I × (L × (J →₀ ℕ)))) :
    let labels := xs.map Prod.fst
    let X (y : L × (J →₀ ℕ)) := monomial p (AlgHom.id ℂ ℂ) y.2 1
    let V := b.repr ((v u.1 u.2).coeff k) a • X u
    let G (x : I × (L × (J →₀ ℕ))) := b.repr (τ x.2.1 x.2.2) x.1 • X x.2
    let odd (i : I) := decide (δ i % 2 = 1)
    let W := if exponent d + (u.1 + (xs.map (fun x => x.2.1)).sum) ≠ l ∨
        (k : ℤ) < z ∨ ¬ labels.Pairwise (· ≤ ·) then (0 : H)
      else character d • genusZeroFundamentalSolution B b odd cor (b a) (odd a) d
        (labels : Multiset I).toFinsupp ((k : ℤ) - z).toNat
    ordinaryFourierSolutionRawTerm θ exponent character b δ B cor τ v l m z
      (d, k, a, u, xs) = (V * (xs.map G).prod).coeff m • W := by
  intro labels X V G odd W
  let f (x : I × (L × (J →₀ ℕ))) := b.repr (τ x.2.1 x.2.2) x.1
  have hprod (ys : List (I × (L × (J →₀ ℕ)))) :
      (ys.map G).prod = (ys.map f).prod • ((ys.map Prod.snd).map X).prod := by
    induction ys with
    | nil => simp
    | cons y ys ih =>
      simp only [List.map_cons, List.prod_cons, ih]
      change (f y • X y.2) * _ = _
      rw [smul_mul_assoc, mul_smul_comm, smul_smul]
  have hblocks : V * (xs.map G).prod =
      (b.repr ((v u.1 u.2).coeff k) a * (xs.map f).prod) •
        ((u :: xs.map Prod.snd).map X).prod := by
    unfold V
    rw [hprod, smul_mul_assoc, mul_smul_comm, smul_smul, List.map_cons, List.prod_cons]
  rw [hblocks, superMonomial_prod_bulkKoszulSign θ p hp, coeff_smul, coeff_smul,
    ordinaryFourierSolutionRawTerm_def]
  have hrep : (∃ j, Odd (θ j) ∧ 1 < m j) ↔ ¬OddSquarefree p m := by
    constructor
    · rintro ⟨j, hj, hm⟩ hs
      exact hm.not_ge (oddSquarefree_iff.mp hs j ((hp j).mp hj))
    · intro hs
      by_contra hn
      exact hs (oddSquarefree_iff.mpr fun j hj => le_of_not_gt fun hm => hn ⟨j, (hp j).mpr hj, hm⟩)
  dsimp only [W, labels, odd, f]
  by_cases hs : OddSquarefree p m
  · rw [coeff_monomial hs]
    by_cases he : m = ((u :: xs.map Prod.snd).map Prod.snd).sum
    · rw [ite_eq_left he]
      simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def] at he
      simp only [hrep, hs, he.symm, ne_eq, not_true_eq_false, or_false, false_or, List.map_cons,
        List.sum_cons, List.map_map, Function.comp_def, smul_eq_mul, mul_one]
      split
      · simp only [smul_zero]
      · rw [smul_smul]
        congr 1
        ac_rfl
    · rw [ite_eq_right he, ite_eq_left (Or.inr (Or.inl (Ne.symm he))), smul_zero, smul_zero, zero_smul]
  · rw [coeff_eq_zero_of_not_oddSquarefree _ hs]
    simp only [hrep, hs, not_false_eq_true, or_true, ite_true, smul_zero, zero_smul]

end HodgeAtoms
