module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_tangent_first_chern_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import HodgeAtoms.Nodes.change.fundamental_solution_tangent_coefficient
import HodgeAtoms.Nodes.change.fundamental_solution_tangent_coefficient.api
import HodgeAtoms.Nodes.change.fundamental_solution_polynomial_coefficient_public.fundamentalSolutionPolynomialCoefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.cor_psi_vanishing
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.product_relations
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Data.Int.Interval

public section

open AlgebraicGeometry CategoryTheory
open scoped DirectSum Classical
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

/-- For homogeneous insertions the dimension constraint gives a uniform cutoff
for all orderings of the bulk word. -/
theorem ordinaryFundamentalSolution_above
    (Y : SmoothProjectiveComplexVariety) (N : ℕ)
    [SmoothOfRelativeDimension N Y.structureMap]
    [IsProper (Y.over.left ↘ Spec (.of Complex))]
    [SmoothOfRelativeDimension N (Y.over.left ↘ Spec (.of Complex))]
    {B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)}
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    {J : Type*} [LinearOrder J] (b : J → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (deg : J → ℕ) (hb : ∀ j, ∃ a, b j = DirectSum.of _ (deg j) a)
    (odd : J → Bool) (o : J)
    (d : effectiveNumericalCurveClasses Y.structureMap) (m : J →₀ ℕ) (r : ℕ)
    (hr : (r : ℤ) > N + numericalTangentFirstChernDegree (k := ℂ)
        (X := Y.over.left) N d + m.degree) (hpos : 0 < r) :
    genusZeroFundamentalSolution B b odd cor (b o) (odd o) d m r = 0 := by
  obtain _ | k := r
  · exact absurd hpos (by decide)
  rw [genusZeroFundamentalSolution_succ]
  split
  · rfl
  have hz : descendantBulkCoefficient odd m (fun word =>
      cor d k (b o :: word.map b)) = 0 := by
    refine (descendantBulkCoefficient_congr odd m _ (fun _ => 0) ?_).trans
      (descendantBulkCoefficient_zero odd m)
    intro word hw
    let xs := o :: word
    have hlen : xs.length = m.degree + 1 := by simp [xs, hw]
    let e := fun i => deg (xs.get i)
    let v := fun i => (hb (xs.get i)).choose
    have he : b o :: word.map b = List.ofFn (fun i => DirectSum.of _ (e i) (v i)) := by
      change xs.map b = _
      have hfun : b ∘ xs.get = (fun i => DirectSum.of _ (e i) (v i)) := by
        funext i
        exact (hb (xs.get i)).choose_spec
      rw [← hfun, ← List.map_ofFn, List.ofFn_get]
    rw [he]
    apply LinearMap.ext
    intro y
    exact cor_eq_zero_of_psi_gt_homogeneous Y N cor hIn d (eXs := e) v (k := k) (by omega) y
  rw [hz, map_zero, smul_zero]

/-- A polynomial input at every curve and bulk degree has Laurent polynomial
output at every curve and bulk degree if every column is eventually zero. -/
theorem fundamentalSolutionTangentCoefficient_finite_support
    {A H D J I : Type*} [CommRing A] [Algebra ℚ A] [AddCommGroup H] [Module A H]
    [AddMonoid D] [Finset.HasAntidiagonal D] [LinearOrder J]
    (B : H ≃ₗ[A] Module.Dual A H) (bulk : J → H) (odd : J → Bool)
    (cor : D → ℕ → List H → Module.Dual A H) (basis : I → H) (par : I → Bool)
    (h : ∀ o d m, ∃ n : ℤ, ∀ r : ℕ, n < r →
      genusZeroFundamentalSolution B bulk odd cor (basis o) (par o) d m r = 0)
    (p : D → (J →₀ ℕ) → ((I × ℕ) →₀ A)) (d : D) (m : J →₀ ℕ) :
    (Function.support (fun i : ℤ =>
      fundamentalSolutionTangentCoefficient B bulk odd cor basis par p d m i)).Finite := by
  by_cases hm : ∀ j, odd j = true → m j ≤ 1
  · simp only [fun i => fundamentalSolutionTangentCoefficient_eq_sum
      B bulk odd cor basis par p d m i hm]
    apply Function.HasFiniteSupport.sum
    intro u
    apply Function.HasFiniteSupport.sum
    intro v
    let sign := bulkKoszulSign (fun j => if odd j then 1 else 0)
      ((v.1.toMultiset.sort ++ v.2.toMultiset.sort).get)
    refine Function.HasFiniteSupport.smul_right (fun _ : ℤ => sign)
      (g := fun i => fundamentalSolutionPolynomialCoefficient B bulk odd cor basis par
        (p u.1 v.1) u.2 v.2 i) ?_
    unfold fundamentalSolutionPolynomialCoefficient Finsupp.sum
    apply Function.HasFiniteSupport.sum
    intro a
    obtain ⟨n, hn⟩ := h a.1 u.2 v.2
    refine (Set.finite_Icc ((a.2 : ℤ) - n) (a.2 : ℤ)).subset ?_
    intro i hi
    change (if i ≤ (a.2 : ℤ) then (p u.1 v.1) a • genusZeroFundamentalSolution
      B bulk odd cor (basis a.1) (par a.1) u.2 v.2 ((a.2 : ℤ) - i).toNat else 0) ≠ 0 at hi
    split at hi
    · constructor
      · by_contra! hlo
        rw [hn _ (by omega), smul_zero] at hi
        exact hi rfl
      · assumption
    · exact (hi rfl).elim
  · simp only [fun i => fundamentalSolutionTangentCoefficient_eq_zero_of_not_squarefree
      B bulk odd cor basis par p d m i hm]
    simp [Function.support]

end HodgeAtoms
