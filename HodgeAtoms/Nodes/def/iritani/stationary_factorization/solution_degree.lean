module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.solution_link
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_tangent_first_chern_degree
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.cor_degree
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star_weight
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.api
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.api
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical DirectSum

namespace HodgeAtoms

/-- The elements of a direct sum over the natural numbers without component outside the integer
degree `w`. -/
def integerDegreePart (R : Type*) [Semiring R] (V : ℕ → Type*) [∀ n, AddCommMonoid (V n)]
    [∀ n, Module R (V n)] (w : ℤ) : Submodule R (⨁ n, V n) where
  carrier := {x | ∀ n : ℕ, x n ≠ 0 → (n : ℤ) = w}
  zero_mem' n hn := (hn (DirectSum.zero_apply n)).elim
  add_mem' {x y} hx hy n hn := by
    by_cases h : x n = 0
    · refine hy n fun h' => hn ?_
      rw [DirectSum.add_apply, h, h', add_zero]
    · exact hx n h
  smul_mem' c x hx n hn := hx n fun h => hn (by rw [DirectSum.smul_apply, h, smul_zero])

theorem mem_integerDegreePart {R : Type*} [Semiring R] {V : ℕ → Type*} [∀ n, AddCommMonoid (V n)]
    [∀ n, Module R (V n)] {w : ℤ} {x : ⨁ n, V n} :
    x ∈ integerDegreePart R V w ↔ ∀ n : ℕ, x n ≠ 0 → (n : ℤ) = w := by
  rfl

theorem of_mem_integerDegreePart {R : Type*} [Semiring R] {V : ℕ → Type*}
    [∀ n, AddCommMonoid (V n)] [∀ n, Module R (V n)] (n : ℕ) (x : V n) :
    DirectSum.of V n x ∈ integerDegreePart R V n := by
  rw [mem_integerDegreePart]
  intro k hk
  by_contra h
  exact hk (DirectSum.of_eq_of_ne _ _ _ fun h' => h (by rw [h']))

/-- The sum of an integer weight over the letters of a word of a monomial. -/
private theorem word_weight_sum {J : Type*} (f : J → ℤ) (m : J →₀ ℕ) :
    (m.toMultiset.map f).sum = m.sum fun j n => (n : ℤ) * f j := by
  induction m using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq =>
    rw [map_add, Multiset.map_add, Multiset.sum_add, hp, hq, Finsupp.sum_add_index']
    · intro a
      rw [Nat.cast_zero, zero_mul]
    · intro a k l
      rw [Nat.cast_add, add_mul]
  | single a n =>
    rw [Finsupp.toMultiset_single, Multiset.map_nsmul, Multiset.sum_nsmul, Multiset.map_singleton,
      Multiset.sum_singleton, Finsupp.sum_single_index (by rw [Nat.cast_zero, zero_mul]),
      nsmul_eq_mul]

variable (Y : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.structureMap]
    [IsProper (Y.over.left ↘ Spec (.of Complex))]
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left)
      (Y.over.left ↘ Spec (.of Complex))]
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)

include hIn

/-- A class which pairs to zero with every class of the complementary degree of `k` has no component
of degree `k`. -/
private theorem component_eq_zero_of_pairing (x : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (k : ℕ)
    (hpair : ∀ (r : ℕ) (c : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)), k + r = 2 * TopologicalSpace.dim Y.over.left →
      B x (DirectSum.of (fun k : ℕ => ↥((TopCat.of
        (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)) r c) =
        0) : x k = 0 := by
  have hzero : B (DirectSum.of (fun k : ℕ => ↥((TopCat.of
        (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)) k
        (x k)) = 0 := by
    refine LinearMap.ext fun y => ?_
    rw [LinearMap.zero_apply]
    refine DirectSum.induction_on y (map_zero _) (fun r c => ?_)
      (fun y₁ y₂ h₁ h₂ => by rw [map_add, h₁, h₂, add_zero])
    by_cases hkr : k + r = 2 * TopologicalSpace.dim Y.over.left
    · refine Eq.trans ?_ (hpair r c hkr)
      conv_rhs => rw [← DirectSum.sum_support_of x]
      rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single k]
      · intro j _ hj
        exact bulkPairing_eq_zero_of_degree_ne Y B cor hIn j r (x j) c (by omega)
      · intro hkx
        rw [DFinsupp.notMem_support_iff.mp hkx, map_zero, map_zero, LinearMap.zero_apply]
    · exact bulkPairing_eq_zero_of_degree_ne Y B cor hIn k r (x k) c hkr
  have h1 := B.injective (hzero.trans (map_zero B).symm)
  have h2 := congrFun (congrArg DFunLike.coe h1) k
  rwa [DirectSum.of_eq_same, DirectSum.zero_apply] at h2

/-- The coefficients of the ordinary fundamental solution on a homogeneous basis are homogeneous of
the degree given by the virtual dimension. -/
theorem basisSolution_mem
    {N : ℕ} (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ) (hb : ∀ t, ∃ c, b t = DirectSum.of _ (deg t) c)
    (t : Fin N) (d : effectiveNumericalCurveClasses Y.structureMap) (P : Fin N →₀ ℕ) (j : ℕ) :
    basisSolution Y B cor b deg t (d, P) j ∈ integerDegreePart ℂ
      (fun k : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k))
      ((deg t : ℤ) + 2 * j - 2 * numericalTangentFirstChernDegree (k := Complex) (X := Y.over.left)
        (TopologicalSpace.dim Y.over.left) d - P.sum fun i n => (n : ℤ) * (2 - (deg i : ℤ))) := by
  rw [basisSolution_def]
  dsimp only
  obtain - | k := j
  · rw [genusZeroFundamentalSolution_zero]
    split_ifs with h
    · obtain ⟨c, hc⟩ := hb t
      have h1 := of_mem_integerDegreePart (R := ℂ) (V := fun k : ℕ => ↥((TopCat.of
        (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k))
        (deg t) c
      have h2 : ((deg t : ℤ) + 2 * ((0 : ℕ) : ℤ) -
          2 * numericalTangentFirstChernDegree (k := Complex) (X := Y.over.left)
          (TopologicalSpace.dim Y.over.left) d - P.sum fun i n => (n : ℤ) * (2 - (deg i : ℤ))) =
          deg t := by
        have h0 : (numericalTangentFirstChernDegree (k := Complex) (X := Y.over.left)
            (TopologicalSpace.dim Y.over.left))
            (0 : effectiveNumericalCurveClasses Y.structureMap) = 0 := map_zero _
        rw [h.1, h.2, Finsupp.sum_zero_index, h0]
        simp
      rw [h2, hc]
      exact h1
    · exact zero_mem _
  · rw [genusZeroFundamentalSolution_succ]
    by_cases h : d = 0 ∧ P = 0
    · rw [ite_eq_left h]
      exact zero_mem _
    rw [ite_eq_right h]
    refine Submodule.smul_mem _ _ (mem_integerDegreePart.mpr fun n hn => ?_)
    by_contra hne
    refine hn (component_eq_zero_of_pairing Y B cor hIn _ n fun r c hnr => ?_)
    rw [LinearEquiv.apply_symm_apply]
    let ev : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ := DirectSum.of (fun k : ℕ => ↥((TopCat.of
        (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)) r c
    have hmap := descendantBulkCoefficient_map
      ((LinearMap.applyₗ (R := ℂ) (M₂ := ℂ) ev).restrictScalars ℚ)
      (fun j => decide (deg j % 2 = 1)) P (fun word => cor d k (b t :: word.map b))
    refine hmap.trans (descendantBulkCoefficient_eq_zero_of_forall_evaluate_eq_zero _ _ _
      fun word hword => ?_)
    show cor d k (b t :: word.map b) ev = 0
    have hlist : b t :: word.map (⇑b) = List.ofFn (Fin.cons (b t)
        (fun j : Fin word.length => b word[(j : ℕ)]) :
          Fin (word.length + 1) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) := by
      rw [List.ofFn_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [List.ofFn_getElem_eq_map]
    rw [hlist]
    refine cor_eq_zero_of_homogeneous_degree_ne Y B cor hIn d k (word.length + 1)
      (Fin.cons (deg t) (fun j : Fin word.length => deg word[(j : ℕ)]) :
        Fin (word.length + 1) → ℕ) _ (Fin.cases (hb t) fun j => hb _) r c fun hdeg => hne ?_
    have hw : (word.map fun j => 2 - (deg j : ℤ)).sum =
        P.sum fun j n => (n : ℤ) * (2 - (deg j : ℤ)) := by
      have hperm : List.Perm word P.toMultiset.toList :=
        List.mem_permutations.mp (List.mem_toFinset.mp hword)
      rw [(hperm.map _).sum_eq, ← word_weight_sum, ← Multiset.sum_coe, ← Multiset.map_coe,
        Multiset.coe_toList]
    rw [← Fin.sum_univ_fun_getElem, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hw
    rw [← hw]
    rw [Fin.sum_univ_succ] at hdeg
    simp only [Fin.cons_zero, Fin.cons_succ] at hdeg
    push_cast at hdeg ⊢
    have hnr' : (n : ℤ) + r = 2 * TopologicalSpace.dim Y.over.left := by exact_mod_cast hnr
    linarith

end HodgeAtoms
