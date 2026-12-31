module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.ordinary_novikov_potential_formal_ruling.word_extension
import HodgeAtoms.Nodes.change.ordinary_novikov_potential_formal_ruling.ambient_bulk
import HodgeAtoms.Nodes.change.ordinary_novikov_potential_formal_ruling.ambient_truncation
import HodgeAtoms.Nodes.change.ordinary_novikov_potential_formal_ruling.finite_monomial
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.api
import Mathlib.Algebra.Module.LinearMap.Rat
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Ring.Int.Parity

public section
namespace HodgeAtoms.FormalRuling
open QRR
open HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.zero_origin_inverse

/-- At any open quotient where the point becomes finite, the limit of the
ordered bulk series with a fixed suffix reduces to its finite word evaluation. -/
theorem bulk_suffix_mod_open {I A : Type*} [LinearOrder I] [Ring A] [Algebra ℂ A]
    [Module ℚ A] [SupercommutativeRing A] [TopologicalSpace A] [ContinuousSub A]
    (hc : ∀ c : ℂ, algebraMap ℂ A c ∈ SupercommutativeRing.grading (A := A) (0, 0))
    (deg : I → ℕ) (wt : ℕ ×ₗ I → ℤ) (z : ℤ) (C : List (ℕ ×ₗ I) → A)
    (hC : ∀ w, C w ∈ SupercommutativeRing.grading (A := A) (z - (w.map wt).sum, 0))
    (hsym : ∀ l x y r, C (l ++ x :: y :: r) =
      (if Odd (letterDeg deg x) ∧ Odd (letterDeg deg y) then (-1 : ℤ) else 1) •
        C (l ++ y :: x :: r))
    (t : ℕ ×ₗ I → A) (u : List (ℕ ×ₗ I)) {x : A}
    (hx : HasSum (fun μ : (ℕ ×ₗ I) →₀ ℕ =>
      descendantBulkCoefficient (fun j => decide (Odd (letterDeg deg j))) μ
        (fun w => C (w ++ u)) * ((μ.support.sort (· ≤ ·)).map fun j => t j ^ μ j).prod) x)
    (J : Ideal A) [J.IsTwoSided] (ho : IsOpen (J : Set A))
    [Algebra ℂ (A ⧸ J)] [Module ℚ (A ⧸ J)]
    {P : ZMod 2 → AddSubgroup (A ⧸ J)} (hP : IsSuperParity P)
    {s : Finset (ℕ ×ₗ I)} {K : ℕ}
    (ht : FinitePoint P deg s K (fun j => Ideal.Quotient.mk J (t j))) :
    Ideal.Quotient.mk J x = wordEval deg (fun w => Ideal.Quotient.mk J (C w)) s K
      (fun j => Ideal.Quotient.mk J (t j)) u := by
  let f := Ideal.Quotient.mk J
  let odd := fun j => decide (Odd (letterDeg deg j))
  have symm' : ∀ l a b r, f (C (l ++ a :: b :: r)) =
      (if Odd (letterDeg deg a) ∧ Odd (letterDeg deg b) then (-1 : ℤ) else 1) •
        f (C (l ++ b :: a :: r)) := by
    intro l a b r
    rw [hsym, map_zsmul]
  have supp (μ : (ℕ ×ₗ I) →₀ ℕ)
      (hn : descendantBulkCoefficient odd μ (fun w => C (w ++ u)) *
        ((μ.support.sort (· ≤ ·)).map fun j => t j ^ μ j).prod ∉ J) :
      μ.support ⊆ s ∧ μ.degree ≤ K := by
    have h := ht.monomial_support_degree μ
    refine (h ?_).imp_right Nat.le_of_lt
    intro hz
    apply hn
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_mul, map_list_prod, List.map_map]
    simp only [Function.comp_def, map_pow, hz, mul_zero]
  rw [ambient_word_sum_mod_open hx J ho s K supp,
    wordEval_bulk_ambient hP deg _ symm' s K _ ht.mem u]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun μ _ => ?_
  rw [even_weight_central (bulk_suffix_weight hc odd wt z C hC u μ),
    map_mul, map_list_prod, List.map_map]
  simp only [Function.comp_def, map_pow]
  exact congrArg (_ * ·) (descendantBulkCoefficient_map f.toAddMonoidHom.toRatLinearMap
    odd μ (fun w => C (w ++ u)))

end HodgeAtoms.FormalRuling
