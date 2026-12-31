module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».concept.polarized_degree
import all HodgeAtoms.Nodes.«def».concept.polarized_degree
public import HodgeAtoms.Nodes.«def».concept.bihomogeneous_hilbert_polynomial
import HodgeAtoms.Nodes.«def».concept.bihomogeneous_hilbert_polynomial.api
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace HodgeAtoms

/-- An affine first difference of the Euler characteristics of line-bundle powers gives
a quadratic Hilbert polynomial whose normalized leading coefficient is the slope. -/
@[blueprint "polarized_degree_of_affine_euler_difference"]
theorem isPolarizedDegree_of_affine_euler_difference
    (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
    [IsGrothendieckProjective (X ↘ Spec (.of k))] (L : InvertibleSheaf X)
    (q : ℕ) (b e : ℤ) (hO : SheafOfModules.IsCoherent (InvertibleSheaf.trivial X).obj)
    (hfin : ∀ m j : ℕ, FiniteDimensional k (Cohomology (TauCeti.tensorPow L m).obj j))
    (hvan : ∀ m j : ℕ, q ≤ j → Subsingleton (Cohomology (TauCeti.tensorPow L m).obj j))
    (hdiff : ∀ m : ℕ,
      Scheme.Modules.eulerCharBelow k X (TauCeti.tensorPow L (m + 1)).obj q -
        Scheme.Modules.eulerCharBelow k X (TauCeti.tensorPow L m).obj q = b + (m + 1 : ℤ) * e) :
    IsPolarizedDegree k X L 2 e := by
  classical
  let χ (m : ℕ) : ℤ := Scheme.Modules.eulerCharBelow k X (TauCeti.tensorPow L m).obj q
  let Q (t : ℚ) : ℚ := (χ 0 : ℚ) + ((b : ℚ) + (e : ℚ) / 2) * t + (e : ℚ) / 2 * t^2
  have hQ (m : ℕ) : (χ m : ℚ) = Q (m : ℚ) := by
    induction m with
    | zero => simp [Q]
    | succ m ih =>
      have step : (χ (m + 1) : ℚ) - (χ m : ℚ) =
          (b : ℚ) + ((m : ℚ) + 1) * (e : ℚ) := by exact_mod_cast hdiff m
      rw [Nat.cast_succ]
      dsimp only [Q] at ih ⊢
      linear_combination step + ih
  let P : MvPolynomial (Fin 2) ℚ :=
    MvPolynomial.monomial 0 (χ 0 : ℚ) +
    MvPolynomial.monomial (Finsupp.single 0 1) ((b : ℚ) + (e : ℚ) / 2) +
    MvPolynomial.monomial (Finsupp.single 0 2) ((e : ℚ) / 2)
  refine ⟨P, ?_, ?_, ?_⟩
  · apply hasBihomogeneousHilbertPolynomial_of_trivial_twist k X L P 0 q hO
      (fun m _ j => hfin m j) (fun m _ j hj => hvan m j hj)
    intro m _ n _
    simpa [P, Q, χ, add_mul, MvPolynomial.eval_monomial, Finsupp.prod_single_index] using (hQ m).symm
  · intro m hm
    by_contra! h
    have hn (j : ℕ) (hj : j ≤ 2) : Finsupp.single (0 : Fin 2) j ≠ m := by
      intro heq
      have ht := DFunLike.congr_fun heq 0
      simp only [Finsupp.single_eq_same] at ht
      omega
    have hz : (0 : Fin 2 →₀ ℕ) ≠ m := by simpa using hn 0 (by decide)
    exact (MvPolynomial.mem_support_iff.mp hm) (by
      simp only [P, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        MvPolynomial.coeff_monomial, ite_eq_right hz,
        ite_eq_right (hn 1 (by decide)), ite_eq_right (hn 2 le_rfl), add_zero])
  · have hz : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 2 := by
      intro h
      have h0 := DFunLike.congr_fun h 0
      norm_num at h0
    have ho : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 0 2 := by
      intro h
      have h0 := DFunLike.congr_fun h 0
      norm_num at h0
    simp only [P, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      MvPolynomial.coeff_monomial, ite_eq_right hz, ite_eq_right ho,
      ite_true, add_zero, zero_add]
    norm_num [Nat.factorial] <;> ring

/-- Unpacking a polarized degree: the witnessing Hilbert polynomial, its support bound
and its normalized leading coefficient. -/
theorem IsPolarizedDegree.exists_polynomial
    (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
    [IsGrothendieckProjective (X ↘ Spec (.of k))] (L : InvertibleSheaf X) (d : ℕ) (e : ℤ)
    (h : IsPolarizedDegree k X L d e) :
    ∃ P : MvPolynomial (Fin 2) ℚ,
      HasBihomogeneousHilbertPolynomial k X (InvertibleSheaf.trivial X).obj L
        (InvertibleSheaf.trivial X) P ∧
      (∀ m ∈ P.support, m 0 ≤ d) ∧
      (e : ℚ) = (d.factorial : ℚ) * P.coeff (Finsupp.single 0 d) :=
  h

end HodgeAtoms
