module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_polynomial
public import HodgeAtoms.Nodes.«def».iritani.homogeneous_parameter_translation
public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.Equiv

public noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace HodgeAtoms

/-- Two additive maps from the Borel cohomology ring of a space with trivial torus action to the
homogeneous parameter localization are equal if they agree on the ordinary-to-Borel images of
ordinary classes in degrees up to `2 * N`, have the same equivariant parameter action, and
ordinary cohomology vanishes above degree `2 * N`. -/
@[blueprint "HodgeAtoms.trivialAction_integral_ext"]
theorem trivialAction_integral_ext
    (F : Type) [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
    (htriv : ∀ (t : ℂˣ) (x : F), t • x = x)
    (f g : BorelCohomologyRing F ℂ → HomogeneousParameterLocalization ℂ)
    (hf_add : ∀ x y, f (x + y) = f x + f y)
    (hg_add : ∀ x y, g (x + y) = g x + g y)
    (t : HomogeneousParameterLocalization ℂ)
    (hf_lam : ∀ a, f (borelLambda F ℂ * a) = t * f a)
    (hg_lam : ∀ a, g (borelLambda F ℂ * a) = t * g a)
    (N : ℕ)
    (hzero : ∀ x : OrdinaryCohomologyRing F ℂ, ∀ k : ℕ, 2 * N < k → x k = 0)
    (hagree : ∀ (k : ℕ), k ≤ 2 * N →
      ∀ a : (TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k,
        f (ordinaryToBorelCohomology F htriv
          (DirectSum.of (fun n : ℕ =>
            ((TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type))
              k a)) =
        g (ordinaryToBorelCohomology F htriv
          (DirectSum.of (fun n : ℕ =>
            ((TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type))
              k a))) :
    ∀ c : BorelCohomologyRing F ℂ, f c = g c := by
  let O : ℕ → Type := fun n =>
    ((TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)
  let e := borelTrivialActionPolynomialEquiv F htriv
  have hspec := borelTrivialActionPolynomialEquiv_spec F htriv
  have hf_zero : f 0 = 0 := by
    have h := hf_add 0 0
    rw [add_zero] at h
    exact (add_left_cancel (a := f 0) (by rw [add_zero]; exact h)).symm
  have hg_zero : g 0 = 0 := by
    have h := hg_add 0 0
    rw [add_zero] at h
    exact (add_left_cancel (a := g 0) (by rw [add_zero]; exact h)).symm
  have hC0 : f (e (Polynomial.C 0)) = g (e (Polynomial.C 0)) := by
    rw [Polynomial.C_0, map_zero, hf_zero, hg_zero]
  have hC_of : ∀ (k : ℕ) (a : O k),
      f (e (Polynomial.C (DirectSum.of O k a))) =
        g (e (Polynomial.C (DirectSum.of O k a))) := by
    intro k a
    by_cases hk : k ≤ 2 * N
    · have h1 : e (Polynomial.C (DirectSum.of O k a)) =
          ordinaryToBorelCohomology F htriv (DirectSum.of O k a) := hspec.1 _
      rw [h1]
      exact hagree k hk a
    · have hk' : 2 * N < k := Nat.lt_of_not_le hk
      have ha : a = 0 := by
        have hz := hzero (DirectSum.of O k a) k hk'
        rwa [DirectSum.of_eq_same] at hz
      have hof : DirectSum.of O k a = 0 := by
        rw [ha, map_zero]
      rw [hof, hC0]
  have hC : ∀ a : OrdinaryCohomologyRing F ℂ,
      f (e (Polynomial.C a)) = g (e (Polynomial.C a)) := by
    intro a
    induction a using DirectSum.induction_on with
    | zero => exact hC0
    | of k a => exact hC_of k a
    | add x y hx hy =>
      calc
        f (e (Polynomial.C (x + y)))
            = f (e (Polynomial.C x + Polynomial.C y)) := by rw [Polynomial.C_add]
        _ = f (e (Polynomial.C x) + e (Polynomial.C y)) := by rw [e.map_add]
        _ = f (e (Polynomial.C x)) + f (e (Polynomial.C y)) := hf_add _ _
        _ = g (e (Polynomial.C x)) + g (e (Polynomial.C y)) := by rw [hx, hy]
        _ = g (e (Polynomial.C x) + e (Polynomial.C y)) := (hg_add _ _).symm
        _ = g (e (Polynomial.C x + Polynomial.C y)) := by rw [e.map_add]
        _ = g (e (Polynomial.C (x + y))) := by rw [Polynomial.C_add]
  have hmono : ∀ (n : ℕ) (a : OrdinaryCohomologyRing F ℂ),
      f (e (Polynomial.C a * Polynomial.X ^ n)) =
        g (e (Polynomial.C a * Polynomial.X ^ n)) := by
    intro n
    induction n with
    | zero =>
      intro a
      simpa using hC a
    | succ n ih =>
      intro a
      have hp : Polynomial.C a * Polynomial.X ^ (n + 1) =
          Polynomial.X * (Polynomial.C a * Polynomial.X ^ n) := by
        rw [pow_succ, (Polynomial.commute_X (Polynomial.C a * Polynomial.X ^ n)).eq, mul_assoc]
      rw [hp, e.map_mul, hspec.2, hf_lam, hg_lam]
      rw [ih a]
  have hpoly : ∀ p : Polynomial (OrdinaryCohomologyRing F ℂ),
      f (e p) = g (e p) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [e.map_add, hf_add, hg_add, hp, hq]
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      exact hmono n a
  intro c
  obtain ⟨p, hp⟩ := e.surjective c
  rw [← hp]
  exact hpoly p

end HodgeAtoms
