module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cleared_fiber.api

public section
open AlgebraicTopology.Singular
namespace HodgeAtoms

/-- To obtain every sufficiently large shift of a Laurent stage comparison,
test a polynomial representative once, allowing an auxiliary character power.
For a given output degree only finitely many lower degrees need to stabilize. -/
theorem bigJFixed_raise_shift
    (A : ℕ → Type*) (good : ∀ s, A s → Prop)
    (f : ∀ s, A s → OrdinaryCohomologyRing (borelApproximation PUnit.{1} s) ℂ)
    (u : LaurentPolynomial ℂ) (bound : ℕ)
    (test : ∀ (r : ℕ), bound ≤ r → ∀ q : Polynomial ℂ,
      Polynomial.toLaurent q = LaurentPolynomial.T r * u →
      ∃ a : ℕ, ∀ j : ℕ, ∃ N, ∀ s : ℕ, N ≤ s → ∀ z : A s, good s z →
        (borelStageRestriction PUnit.{1} s (Polynomial.aeval (R := ℂ) (borelLambda PUnit ℂ)
          (Polynomial.X ^ a * q))) j =
        (borelStageRestriction PUnit.{1} s (Polynomial.aeval (R := ℂ) (borelLambda PUnit ℂ)
          (Polynomial.X ^ (a+r))) * f s z) j) :
    ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
      ∃ q : Polynomial ℂ, Polynomial.toLaurent q = LaurentPolynomial.T r * u ∧
      ∀ j : ℕ, ∃ N, ∀ s : ℕ, N ≤ s → ∀ z : A s, good s z →
        (borelStageRestriction PUnit.{1} s (Polynomial.aeval (R := ℂ) (borelLambda PUnit ℂ) q)) j =
        (borelStageRestriction PUnit.{1} s (Polynomial.aeval (R := ℂ) (borelLambda PUnit ℂ)
          (Polynomial.X ^ r)) * f s z) j := by
  classical
  have shift : ∀ (m : ℕ) (p : Polynomial ℂ),
      Polynomial.toLaurent p = LaurentPolynomial.T m * u →
      ∀ t : ℕ, Polynomial.toLaurent (Polynomial.X ^ t * p) = LaurentPolynomial.T (↑(t+m)) * u := by
    intro m p hp t
    rw [map_mul, Polynomial.toLaurent_X_pow, hp, Nat.cast_add, LaurentPolynomial.T_add, mul_assoc]
  obtain ⟨m,p,hp⟩ := LaurentPolynomial.exists_T_pow u
  rw [mul_comm] at hp
  let b := bound + m
  let q := Polynomial.X ^ bound * p
  have hq : Polynomial.toLaurent q = LaurentPolynomial.T b * u := shift m p hp bound
  obtain ⟨a,h⟩ := test b (Nat.le_add_right _ _) q hq
  refine ⟨a+b, fun r hr => ?_⟩
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hr
  rw [add_comm] at ht
  subst r
  refine ⟨Polynomial.X ^ t * (Polynomial.X ^ a * q), shift _ _ (shift b q hq a) t, ?_⟩
  intro j
  choose N hN using h
  refine ⟨(Finset.range (j+1)).sup N, ?_⟩
  intro s hs z hz
  rw [map_mul, borelStageRestriction_mul]
  conv_rhs => rw [pow_add, map_mul, borelStageRestriction_mul, mul_assoc]
  apply bigJFixed_low_mul
  intro i hi
  exact hN i s ((Finset.le_sup (f := N) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))).trans hs) z hz

end HodgeAtoms
