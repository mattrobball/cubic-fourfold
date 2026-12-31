module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGAlgebra

@[expose] public section

open CategoryTheory MonoidalCategory

universe u

namespace HodgeAtoms

/-- The total singular cohomology `⨁ₙ Hⁿ(X; k)` of a space `X` with coefficients in a commutative
ring `k` (Tau Ceti's `TopCat.singularCohomology` with coefficients `ModuleCat.of k k`) is an
associative unital graded `k`-algebra, the one of `singularCohomologyGSemiring`, in which the
product of homogeneous classes `a ∈ Hᵖ`, `b ∈ H^q` is their Tau Ceti cup product
`TopCat.singularCup` in `H^{p+q}`, the unit is the class of the constant `0`-cocycle with value
`1`, and `r ∈ k` is `r` times the unit. Bilinearity, associativity and the unit laws of the cup
product are `TopCat.singularCup` (bilinear), `TopCat.singularCup_assoc` and
`TopCat.singularCup_constSingularCocycle_left/right`. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.cup_power.cohomology_cup_algebra"]
theorem singularCohomologyCupAlgebra (X : TopCat.{u}) (k : Type u) [CommRing k] :
    let H : ℕ → Type u := fun n ↦ X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n
    let one : H 0 := (X.singularCochainComplex (ModuleCat.of k k) k (ModuleCat.of k k)).homologyπ 0
      (X.constSingularCocycle k (𝟙 _))
    (∀ (p q : ℕ) (a : H p) (b : H q),
      DirectSum.of H p a * DirectSum.of H q b =
        DirectSum.of H (p + q) (X.singularCup k (λ_ _).inv (λ_ _).hom p q (p + q) rfl a b)) ∧
    (1 : DirectSum ℕ H) = DirectSum.of H 0 one ∧
    (∀ r : k, algebraMap k (DirectSum ℕ H) r = DirectSum.of H 0 (r • one)) :=
  ⟨fun _ _ a b ↦ DirectSum.of_mul_of (A := fun n : ℕ ↦
      X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n) a b,
    DirectSum.one_def (A := fun n : ℕ ↦
      X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n),
    fun r ↦ DirectSum.algebraMap_apply (A := fun n : ℕ ↦
      X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n) (R := k) r⟩

end HodgeAtoms
