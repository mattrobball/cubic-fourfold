module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.Span.Defs
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.cohomology_cup_algebra

@[expose] public section

open CategoryTheory MonoidalCategory

universe u

namespace HodgeAtoms

/-- For singular cohomology of a space `X` over a field `K` (Tau Ceti's
`TopCat.singularCohomology` with coefficients `ModuleCat.of K K`; the field is implicit and
inferred from the class) and a degree-two class `P`, the powers `Pᵃ ∈ H^{2a}(X; K)`:
`P⁰` is the unit class (the class of the constant `0`-cocycle `1`) and `P^{a+1} = Pᵃ ⌣ P` is the
Tau Ceti cup product `TopCat.singularCup`; in the graded cohomology ring
`singularCohomologyGSemiring` the homogeneous element `Pᵃ` is the `a`-th power of `P`; and each
power spans the line `K · Pᵃ ⊆ H^{2a}(X; K)`. Graded commutativity of the cup product is
`TopCat.singularCup_gradedComm`. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.cup_power"]
noncomputable def singularCohomologyCupPower (X : TopCat.{u}) {K : Type u} [Field K] :
    let H : ℕ → Type u := fun n ↦ X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n
    ∀ P : H 2,
      { power : ∀ a : ℕ, H (2 * a) //
        power 0 = (X.singularCochainComplex (ModuleCat.of K K) K (ModuleCat.of K K)).homologyπ 0
          (X.constSingularCocycle K (𝟙 _)) ∧
        (∀ a : ℕ, power (a + 1) =
          X.singularCup K (λ_ _).inv (λ_ _).hom (2 * a) 2 (2 * (a + 1)) (by ring) (power a) P) ∧
        (∀ a : ℕ, DirectSum.of H (2 * a) (power a) = DirectSum.of H 2 P ^ a) ∧
        (∀ a : ℕ, ∃ line : Submodule K (H (2 * a)),
          line = Submodule.span K {power a}) } := by
  classical
  intro H P
  let power : ∀ a : ℕ, H (2 * a) := fun a ↦
    Nat.rec ((X.singularCochainComplex (ModuleCat.of K K) K (ModuleCat.of K K)).homologyπ 0
      (X.constSingularCocycle K (𝟙 _)))
      (fun a previous ↦ X.singularCup K (λ_ _).inv (λ_ _).hom (2 * a) 2 (2 * (a + 1)) (by ring)
        previous P) a
  refine ⟨power, rfl, fun _ ↦ rfl, ?_, fun a ↦ ⟨Submodule.span K {power a}, rfl⟩⟩
  intro a
  induction a with
  | zero => exact ((singularCohomologyCupAlgebra X K).2.1).symm.trans (pow_zero _).symm
  | succ a ih =>
    rw [pow_succ, ← ih, (singularCohomologyCupAlgebra X K).1]
    rfl

end HodgeAtoms
