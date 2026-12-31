module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_cycles_scheme

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- For a scheme `U` and an integer `n`, the canonical additive group homomorphism
`Z_n(h_U) →+ Chow.cyclesOfDimension U n` sending an `n`-cycle `α` on `h_U` to `y ↦ α(φ(y))`,
where `φ : U → |h_U|` is the map given by the identity morphism of `h_U`. -/
@[blueprint "stack_cycles_scheme_hom"]
def cyclesSchemeStackHom (U : Scheme.{u}) (n : ℤ) :
    cyclesOfDimension (schemeStack U) n →+ Chow.cyclesOfDimension U n where
  toFun α :=
    ⟨⟨fun y =>
        (α : Function.locallyFinsuppWithin (Set.univ : Set (StackPoints (schemeStack U))) ℤ)
          (StackPoints.ofScheme
            (Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor) y),
      by
        obtain ⟨e, he⟩ := exists_addEquiv_cyclesOfDimension_schemeStack U n
        have hEq : (fun y : U =>
            (α : Function.locallyFinsuppWithin (Set.univ : Set (StackPoints (schemeStack U))) ℤ)
              (StackPoints.ofScheme
                (Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor) y)) =
            (e α : AlgebraicCycle U ℤ) := by
          funext y
          exact (he α y).symm
        rw [hEq]
        exact (e α : AlgebraicCycle U ℤ).supportWithinDomain',
      by
        obtain ⟨e, he⟩ := exists_addEquiv_cyclesOfDimension_schemeStack U n
        have hEq : (fun y : U =>
            (α : Function.locallyFinsuppWithin (Set.univ : Set (StackPoints (schemeStack U))) ℤ)
              (StackPoints.ofScheme
                (Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor) y)) =
            (e α : AlgebraicCycle U ℤ) := by
          funext y
          exact (he α y).symm
        rw [hEq]
        exact (e α : AlgebraicCycle U ℤ).supportLocallyFiniteWithinDomain'⟩,
    by
      obtain ⟨e, he⟩ := exists_addEquiv_cyclesOfDimension_schemeStack U n
      convert (e α).2 using 1
      ext y
      exact (he α y).symm⟩
  map_zero' := by
    apply Subtype.ext
    ext y
    rfl
  map_add' α₁ α₂ := by
    apply Subtype.ext
    ext y
    rfl

end HodgeAtoms.Stack
