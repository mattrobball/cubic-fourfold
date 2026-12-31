module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme_hom
import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme_hom.api

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Any additive group homomorphism `CH_n(h_U) →+ Chow.ChowGroup U n` sending the class of each
`n`-cycle `α` on `h_U` to the class of every `n`-cycle `β` on `U` with `β(y) = α(φ(y))`, where
`φ : U → |h_U|` is the map given by the identity morphism of `h_U`, equals the canonical
comparison homomorphism `chowGroupSchemeStackHom`. -/
@[blueprint "stack_chow_scheme_hom_unique"]
theorem chowGroupSchemeStackHom_eq_of_compat (k : Type u) [Field k] (U : Scheme.{u})
    [U.Over (Spec (.of k))] [LocallyOfFiniteType (U ↘ Spec (.of k))] [IsLocallyNoetherian U]
    (n : ℤ) (e : ChowGroup (schemeStack U) n →+ Chow.ChowGroup U n)
    (he : ∀ (α : cyclesOfDimension (schemeStack U) n) (β : Chow.cyclesOfDimension U n),
      (∀ y : U, (β : AlgebraicCycle U ℤ) y =
        (α : Function.locallyFinsuppWithin (Set.univ : Set (StackPoints (schemeStack U))) ℤ)
          (StackPoints.ofScheme
            (Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor) y)) →
      e (ChowGroup.cycleClass α) = Chow.cycleClass β) :
    e = chowGroupSchemeStackHom k U n := by
  apply AddMonoidHom.ext
  intro x
  refine ChowGroup.induction_on x fun α => ?_
  rw [chowGroupSchemeStackHom_cycleClass]
  exact he α (cyclesSchemeStackHom U n α) (fun _ => rfl)

end HodgeAtoms.Stack
