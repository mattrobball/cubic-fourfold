module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.pseudofunctor_shrink_homs
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.Data.Fintype.Order
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_unlift_strong_trans
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_unlift_strong_trans.liftUnliftStrongTransAppIso

public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A map from a pseudofunctor on the opposite category of all schemes in universe `u` with
locally small fibres to the universe lift of an fppf stack in groupoids descends along the
equivalence that shrinks the hom types. -/
@[blueprint "locally_small_stack_model_descent"]
theorem locallySmallStackModel_descent
    (E : Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat.{u + 1, u + 1})
    [∀ b, LocallySmall.{u} (E.obj b)]
    {X : TauCeti.AlgebraicGeometry.StackInGroupoids.{u}}
    (π : E ⟶ X.toSchPseudofunctor.comp catULift.{u + 1})
    (e : Bicategory.Equivalence ((Pseudofunctor.shrinkHoms.{u} E).comp catULift.{u + 1}) E) :
    ∃ (π' : (Pseudofunctor.shrinkHoms.{u} E) ⟶ X.toSchPseudofunctor),
      Nonempty (e.hom ≫ π ≅ liftStrongTrans π') := by
  let η := e.hom ≫ π
  refine ⟨unliftStrongTrans η, ?_⟩
  refine ⟨Pseudofunctor.StrongTrans.isoMk
    (fun a => liftUnliftStrongTransAppIso η a) ?_⟩
  intro a b f
  exact liftUnliftStrongTransAppIso_naturality η f

end HodgeAtoms.Stack
