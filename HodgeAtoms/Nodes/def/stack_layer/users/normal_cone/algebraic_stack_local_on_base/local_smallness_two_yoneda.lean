module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
import TauCeti.AlgebraicGeometry.Stack.Yoneda

@[expose] public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Two-Yoneda: every object `p` of the fibre of a stack `X` over a scheme `S` is presented by a
strong transformation `t : h_S ⟶ X` whose component at a test scheme `T`, evaluated at the
object `τ : T ⟶ S`, is isomorphic to the pullback of `p` along `τ`. -/
@[blueprint "local_smallness_two_yoneda"]
theorem twoYoneda_exists {X : StackInGroupoids.{u}} {S : Scheme.{u}}
    (p : (X.toSchPseudofunctor.obj ⟨op S⟩)) :
    ∃ t : StackInGroupoids.Hom (schemeStack S) X,
      ∀ (T : Scheme.{u}) (τ : T ⟶ S),
        Nonempty ((((liftStrongTrans t).app ⟨op T⟩).toFunctor.obj
            (⟨⟨τ⟩⟩ : ULift.{u + 1} (Discrete ((yoneda.obj S).obj (op T))))) ≅
          (((X.toSchPseudofunctor.comp catULift.{u + 1}).map τ.op.toLoc).toFunctor.obj p)) := by
  refine ⟨Pseudofunctor.yonedaPullbackObj X.toSchPseudofunctor S p, fun T τ => ?_⟩
  exact ⟨Iso.refl _⟩

end HodgeAtoms.Stack
