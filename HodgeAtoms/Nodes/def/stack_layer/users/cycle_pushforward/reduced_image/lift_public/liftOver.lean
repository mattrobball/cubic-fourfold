module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.lift_comp_inclusion

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u



/-- For closed substacks `W` of `X` and `V` of `Y` and a morphism `p : X ⟶ Y` over `B` sending every
object of `W` into `V`, the morphism `W ⟶ V` over `B` given by `p`. -/
def ClosedSubstack.liftOver {B : Scheme.{u}} {X Y : StackOver B} (W : ClosedSubstack X.X)
    (V : ClosedSubstack Y.X) (p : StackOver.Hom X Y)
    (h : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (w : W.toStack.toSchPseudofunctor.obj T),
      V.objects.prop T (((Pseudofunctor.StrongTrans.vcomp (W.inclusionOver X).left p.left).app
        T).toFunctor.obj w)) :
    StackOver.Hom (W.toStackOver X) (V.toStackOver Y) :=
  Over.homMk (V.lift (Pseudofunctor.StrongTrans.vcomp (W.inclusionOver X).left p.left) h) (by
    have key : ∀ {a b c d e : StackInGroupoids.{u}} (f : a ⟶ b) (g : b ⟶ c) (l : a ⟶ e)
        (m : e ⟶ c) (t : c ⟶ d) (s : e ⟶ d), f ≫ g = l ≫ m → m ≫ t = s →
        f ≫ g ≫ t = l ≫ s := by
      intro a b c d e f g l m t s h1 h2
      rw [← Category.assoc, h1, Category.assoc, h2]
    exact key (V.lift (Pseudofunctor.StrongTrans.vcomp (W.inclusionOver X).left p.left) h)
      (V.inclusionOver Y).left (W.inclusionOver X).left p.left Y.toBase X.toBase
      (V.lift_comp_inclusion _ h) (Over.w p))

end HodgeAtoms.Stack
