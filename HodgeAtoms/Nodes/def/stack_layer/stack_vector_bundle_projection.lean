module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_finite_locally_free_module
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids

public section

open CategoryTheory TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

/-- A stack map is a rank-`r` vector bundle projection when its total category over the
base identifies with the sections of a finite locally free module of rank `r`. -/
@[blueprint "stack_vector_bundle_projection"]
def IsStackVectorBundleProjection {V Y : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom V Y) (r : ℕ) : Prop :=
  ∃ E : StackFiniteLocallyFreeModule Y,
    (∀ x : Y.toSchPseudofunctor.CoGrothendieck, ∀ t : x.base, (E.pullback x).rank t = r) ∧
    let Sec := E.carrier.val.presheaf ⋙ forget AddCommGrpCat
    ∃ e : V.toSchPseudofunctor.CoGrothendieckᵒᵖ ≌ Sec.Elements,
      e.functor ⋙ Functor.Elements.π Sec = (Pseudofunctor.CoGrothendieck.map f).op

end HodgeAtoms.Stack
