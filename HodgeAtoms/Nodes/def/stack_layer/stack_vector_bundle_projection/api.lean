module

public import HodgeAtoms.Nodes.«def».stack_layer.stack_vector_bundle_projection
import all HodgeAtoms.Nodes.«def».stack_layer.stack_vector_bundle_projection
public import HodgeAtoms.Nodes.«def».stack_finite_locally_free_module

public section

open CategoryTheory TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Unfolding characterization of `IsStackVectorBundleProjection`. -/
theorem IsStackVectorBundleProjection.iff {V Y : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom V Y) (r : ℕ) :
    IsStackVectorBundleProjection f r ↔
      ∃ E : StackFiniteLocallyFreeModule Y,
        (∀ x : Y.toSchPseudofunctor.CoGrothendieck, ∀ t : x.base, (E.pullback x).rank t = r) ∧
        let Sec := E.carrier.val.presheaf ⋙ forget AddCommGrpCat
        ∃ e : V.toSchPseudofunctor.CoGrothendieckᵒᵖ ≌ Sec.Elements,
          e.functor ⋙ Functor.Elements.π Sec = (Pseudofunctor.CoGrothendieck.map f).op :=
  by rfl

end HodgeAtoms.Stack
