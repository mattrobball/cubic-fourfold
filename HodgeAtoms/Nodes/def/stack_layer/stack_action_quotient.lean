module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.def.stack_layer.stack_action_quotient_projected
public import HodgeAtoms.Nodes.«def».stack_layer.fibered_category_pseudofunctor_public.fiberedCategory_hasPseudofunctor
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.stackActionQuotientProjection
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open scoped Bicategory MonObj

universe u

namespace HodgeAtoms.Stack

/-- A small-hom pseudofunctor presentation of the category of equivariant torsor maps,
with its comparison over the scheme slice. -/
def stackActionQuotientSlicePresentation {S : Scheme.{u}} (G : Grp (Over S))
    (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val) :
    Σ F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1},
      {e : F.CoGrothendieck ≌ StackActionQuotientTotal G A //
        e.functor ⋙ stackActionQuotientProjection G A =
          Pseudofunctor.CoGrothendieck.forget F} := by
  have h := private_decl% (stackActionQuotientProjection_fiberedSmall G X A)
  letI := h.1
  exact Classical.choice (by
    obtain ⟨F, e, he⟩ := fiberedCategory_hasPseudofunctor (stackActionQuotientProjection G A) h.2
    exact ⟨⟨F, e, he⟩⟩)


end HodgeAtoms.Stack
