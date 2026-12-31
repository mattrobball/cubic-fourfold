module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dense_open_etale_hom_closed

/-!
# The subterminal presheaf of a subset of the point space on the small étale site
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- For a stack in groupoids `X` and a subset `A` of its point space `|X|`, the subterminal
presheaf of sets `Z_A` on the small étale site `X_et`: `Z_A(V)` is a one-point set when every
scheme point of `V` lands in `A`, and empty otherwise; restriction along a morphism of `X_et`
is the unique map. -/
@[blueprint "def.stack_layer.users.dm_stacks.dense_open_subterminal"]
def denseOpenSubterminal (X : StackInGroupoids.{u})
    (A : Set (dmFiniteTypeProperStacks.points X)) :
    (AlgebraicSpaceEtaleObject X.toSchPseudofunctor)ᵒᵖ ⥤ Type (u + 1) where
  obj V := ULift.{u + 1} (PLift (∀ (T : Scheme.{u}) (g : AlgSpace.ofScheme.obj T ⟶ V.unop.V)
    (t : T), dmFiniteTypeProperStacks.pointOfScheme X T
      (Pseudofunctor.StrongTrans.vcomp
        (HodgeAtoms.Stack.ofPresheafHom g.hom) V.unop.v) t ∈ A))
  map f := TypeCat.ofHom fun h => ⟨⟨denseOpenEtale_mem_of_hom A f.unop h.down.down⟩⟩
  map_id _ := rfl
  map_comp _ _ := rfl

end HodgeAtoms.Stack
