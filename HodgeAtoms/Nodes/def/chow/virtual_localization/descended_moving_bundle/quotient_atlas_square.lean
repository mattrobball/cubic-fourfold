module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_atlas_map
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialCoherentAction
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.cartesian_of_retraction
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.absolute_truncated.cover_restriction.atlas_square
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.trivial_truncated.trivial_cells
import HodgeAtoms.Nodes.«def».stack_layer.torsor_quotient_cocone_evaluation_public.torsorQuotientCoconeDescent

/-!
# The square of the quotient atlases of a map from a stack with trivial action
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option autoImplicit false

local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "Triv[" T ", " F "]" => trivialCoherentAction (yonedaGrp.obj T) (F).val

/-- Let `α` be an equivariant map from a stack `F` with the trivial action of `G` to a stack `X` with an
action of `G`. The square of the quotient atlases of `F` and `X` is 2-Cartesian for every cell. -/
theorem trivialAction_atlasSquare_isTwoCartesianWithCell {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (F X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (α : (Triv[G, F]).action ⟶ A.action) (i : StackOver.Hom (OnBase F) (OnBase X))
    (hi : i = coherentActionUnderlyingMap G F Triv[G, F] X A α) :
    let t : StackInGroupoids.Hom (OnBase F).X (stackActionQuotient G F Triv[G, F]).X :=
      (stackActionQuotientAtlasMap G F Triv[G, F]).left
    let tX : StackInGroupoids.Hom (OnBase X).X (stackActionQuotient G X A).X :=
      (stackActionQuotientAtlasMap G X A).left
    let f : StackInGroupoids.Hom (stackActionQuotient G F Triv[G, F]).X
        (stackActionQuotient G X A).X := (stackActionQuotientMap G F X Triv[G, F] A α).left
    ∀ κ : (t ≫ f : (OnBase F).X.toSchPseudofunctor ⟶ (stackActionQuotient G X A).X.toSchPseudofunctor) ≅
        i.left ≫ tX, IsTwoCartesianWithCell f tX t i.left κ := by
  subst hi
  intro t tX f κ
  obtain ⟨d, hd⟩ := torsorQuotientCoconeDescent (𝟙 G) F F Triv[G, F] (𝟙 _)
  obtain ⟨r⟩ := atlas_trivialActionQuotientProjection_iso G F hd
  obtain ⟨κ₀, h₀⟩ := exists_twoCartesianCell
    (stackActionQuotientAtlasMap_isTwoCartesian G F X Triv[G, F] A α)
  exact isTwoCartesianWithCell_of_retraction r h₀

end HodgeAtoms.Stack
