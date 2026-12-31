module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_atlas_map
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.toStackOver
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_trans

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms.Stack

universe u

/-- For a finite locally free module `N` on `[F/G]`, where `F` is a separated finite-type
Deligne-Mumford stack over a scheme `B` with a coherent action of a split torus `G` over `B`,
the open and closed substack of `F` where the pullback of `N` has rank `s`, with its action of
`G`: the objects of `F` over a scheme `V` on which the pullback of `N` has rank `s` at every
point of `V`. -/
@[blueprint "equivariant_rank_locus"]
structure EquivariantRankLocus {B : Scheme.{u}}
    {G : {G : Grp (Over B) // IsSplitTorusOver G}}
    [IsAffineHom G.val.X.hom] [Flat G.val.X.hom] [LocallyOfFinitePresentation G.val.X.hom]
    (F : EquivariantDMStack B G)
    (N : StackFiniteLocallyFreeModule (stackActionQuotient G.val F.stack F.action).X) (s : ℕ) where
  /-- The substack with its action. -/
  locus : EquivariantDMStack B G
  /-- The equivariant inclusion. -/
  inclusion : locus.action.action ⟶ F.action.action
  full : ∀ U : Scheme.{u}ᵒᵖ, (((coherentActionUnderlyingMap G.val locus.stack locus.action
    F.stack F.action inclusion).left.app ⟨U⟩).toFunctor).Full
  faithful : ∀ U : Scheme.{u}ᵒᵖ, (((coherentActionUnderlyingMap G.val locus.stack locus.action
    F.stack F.action inclusion).left.app ⟨U⟩).toFunctor).Faithful
  /-- The objects of the substack are those over which `N` has rank `s`. -/
  mem_iff : ∀ y : Pseudofunctor.CoGrothendieck F.toStackOver.X.toSchPseudofunctor,
    (∃ z : locus.toStackOver.X.toSchPseudofunctor.obj ⟨op y.base⟩,
      Nonempty (((coherentActionUnderlyingMap G.val locus.stack locus.action
        F.stack F.action inclusion).left.app ⟨op y.base⟩).toFunctor.obj z ≅ y.fiber)) ↔
    ∀ t : y.base, ((stackFiniteLocallyFree_pullback
      (stackActionQuotientAtlasMap G.val F.stack F.action).left N).pullback y).rank t = s
  isOpen : representableOpenImmersion _ _ (coherentActionUnderlyingMap G.val locus.stack
    locus.action F.stack F.action inclusion).left
  isClosed : IsClosedImmersion (coherentActionUnderlyingMap G.val locus.stack locus.action
    F.stack F.action inclusion).left
  proper : IsProperMorphismDMStacks locus.isDM F.isDM (coherentActionUnderlyingMap G.val
    locus.stack locus.action F.stack F.action inclusion)

end HodgeAtoms.Stack
