module

public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
public import Mathlib.Topology.NoetherianSpace
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.points_map_continuous
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_surjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.composition_representable_etale_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.closed_substack_maximal_substacks_finite.points_noetherian

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TopologicalSpace
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A quotient by a smooth affine group inherits Noetherianity of the point space
from the finite type DM stack, without any finiteness assumption on stabilizers. -/
theorem stackActionQuotient_points_noetherian {S : Scheme.{u}} [IsNoetherian S]
    (G : Grp (Over S)) [IsAffineHom G.X.hom] [Flat G.X.hom]
    [LocallyOfFinitePresentation G.X.hom] [Smooth G.X.hom] [QuasiCompact G.X.hom]
    (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (hX : IsDeligneMumford (StackOver.ofSlice X.val X.property.1 X.property.2).X)
    (hft : dmFiniteTypeProperStacks.IsFiniteTypeStack
      (StackOver.ofSlice X.val X.property.1 X.property.2)) :
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points (stackActionQuotient G X A).X) :=
      dmFiniteTypeProperStacks.pointsTopology (stackActionQuotient G X A).X
    NoetherianSpace (dmFiniteTypeProperStacks.points (stackActionQuotient G X A).X) := by
  let Y := StackOver.ofSlice X.val X.property.1 X.property.2
  let Q := (stackActionQuotient G X A).X
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points Y.X) :=
    dmFiniteTypeProperStacks.pointsTopology Y.X
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points Q) :=
    dmFiniteTypeProperStacks.pointsTopology Q
  have : NoetherianSpace (dmFiniteTypeProperStacks.points Y.X) :=
    closedSubstack_points_noetherian (X := Y) hft
  obtain ⟨k, t, sq, ht⟩ := stackActionQuotient_unit_isTwoCartesian G X A
  obtain ⟨hts, htu⟩ := trivialTorsorMap_isRepresentableWith G t ht
  obtain ⟨U, p, hp, hs⟩ := hX.exists_etale_atlas
  let B : SmoothAtlas Q.toSchPseudofunctor := ⟨U, p.vcomp k,
    compositionRepresentableEtaleSmooth p k hp (isRepresentableWith_fst_of_isTwoCartesian sq hts),
    compositionRepresentableSurjective p k hp hs (isRepresentableWith_fst_of_isTwoCartesian sq htu)⟩
  obtain ⟨f, hf, e⟩ := points_map_continuous (X := Y.X) (Y := Q) k
  refine noetherianSpace_of_surjective f hf ?_
  intro a
  obtain ⟨s, he⟩ := (points_atlas_and_space_agreement.2 (X := Q) B).2.2 a
  exact ⟨_, (e U p s).trans he⟩

end HodgeAtoms.Stack
