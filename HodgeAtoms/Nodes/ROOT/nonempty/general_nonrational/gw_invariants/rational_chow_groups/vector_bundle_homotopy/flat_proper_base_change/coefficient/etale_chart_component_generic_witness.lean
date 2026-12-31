module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.substack_generic_point_image
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child4
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

/-- A point generic in the image of the points of an integral closed substack is a
scheme-witnessed generic point image of that substack. Step of
`exists_inverseImageComponent_of_etale_chart_generic_point`. -/
@[blueprint "stack_etale_chart_generic_witness_of_generic_range"]
theorem isSubstackGenericPointImage_of_isGenericPoint_range_pointsMap
    {B : Scheme.{u}} {Y : StackOver B} (Z : IntegralClosedSubstack Y)
    (ξ : dmFiniteTypeProperStacks.points Y.X)
    (hξ : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology Y.X) ξ
      (Set.range Z.W.pointsMap)) :
    IsSubstackGenericPointImage Y.X Z.W ξ := by
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points Z.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology Z.W.toStack
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points Y.X) :=
    dmFiniteTypeProperStacks.pointsTopology Y.X
  obtain ⟨ι, hι, hι_mk⟩ := Z.W.exists_isClosedEmbedding_points
  have hι_eq : ι = Z.W.pointsMap := by
    funext q
    induction q using Quot.ind with
    | _ a => exact hι_mk ⟨a.S, a.isSpecOfField, a.x⟩
  have hmem : ξ ∈ Set.range Z.W.pointsMap := by
    have h := subset_closure (Set.mem_singleton ξ)
    rwa [hξ.def] at h
  obtain ⟨η, hη⟩ := hmem
  have hηgen : IsGenericPoint η Set.univ := by
    have h1 : closure ({η} : Set (dmFiniteTypeProperStacks.points Z.W.toStack)) =
        Set.univ := by
      rw [hι.isEmbedding.closure_eq_preimage_closure_image, Set.image_singleton,
        hι_eq, hη, hξ.def]
      exact Set.eq_univ_of_forall fun q => ⟨q, rfl⟩
    exact h1
  obtain ⟨U, p, he, hs⟩ := Z.etaleAtlas_exists
  have hsm : IsRepresentableWith (HoldsViaSome @Smooth) p := by
    refine ⟨he.1, he.2.1, fun U' u => ?_⟩
    obtain ⟨R, π, hπ⟩ := he.2.2 U' u
    exact ⟨R, π, by have := hπ; infer_instance⟩
  obtain ⟨x, hx⟩ := smoothAtlas_pointOfScheme_surjective Z.W.toStack ⟨U, p, hsm, hs⟩ η
  have hx₀ : dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack U p x = η := hx
  letI : Z.W.objects.IsClosedUnderMapObj := Z.W.isClosedUnderMapObj
  have hι_scheme : ι (dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack U p x) =
      dmFiniteTypeProperStacks.pointOfScheme Y.X U
        (p.vcomp Z.W.objects.ι) x := by
    have h1 := hι_mk ⟨Spec (U.residueField x),
      ⟨U.residueField x, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      (Z.W.toStack.toSchPseudofunctor.map (U.fromSpecResidueField x).op.toLoc).toFunctor.obj
        ((p.app (.mk (op U))).toFunctor.obj ⟨⟨𝟙 U⟩⟩)⟩
    refine h1.trans ?_
    refine Quot.sound ⟨Spec (U.residueField x),
      ⟨U.residueField x, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      𝟙 _, 𝟙 _, ⟨?_⟩⟩
    exact (Cat.Hom.toNatIso (Y.X.toSchPseudofunctor.mapId
        (.mk (op (Spec (U.residueField x)))))).app _ ≪≫
      (Cat.Hom.toNatIso (Z.W.objects.ι.naturality
        (U.fromSpecResidueField x).op.toLoc)).app _ ≪≫
      (Cat.Hom.toNatIso (Y.X.toSchPseudofunctor.mapId
        (.mk (op (Spec (U.residueField x)))))).symm.app _
  refine ⟨U, p, x, ?_, ?_⟩
  · rw [hx₀]
    exact hηgen
  · rw [← hι_scheme, hx₀, hι_eq]
    exact hη

end HodgeAtoms.Stack
