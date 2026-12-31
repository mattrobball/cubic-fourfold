module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.Topology.NoetherianSpace
public import HodgeAtoms.Nodes.Concepts.«5acaf1165906981cb1c4d238»
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.AffineEquivariantDMStack
public import HodgeAtoms.Nodes.«def».chow.stack_points_topology
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space_map
public import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations_filtered
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_forgetful_maps
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.nodal_inputs_slice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_pairing_localization_formula.separated_diagonal
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.toStackOver
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.closed_immersion_twoFibreProductFst
import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion.api
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition.homOfStrongTrans_app
import HodgeAtoms.Nodes.«def».stack_layer.separated_isom_of_diagonal
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space_map.api
import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_forgetful_maps_public.toOriginalOver
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_immersion_points_map_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.CategoryTheory.MorphismProperty.Representable
import TauCeti.Topology.NoetherianSpace.ConnectedComponents

public noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

/-- A finite-type stack over a Noetherian scheme has Noetherian space of stack points,
via a quasi-compact locally finite-type smooth atlas. -/
theorem isFiniteTypeStack_noetherianSpace {B : Scheme.{u}} [AlgebraicGeometry.IsNoetherian B]
    {X : StackOver B} (hX : dmFiniteTypeProperStacks.IsFiniteTypeStack X) :
    TopologicalSpace.NoetherianSpace (StackPoints X.X) := by
  obtain ⟨-, A, hqc, hlft⟩ := (dmFiniteTypeProperStacks_isFiniteTypeStack_iff X).1 hX
  have : QuasiCompact (X.atlasStr A) := hqc
  have : LocallyOfFiniteType (X.atlasStr A) := hlft
  have : CompactSpace A.U := QuasiCompact.compactSpace_of_compactSpace (X.atlasStr A)
  have : IsLocallyNoetherian A.U := LocallyOfFiniteType.isLocallyNoetherian (X.atlasStr A)
  have : AlgebraicGeometry.IsNoetherian A.U := AlgebraicGeometry.IsNoetherian.mk
  have h := points_atlas_and_space_agreement.2 A
  let f : A.U → StackPoints X.X := dmFiniteTypeProperStacks.pointOfScheme X.X A.U A.map
  have hfc : Continuous f := by
    change @Continuous _ _ inferInstance (StackPoints.instTopologicalSpace X.X) f
    rw [← dmFiniteTypeProperStacks_pointsTopology X.X]
    exact h.1
  exact TopologicalSpace.noetherianSpace_of_surjective f hfc h.2.2

/-- If `i : F ⟶ X` is a closed immersion of stacks in groupoids and the space of points of
`X` is Noetherian, then the space of points of `F` is Noetherian. -/
theorem noetherianSpace_of_isClosedImmersion {F X : StackInGroupoids.{u}}
    (i : StackInGroupoids.Hom F X) (hi : IsClosedImmersion i)
    [TopologicalSpace.NoetherianSpace (StackPoints X)] :
    TopologicalSpace.NoetherianSpace (StackPoints F) := by
  have hemb : @Topology.IsEmbedding (StackPoints F) (StackPoints X)
      (StackPoints.instTopologicalSpace F) (StackPoints.instTopologicalSpace X)
      (stackPointsMap i) :=
    stackPointsMap_isEmbedding_of_isClosedImmersion i hi
  exact hemb.isInducing.noetherianSpace

/-- A closed immersion of schemes over a base scheme induces a closed immersion on the
associated represented stacks over that base. -/
theorem isClosedImmersion_ofAlgSpaceMap_ofScheme {B : Scheme.{u}} {F Y : Over B}
    (f : F ⟶ Y) [AlgebraicGeometry.IsClosedImmersion f.left] :
    IsClosedImmersion (StackOver.ofAlgSpaceMap ((Over.post AlgSpace.ofScheme).map f)).left := by
  let m : StackInGroupoids.Hom
      (ofAlgSpace (AlgSpace.ofScheme.obj F.left))
      (ofAlgSpace (AlgSpace.ofScheme.obj Y.left)) :=
    (StackOver.ofAlgSpaceMap ((Over.post AlgSpace.ofScheme).map f)).left
  let m' : (Pseudofunctor.ofPresheaf.{u + 1} (AlgSpace.ofScheme.obj F.left).obj).StrongTrans
      (Pseudofunctor.ofPresheaf.{u + 1} (AlgSpace.ofScheme.obj Y.left).obj) := m
  have hm : homOfStrongTrans m' = yoneda.map f.left := by
    apply NatTrans.ext
    funext c
    ext x
    refine (homOfStrongTrans_app m' c x).trans ?_
    have hleft : m' = ofPresheafHom (yoneda.map f.left) := StackOver.ofAlgSpaceMap_left _
    rw [hleft]
    rfl
  refine (isClosedImmersion_iff_isRepresentableWith m).2
    ⟨(ofAlgSpace (AlgSpace.ofScheme.obj F.left)).isGroupoid,
      (ofAlgSpace (AlgSpace.ofScheme.obj Y.left)).isGroupoid, fun T t => ?_⟩
  let g : T ⟶ Y.left :=
    yoneda.preimage (homOfStrongTrans (X := yoneda.obj T) (Y := (AlgSpace.ofScheme.obj Y.left).obj) t)
  have hg : yoneda.map g =
      homOfStrongTrans (X := yoneda.obj T) (Y := (AlgSpace.ofScheme.obj Y.left).obj) t :=
    yoneda.map_preimage _
  let Q : Scheme.{u} := Limits.pullback f.left g
  let qF : Q ⟶ F.left := Limits.pullback.fst f.left g
  let qT : Q ⟶ T := Limits.pullback.snd f.left g
  have hpb : IsPullback (yoneda.map qF : yoneda.obj Q ⟶ (AlgSpace.ofScheme.obj F.left).obj)
      (yoneda.map qT)
      (homOfStrongTrans m')
      (homOfStrongTrans (X := yoneda.obj T) (Y := (AlgSpace.ofScheme.obj Y.left).obj) t) := by
    have h0 : IsPullback (yoneda.map qF) (yoneda.map qT) (yoneda.map f.left) (yoneda.map g) :=
      (IsPullback.of_hasPullback f.left g).map yoneda
    exact hm.symm ▸ hg ▸ h0
  obtain ⟨R, he, htoBase⟩ := exists_spaceRep_toBase_eq (X := AlgSpace.ofScheme.obj F.left)
    (Y := AlgSpace.ofScheme.obj Y.left) (m := m) (t := t) (IsAlgebraicSpace.yoneda_obj Q) hpb
  have hqT : AlgebraicGeometry.IsClosedImmersion qT := inferInstance
  have hpres : MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion (yoneda.map qT) :=
    MorphismProperty.relative_map (P := @AlgebraicGeometry.IsClosedImmersion) (F := yoneda) hqT
  have : (MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion).RespectsIso :=
    (MorphismProperty.relative_isStableUnderBaseChange (F := yoneda)
      @AlgebraicGeometry.IsClosedImmersion).respectsIso
  refine ⟨R, ?_⟩
  rw [htoBase]
  exact (MorphismProperty.cancel_left_of_respectsIso
    (MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion)
    (eqToHom he) (yoneda.map qT)).2 hpres

end HodgeAtoms.Stack

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "Rep(" V ")" => StackOver.ofAlgSpace ((Over.post AlgSpace.ofScheme).obj V)
set_option quotPrecheck false in
local notation "GTor(" r ")" => TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin r))


end HodgeAtoms
