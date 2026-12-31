module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import TauCeti.Topology.KrullDimension.Basic
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.dense_open_dimension_helpers.dense_open_dimension_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.stack_points_dimension
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.chow_scheme_cover_single.birational_cover.chow_cover.algebraic_space_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.separated_stack_scheme_pair_qc.separated_scheme_to_stack_quasi_compact

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A whole-support integral closed substack of an algebraic space over a field has the
same dimension as any dense open subscheme chart: the point space of the space has that
Krull dimension (the space is decent and locally of finite type through a compact étale
atlas), the inclusion of the substack is a homeomorphism on point spaces, and the
point-space dimension of an integral closed substack is its atlas dimension. -/
@[blueprint "generically_finite_image.chow_fiber_main_component.main_component_dimension_dense_open"]
theorem chowFiberMainComponent_mainComponentDimensionDenseOpen {K : Type u} [Field K]
    (M : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (W : IntegralClosedSubstack (StackOver.ofAlgSpace M))
    (hW_surj : Function.Surjective W.W.pointsMap)
    (U : Scheme.{u}) (j : yoneda.obj U ⟶ M.left.obj)
    (hj : (@IsOpenImmersion).presheaf j) (hj_dense : DenseRange (Points.map j)) :
    topologicalKrullDim U = W.dimension := by
  have hDecent : decentAlgebraicSpace M.left := by
    intro x L hL α hα
    have hYqc : IsAlgebraicStack (StackOver.ofAlgSpace M).X ∧
        ∀ (T : Scheme.{u}) (a b : StackInGroupoids.Hom
          (schemeStack T) (StackOver.ofAlgSpace M).X),
          (StackOver.ofAlgSpace M).str
              ((a.app (.mk (op T))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) =
            (StackOver.ofAlgSpace M).str
              ((b.app (.mk (op T))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) →
          ∀ R : SpaceRep a b, IsQuasiCompactHom R.isomToBase := by
      refine ⟨W.isSeparated.1, fun T a b hab R => (W.isSeparated.2 T a b hab R).2.1.1⟩
    let Lspec : Scheme.{u} := Spec (.of L)
    have hbase : QuasiCompact ((StackOver.ofAlgSpace M).str
        ((α.app (.mk (op Lspec))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (Lspec ⟶ Lspec)) from ⟨⟨𝟙 Lspec⟩⟩))) := inferInstance
    exact separated_scheme_to_stack_quasi_compact hYqc α hbase
  obtain ⟨U₀, a₀, ha₀_et, ha₀_surj, _hU₀_qc, hU₀_lft⟩ :=
    exists_compact_etale_atlas_lft M W.isFiniteType
  have hFT : HoldsViaSome @LocallyOfFiniteType M.hom.hom :=
    (holdsViaSome_iff_exists M.hom.hom).mpr
      ⟨⟨U₀, a₀, ⟨ha₀_et, ha₀_surj⟩⟩, hU₀_lft⟩
  have hPoints : topologicalKrullDim U = topologicalKrullDim (Points M.left.obj) :=
    denseOpen_dimension_eq M.hom.hom hFT hDecent j hj hj_dense
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points (ofAlgSpace M.left)) :=
    dmFiniteTypeProperStacks.pointsTopology (ofAlgSpace M.left)
  obtain ⟨e, _⟩ := points_space_agreement_homeomorph M.left
  have hM : topologicalKrullDim (Points M.left.obj) =
      topologicalKrullDim (dmFiniteTypeProperStacks.points (ofAlgSpace M.left)) :=
    IsHomeomorph.topologicalKrullDim_eq e e.isHomeomorph
  let X := StackOver.ofAlgSpace M
  have hStack : X.X = HodgeAtoms.Stack.ofAlgSpace M.left := by
    change (StackOver.toOver X).left = HodgeAtoms.Stack.ofAlgSpace M.left
    exact StackOver.ofAlgSpace_toOver_left M
  have hDimStack :
      @topologicalKrullDim (dmFiniteTypeProperStacks.points (ofAlgSpace M.left))
          (dmFiniteTypeProperStacks.pointsTopology (ofAlgSpace M.left)) =
        @topologicalKrullDim (dmFiniteTypeProperStacks.points X.X)
          (dmFiniteTypeProperStacks.pointsTopology X.X) :=
    congrArg (fun A : StackInGroupoids.{u} =>
      @topologicalKrullDim (dmFiniteTypeProperStacks.points A)
        (dmFiniteTypeProperStacks.pointsTopology A)) hStack.symm
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology W.W.toStack
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points X.X) :=
    dmFiniteTypeProperStacks.pointsTopology X.X
  have hHomeo : IsHomeomorph W.W.pointsMap := by
    refine ⟨W.W.pointsMap_embedding.continuous, ?_, W.W.pointsMap_embedding.injective, hW_surj⟩
    intro s hs
    obtain ⟨t, ht, rfl⟩ := W.W.pointsMap_embedding.isInducing.isOpen_iff.mp hs
    rw [Set.image_preimage_eq t hW_surj]
    exact ht
  have hWX : topologicalKrullDim (dmFiniteTypeProperStacks.points W.W.toStack) =
      topologicalKrullDim (dmFiniteTypeProperStacks.points X.X) :=
    IsHomeomorph.topologicalKrullDim_eq W.W.pointsMap hHomeo
  have hWdim : topologicalKrullDim (dmFiniteTypeProperStacks.points W.W.toStack) =
      W.dimension := integralClosedSubstack_points_dimension X W
  calc topologicalKrullDim U
      = topologicalKrullDim (Points M.left.obj) := hPoints
    _ = topologicalKrullDim (dmFiniteTypeProperStacks.points (ofAlgSpace M.left)) := hM
    _ = topologicalKrullDim (dmFiniteTypeProperStacks.points X.X) := hDimStack
    _ = topologicalKrullDim (dmFiniteTypeProperStacks.points W.W.toStack) := hWX.symm
    _ = W.dimension := hWdim

end HodgeAtoms.Stack
