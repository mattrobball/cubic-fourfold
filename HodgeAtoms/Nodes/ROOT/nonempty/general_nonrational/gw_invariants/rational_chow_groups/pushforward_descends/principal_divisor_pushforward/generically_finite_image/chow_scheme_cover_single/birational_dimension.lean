module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.dense_open_dimension_helpers.dense_open_dimension_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.separated_stack_scheme_pair_qc.separated_scheme_to_stack_quasi_compact
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child1
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.stack_points_dimension
import HodgeAtoms.Nodes.def.stack_layer.stack_over.of_alg_space.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Birational invariance of dimension: an irreducible scheme locally of finite type over a field
and an algebraic space whose associated stack is the whole integral closed substack have equal
dimension whenever they share a nonempty scheme embedded as an open in both, with dense image in
the algebraic space. -/
@[blueprint "generically_finite_image.chow_scheme_cover_single.birational_dimension"]
theorem chowSchemeCover_single_birationalDimension {K : Type u} [Field K]
    (M : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (W : IntegralClosedSubstack (StackOver.ofAlgSpace M))
    (hW_top : W.W.objects.prop = ⊤)
    (S : Scheme.{u}) [S.Over (Spec (.of K))] [IrreducibleSpace S]
    (hlft : LocallyOfFiniteType (S ↘ Spec (.of K)))
    (U : Scheme.{u}) (i : U ⟶ S) (j : yoneda.obj U ⟶ M.left.obj)
    (hU : Nonempty U) (hi : IsOpenImmersion i)
    (hj : (@IsOpenImmersion).presheaf j) (hj_dense : DenseRange (Points.map j)) :
    topologicalKrullDim S = W.dimension := by
  have hS : topologicalKrullDim S = topologicalKrullDim U := by
    letI : LocallyOfFiniteType (S ↘ Spec (.of K)) := hlft
    letI : Nonempty U := hU
    exact (topologicalKrullDim_eq_of_isOpenEmbedding_of_locallyOfFiniteType
      (S ↘ Spec (.of K)) (g := i.base) hi.base_open).symm
  have hUdim : topologicalKrullDim U = W.dimension := by
    have hSepM : IsSeparatedHom M.hom.hom :=
      (algebraic_space_agreement_separated M).mp W.isSeparated
    have hDecent : decentAlgebraicSpace M.left := by
      intro x L hL α hα
      have hYqc : IsAlgebraicStack (StackOver.ofAlgSpace M).X ∧
          ∀ (T : Scheme.{u}) (x y : StackInGroupoids.Hom
            (schemeStack T) (StackOver.ofAlgSpace M).X),
            (StackOver.ofAlgSpace M).str
                ((x.app (.mk (Opposite.op T))).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) =
              (StackOver.ofAlgSpace M).str
                ((y.app (.mk (Opposite.op T))).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) →
            ∀ R : SpaceRep x y, IsQuasiCompactHom R.isomToBase := by
        refine ⟨W.isSeparated.1, ?_⟩
        intro T x y hxy R
        exact (W.isSeparated.2 T x y hxy R).2.1.1
      let Lspec : Scheme.{u} := Spec (.of L)
      let idObj : ULift.{u + 1} (Discrete (Lspec ⟶ Lspec)) := ⟨⟨𝟙 Lspec⟩⟩
      have hbase : QuasiCompact ((StackOver.ofAlgSpace M).str
          ((α.app (.mk (Opposite.op Lspec))).toFunctor.obj idObj)) := by
        infer_instance
      exact separated_scheme_to_stack_quasi_compact hYqc α hbase
    have hFT : HoldsViaSome @LocallyOfFiniteType M.hom.hom :=
      ((algebraic_space_agreement_finite_type M inferInstance inferInstance).mp
        W.isFiniteType).2
    have hPoints : topologicalKrullDim U = topologicalKrullDim (Points M.left.obj) :=
      denseOpen_dimension_eq M.hom.hom hFT hDecent j hj hj_dense
    have hDimension : topologicalKrullDim (Points M.left.obj) = W.dimension := by
      letI : TopologicalSpace (dmFiniteTypeProperStacks.points (ofAlgSpace M.left)) :=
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
      let V := W.W
      letI : TopologicalSpace (dmFiniteTypeProperStacks.points V.toStack) :=
        dmFiniteTypeProperStacks.pointsTopology V.toStack
      letI : TopologicalSpace (dmFiniteTypeProperStacks.points X.X) :=
        dmFiniteTypeProperStacks.pointsTopology X.X
      let ε : X.X.toSchPseudofunctor.StrongTrans V.toStack.toSchPseudofunctor :=
        V.lift (Pseudofunctor.StrongTrans.id X.X.toSchPseudofunctor)
          (fun T w => by rw [hW_top]; trivial)
      let fι : StackPoints V.toStack → StackPoints X.X := V.pointsMap
      have hcontι : Continuous fι := by
        exact V.pointsMap_embedding.continuous
      obtain ⟨fε, hcontε, hmkε⟩ := stackPoints_map_continuous ε
      have hinv1 : ∀ x, fε (fι x) = x := by
        intro x
        refine Quot.inductionOn x ?_
        rintro ⟨S, hS, ⟨z, h⟩⟩
        change fε (Quot.mk _ ⟨S, hS, z⟩) = Quot.mk _ ⟨S, hS, ⟨z, h⟩⟩
        rw [hmkε ⟨S, hS, z⟩]
        rfl
      have hinv2 : ∀ x, fι (fε x) = x := by
        intro x
        refine Quot.inductionOn x ?_
        rintro ⟨S, hS, z⟩
        rw [hmkε ⟨S, hS, z⟩]
        rfl
      let hh : StackPoints V.toStack ≃ₜ StackPoints X.X :=
        Homeomorph.mk ⟨fι, fε, hinv1, hinv2⟩ hcontι hcontε
      have hWX : topologicalKrullDim (dmFiniteTypeProperStacks.points V.toStack) =
          topologicalKrullDim (dmFiniteTypeProperStacks.points X.X) :=
        IsHomeomorph.topologicalKrullDim_eq hh hh.isHomeomorph
      have hWdim : topologicalKrullDim (dmFiniteTypeProperStacks.points V.toStack) =
          W.dimension := integralClosedSubstack_points_dimension X W
      calc
        topologicalKrullDim (Points M.left.obj) =
            topologicalKrullDim (dmFiniteTypeProperStacks.points (ofAlgSpace M.left)) := hM
        _ = topologicalKrullDim (dmFiniteTypeProperStacks.points X.X) := by
          exact hDimStack
        _ = topologicalKrullDim (dmFiniteTypeProperStacks.points V.toStack) := hWX.symm
        _ = W.dimension := hWdim
    exact hPoints.trans hDimension
  exact hS.trans hUdim

end HodgeAtoms.Stack
