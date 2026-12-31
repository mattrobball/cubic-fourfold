module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».stack_layer.dimension_at_geometric_point
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.etale_atlas_dimension
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.delta_closed_substack.generic_components
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space.geometry.closed_substack_finite
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.chart_locally_of_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas.is_algebraic_stack_of_representable
import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_closed.scheme_stack_hom_representation
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».scheme_stack_map_app_obj_point
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.exists_integral_closed_substack
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.le_of_range_pointsMap_subset
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_isClosed_range
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.points_map_of_scheme
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.closed_substack_mem_of_points_eq
import HodgeAtoms.Nodes.«def».chow.stack_points_topology.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_dimension_step.pure_relative_dimension_smooth
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import StacksFrontier.Topology.Dimension.Krull
import StacksFrontier.AlgebraicGeometry.Algebraization.LefschetzCompletedStalkDepthCriterion
import TauCeti.Topology.KrullDimension.Local
import TauCeti.AlgebraicGeometry.Scheme.LocalDimension

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open IntegralSubstack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Every maximal integral closed substack of a closed substack of a separated Deligne–Mumford
stack of finite type over a field that has dimension `m` at every geometric point has dimension
`m`. -/
theorem maximal_integralClosedSubstack_dimension_of_hasDimensionAt
    {K : Type u} [Field K]
    (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsSeparatedDMFiniteType X)
    (F : ClosedSubstack X.X) (m : ℕ)
    (hFdim : ∀ x : GeometricPoint (F.toStackOver X).X,
      HasDimensionAt (F.toStackOver X) x (m : ℤ))
    (A : IntegralClosedSubstack X) (hAF : A.W ≤ F)
    (hAmax : ∀ B : IntegralClosedSubstack X, B.W ≤ F → A.W ≤ B.W → B.W ≤ A.W) :
    A.dimension = WithBot.some (m : ℕ∞) := by
  classical
  let hX' : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X := ⟨hX.1, hX.2.1, hX.2.2⟩
  obtain ⟨U_F, p_F, pUF, hpUF_lft, hpE, hpS⟩ :=
    ClosedSubstack.exists_etaleAtlas_locallyOfFiniteType X hX' F
  have : LocallyOfFiniteType pUF := hpUF_lft
  -- Build a `StackOver.Hom` structure for `p_F` using `schemeStackHom_representation`.
  obtain ⟨gF, hgF, -⟩ :=
    schemeStackHom_representation (p_F.vcomp (F.toStackOver X).toBase)
  have hF_ft : IsSeparatedDMFiniteType (F.toStackOver X) :=
    isSeparatedDMFiniteType_closedSubstack X hX F
  have hgF_eq : (F.toStackOver X).str ((p_F.app (.mk (op U_F))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (U_F ⟶ U_F)) from ⟨⟨𝟙 U_F⟩⟩)) = gF := by
    have h := congrArg (fun η : (schemeStack U_F).toSchPseudofunctor ⟶
        (schemeStack (Spec (CommRingCat.of K))).toSchPseudofunctor =>
        ((η.app (.mk (op U_F))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (U_F ⟶ U_F)) from ⟨⟨𝟙 U_F⟩⟩)).down.as) hgF
    exact h.trans (Category.id_comp gF)
  have hgF_lft : LocallyOfFiniteType gF := by
    rw [← hgF_eq]
    exact IntegralSubstack.chart_locallyOfFiniteType (F.toStackOver X) hF_ft.2.2 U_F p_F hpE
  -- Every point `z : U_F` has local Krull dimension `m`.
  have hFalg : IsAlgebraicStack (F.toStackOver X).X := by
    have hi := (isClosedImmersion_iff_isRepresentableWith _).mp
      (show HodgeAtoms.Stack.IsClosedImmersion (F.inclusionOver X).left from F.isClosedImmersion)
    refine isAlgebraicStack_of_representable (F.inclusionOver X).left
      ⟨hi.1, hi.2.1, fun T t => ?_⟩ hX.1.isAlgebraicStack
    obtain ⟨R, -⟩ := hi.2.2 T t
    exact ⟨R, trivial⟩
  let pFOver : StackOver.Hom ⟨schemeStack U_F, schemeStackMap gF⟩ (F.toStackOver X) :=
    Over.homMk p_F hgF
  have hU_F_dim : ∀ z : U_F, Stacks.topologicalKrullDimAt U_F z = ((m : ℕ∞) : WithBot ℕ∞) := by
    intro z
    let K' := AlgebraicClosure (U_F.residueField z)
    let ι : Spec (CommRingCat.of K') ⟶ U_F :=
      Spec.map (CommRingCat.ofHom (algebraMap (U_F.residueField z) K')) ≫
        U_F.fromSpecResidueField z
    have hι : ι.base (IsLocalRing.closedPoint K') = z :=
      AlgebraicGeometry.Scheme.fromSpecResidueField_apply z _
    let x : GeometricPoint (F.toStackOver X).X :=
      { K := K'
        instField := inferInstance
        instIsAlgClosed := inferInstance
        point := Pseudofunctor.StrongTrans.vcomp (schemeStackMap ι) p_F }
    have hxpt : ((schemeStackMap ι).app ⟨op (Spec (CommRingCat.of K'))⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (Spec (CommRingCat.of K') ⟶ Spec (CommRingCat.of K')))
          from ⟨⟨𝟙 _⟩⟩) =
        (show ULift.{u + 1} (Discrete (Spec (CommRingCat.of K') ⟶ U_F)) from ⟨⟨ι⟩⟩) :=
      (schemeStackMap_app_obj_point ι (b := op (Spec (CommRingCat.of K'))) (𝟙 _)).trans
        (congrArg (fun f : Spec (CommRingCat.of K') ⟶ U_F =>
          (show ULift.{u + 1} (Discrete (Spec (CommRingCat.of K') ⟶ U_F)) from ⟨⟨f⟩⟩))
          (Category.id_comp _))
    obtain ⟨n, hn, hmn⟩ := topologicalKrullDimAt_eq_of_hasDimensionAt_etale_atlas
      (F.toStackOver X) hFalg (Over.mk gF) pFOver hgF_lft hpE hpS x (hFdim x) ι
      ((p_F.app ⟨op (Spec (CommRingCat.of K'))⟩).toFunctor.mapIso (eqToIso hxpt.symm))
    have hmn' : m = n := Int.ofNat.inj hmn
    change Stacks.topologicalKrullDimAt U_F (ι.base (IsLocalRing.closedPoint K')) = _ at hn
    rw [hι] at hn
    rw [hn, hmn']
  -- Pull back `A` to a closed subscheme `J_A ⊆ U_F`.
  have : LocallyOfFiniteType gF := hgF_lft
  obtain ⟨J_A, i_A, q_A, hi_A, hJ_A, hqE, hqS, -, hpt_A, hmem_A, -, j_A, hj_A⟩ :=
    exists_component_atlas F p_F gF hpE hpS A hAF
  have : AlgebraicGeometry.IsClosedImmersion i_A := hi_A
  apply le_antisymm
  · -- Upper bound: `A.dimension = dim J_A = ⨆ x, dim_x J_A ≤ m`.
    rw [← A.dimension_eq_atlas J_A q_A hqE hqS, TauCeti.iSup_topologicalKrullDimAt J_A]
    refine iSup_le fun x => ?_
    rw [← stacksKrullDimAt_eq_tauCeti]
    exact (Stacks.topologicalKrullDimAt_le_of_isEmbedding hi_A.isClosedEmbedding.isEmbedding x).trans
      (hU_F_dim (i_A.base x)).le
  · -- Lower bound: at `x₀ = i_A j_A`, every irreducible component of `U_F` through `x₀` lies in `J_A`.
    let x₀ : U_F := i_A.base j_A
    have hx₀_dim : TauCeti.topologicalKrullDimAt U_F x₀ = ((m : ℕ∞) : WithBot ℕ∞) := by
      rw [← stacksKrullDimAt_eq_tauCeti]
      exact hU_F_dim x₀
    let _ : U_F.Over (Spec (CommRingCat.of K)) := ⟨gF⟩
    have : LocallyOfFiniteType (U_F ↘ Spec (CommRingCat.of K)) := hgF_lft
    rw [← hx₀_dim,
      TauCeti.AlgebraicGeometry.topologicalKrullDimAt_eq_iSup_topologicalKrullDim_irreducibleComponents
        K x₀,
      ← A.dimension_eq_atlas J_A q_A hqE hqS]
    refine iSup₂_le fun Z' hZ' => iSup_le fun hx₀Z' => ?_
    let _ : TopologicalSpace (dmFiniteTypeProperStacks.points X.X) :=
      dmFiniteTypeProperStacks.pointsTopology X.X
    let fF : U_F → StackPoints X.X := StackPoints.ofScheme (p_F.vcomp (F.inclusionOver X).left)
    have hfF_cont : Continuous fF := by
      rw [continuous_def]
      intro s hs
      exact (StackPoints.isOpen_iff_ofScheme.mp hs) U_F (p_F.vcomp (F.inclusionOver X).left)
    let T' : Set (StackPoints X.X) := closure (fF '' Z')
    have hT'irr : IsIrreducible T' := (hZ'.1.image fF hfF_cont.continuousOn).closure
    obtain ⟨B, hB⟩ := exists_integralClosedSubstack_of_isClosed_of_isIrreducible X hX' T'
      isClosed_closure hT'irr
    have hBrange : Set.range (ClosedSubstack.pointsMap B.W) = T' := by
      ext p
      induction p using Quot.ind with
      | _ a =>
        constructor
        · rintro ⟨q, hq⟩
          induction q using Quot.ind with
          | _ b =>
            have hmem : B.W.objects.prop ⟨op a.S⟩ a.x :=
              ClosedSubstack.mem_of_points_eq B.W a ⟨b.S, b.isSpecOfField, b.x.1⟩ hq.symm b.x.2
            exact (hB a).mp hmem
        · intro hp
          exact ⟨Quot.mk _ ⟨a.S, a.isSpecOfField, ⟨a.x, (hB a).mpr hp⟩⟩, rfl⟩
    have hBF : B.W ≤ F := by
      refine integralClosedSubstack_le_of_range_points_subset B F ?_
      rw [hBrange]
      refine closure_minimal ?_ (ClosedSubstack.pointsMap_isClosed_range F)
      rintro _ ⟨z, -, rfl⟩
      exact ⟨StackPoints.ofScheme p_F z, ClosedSubstack.pointsMap_ofScheme X F U_F p_F z⟩
    have hclA : closure {fF x₀} = Set.range (ClosedSubstack.pointsMap A.W) :=
      (congrArg (fun p => closure {p}) (hpt_A j_A).symm).trans
        (closure_ofScheme_eq_range_of_genericPoint A q_A hqE hqS j_A hj_A)
    have hAB : A.W ≤ B.W := by
      refine integralClosedSubstack_le_of_range_points_subset A B.W ?_
      rw [hBrange, ← hclA]
      exact closure_minimal (Set.singleton_subset_iff.mpr (subset_closure ⟨x₀, hx₀Z', rfl⟩))
        isClosed_closure
    have hBA : B.W ≤ A.W := hAmax B hBF hAB
    have hZ'sub : Z' ⊆ Set.range i_A.base := by
      intro z hz
      apply hmem_A z
      exact range_pointsMap_subset_of_le' hBA (hBrange.symm ▸ subset_closure ⟨z, hz, rfl⟩)
    calc topologicalKrullDim Z'
        ≤ topologicalKrullDim (Set.range i_A.base) :=
          Stacks.topologicalKrullDim_le_of_subset hZ'sub
      _ = topologicalKrullDim J_A :=
          (Stacks.Algebraization.topologicalKrullDim_eq_of_isEmbedding
            hi_A.isClosedEmbedding.isEmbedding rfl).symm

end HodgeAtoms.Stack
