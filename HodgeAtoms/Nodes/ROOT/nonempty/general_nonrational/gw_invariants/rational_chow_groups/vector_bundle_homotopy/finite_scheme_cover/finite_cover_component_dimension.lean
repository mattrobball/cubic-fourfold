module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.finite_surjective_scheme_cover_dm_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.points_map_mk
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.exists_closed_substack
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.stack_points_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.finite_scheme_cover.finite_cover_base_change_points_dimension
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import TauCeti.Topology.KrullDimension.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

local notation "schemeOverAsStack" Z =>
  StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (Over.hom Z)))

open IntegralSubstack

/-- Dimension bound for a finite cover lift: the lifted closed substack `D` of the `Z`-scheme
side, built as the closure of a point `z` over a generic point `η` of `W`, has dimension at most
the dimension of `W`. -/
@[blueprint "finite_cover_component_dimension"]
theorem finite_cover_component_dimension {k : Type u} [Field k]
    (X : StackOver (Spec (CommRingCat.of k)))
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (Z : Over (Spec (CommRingCat.of k)))
    (p : StackOver.Hom (schemeOverAsStack Z) X)
    (hcover : IsFiniteSurjectiveSchemeCoverDMStack X Z p)
    (hZ : IsDeligneMumford (schemeOverAsStack Z).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (schemeOverAsStack Z) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (schemeOverAsStack Z))
    (W : IntegralClosedSubstack X)
    (D : IntegralClosedSubstack (schemeOverAsStack Z))
    (z : dmFiniteTypeProperStacks.points (schemeOverAsStack Z).X)
    (η : dmFiniteTypeProperStacks.points W.W.toStack)
    (hD : ∀ a : StackFieldPoint (schemeOverAsStack Z).X.toSchPseudofunctor,
      D.W.objects.prop ⟨op a.S⟩ a.x ↔
        (show dmFiniteTypeProperStacks.points (schemeOverAsStack Z).X from
          Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) ∈
          @closure _ (dmFiniteTypeProperStacks.pointsTopology (schemeOverAsStack Z).X) {z})
    (hzmap : (Classical.choose (exists_continuous_points_map_mk p.left)) z =
        (Classical.choose (exists_continuous_points_map_mk (W.W.inclusionOver X).left)) η)
    (hηgeneric : @closure _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack)
      {η} = Set.univ) :
    D.dimension ≤ W.dimension := by
  classical
  -- Topologies on the point spaces.
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points (schemeOverAsStack Z).X) :=
    dmFiniteTypeProperStacks.pointsTopology (schemeOverAsStack Z).X
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points X.X) :=
    dmFiniteTypeProperStacks.pointsTopology X.X
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology W.W.toStack
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points D.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology D.W.toStack

  -- The closed embedding of the points of `W` into the points of `X`.
  obtain ⟨ιW, hιWclosed, hιWspec⟩ := W.W.exists_isClosedEmbedding_points
  have hWp : Classical.choose (exists_continuous_points_map_mk (W.W.inclusionOver X).left) = ιW := by
    funext y
    obtain ⟨a, rfl⟩ := Quot.exists_rep y
    have ha := (Classical.choose_spec
      (exists_continuous_points_map_mk (W.W.inclusionOver X).left)).2 a
    have hb := hιWspec a
    have hsnd : (Quot.mk _ ⟨a.S, a.isSpecOfField,
          ((W.W.inclusionOver X).left.app ⟨op a.S⟩).toFunctor.obj a.x⟩ :
        dmFiniteTypeProperStacks.points X.X) =
        Quot.mk _ ⟨a.S, a.isSpecOfField, a.x.obj⟩ :=
      Quot.sound ⟨a.S, a.isSpecOfField, 𝟙 _, 𝟙 _, ⟨Iso.refl _⟩⟩
    exact ha.trans (hsnd.trans hb.symm)
  set fp : dmFiniteTypeProperStacks.points (schemeOverAsStack Z).X →
      dmFiniteTypeProperStacks.points X.X :=
    Classical.choose (exists_continuous_points_map_mk p.left) with hfp
  have hfp_cont : Continuous fp := (Classical.choose_spec
    (exists_continuous_points_map_mk p.left)).1
  -- The support of `D` is contained in the preimage of the support of `W`.
  set T : Set (dmFiniteTypeProperStacks.points (schemeOverAsStack Z).X) := closure {z} with hT
  set C : Set (dmFiniteTypeProperStacks.points (schemeOverAsStack Z).X) :=
    fp ⁻¹' Set.range ιW with hC
  have hCclosed : @IsClosed _ (dmFiniteTypeProperStacks.pointsTopology
      (schemeOverAsStack Z).X) C :=
    hιWclosed.isClosed_range.preimage hfp_cont
  have hfz : fp z = ιW η := hzmap.trans (congr_fun hWp η)
  have hhrange : closure ({ιW η} : Set (dmFiniteTypeProperStacks.points X.X)) =
      Set.range ιW := by
    apply Set.Subset.antisymm
    · exact closure_minimal (Set.singleton_subset_iff.mpr (Set.mem_range_self η))
        hιWclosed.isClosed_range
    · intro w hw
      rcases Set.mem_range.mp hw with ⟨v, rfl⟩
      have hu2 : ∀ x : dmFiniteTypeProperStacks.points W.W.toStack,
          x ∈ closure ({η} : Set (dmFiniteTypeProperStacks.points W.W.toStack)) :=
        fun x => hηgeneric ▸ Set.mem_univ x
      have himg : ιW '' closure ({η} : Set (dmFiniteTypeProperStacks.points W.W.toStack))
          ⊆ closure ({ιW η} : Set (dmFiniteTypeProperStacks.points X.X)) := by
        have := image_closure_subset_closure_image (s := ({η} : Set _))
          hιWclosed.continuous
        rwa [Set.image_singleton] at this
      exact himg ⟨v, hu2 v, rfl⟩
  have hTC : T ⊆ C := by
    intro y hy
    rw [hT] at hy
    have hsub : fp '' closure ({z} : Set (dmFiniteTypeProperStacks.points (schemeOverAsStack Z).X))
        ⊆ closure ({fp z} : Set (dmFiniteTypeProperStacks.points X.X)) := by
      have h1 : fp '' closure ({z} : Set (dmFiniteTypeProperStacks.points (schemeOverAsStack Z).X))
          ⊆ closure (fp '' ({z} : Set _)) :=
        image_closure_subset_closure_image (s := ({z} : Set _)) hfp_cont
      rwa [Set.image_singleton] at h1
    have hmem : fp y ∈ closure ({fp z} : Set (dmFiniteTypeProperStacks.points X.X)) :=
      hsub ⟨y, hy, rfl⟩
    rw [hfz] at hmem
    have hmemC : fp y ∈ Set.range ιW := hhrange ▸ hmem
    exact hmemC
  -- The closed substack `WP` attached to `C`.
  -- The closed substack `WP` attached to `C`.
  obtain ⟨WP, hWP⟩ := exists_closedSubstack_of_isClosed (schemeOverAsStack Z) hZ C hCclosed
  -- W's etale atlas and the base change `S` of `p` along it, finite over the atlas.
  obtain ⟨UW, uw, het, hsj⟩ := W.etaleAtlas_exists
  have hdimW : topologicalKrullDim UW = W.dimension := W.dimension_eq_atlas UW uw het hsj
  let ap : (schemeStack UW).toSchPseudofunctor.StrongTrans X.X.toSchPseudofunctor :=
    Pseudofunctor.StrongTrans.vcomp uw (W.W.inclusionOver X).left
  obtain ⟨R, hR⟩ := hcover.2.2.2.2.2.2.1.2.2 UW ap
  obtain ⟨hRrep, S, e, hOfR⟩ := hR
  let fS : S ⟶ UW := yoneda.preimage (e.hom ≫ R.toBase)
  haveI : IsFinite fS := hOfR
  have hdir : topologicalKrullDim S ≤ topologicalKrullDim UW := fS.topologicalKrullDim_le
  -- Its closed embedding of point spaces, with range `C`.
  obtain ⟨ιWP, hιWPclosed, hιWPs⟩ := WP.exists_isClosedEmbedding_points
  -- Likewise the points of `D` sit on `T`.
  obtain ⟨ιD, hιDclosed, hιDs⟩ := D.W.exists_isClosedEmbedding_points
  have hD_range : Set.range ιD = T := by
    apply Set.Subset.antisymm
    · intro w hw
      rcases Set.mem_range.mp hw with ⟨y, rfl⟩
      obtain ⟨a, rfl⟩ := Quot.exists_rep y
      have hcls : (show dmFiniteTypeProperStacks.points (schemeOverAsStack Z).X from
          Quot.mk _ ⟨a.S, a.isSpecOfField, a.x.obj⟩) ∈ T :=
        (hD ⟨a.S, a.isSpecOfField, a.x.obj⟩).mp a.x.property
      rw [hιDs a]
      exact hcls
    · intro w hw
      obtain ⟨aw, rfl⟩ := Quot.exists_rep w
      have hprops : D.W.objects.prop ⟨op aw.S⟩ aw.x := (hD aw).mpr hw
      exact ⟨show dmFiniteTypeProperStacks.points D.W.toStack from
          Quot.mk _ ⟨aw.S, aw.isSpecOfField, ⟨aw.x, hprops⟩⟩,
        hιDs ⟨aw.S, aw.isSpecOfField, ⟨aw.x, hprops⟩⟩⟩
  have hWP_range : Set.range ιWP = C := by
    apply Set.Subset.antisymm
    · intro w hw
      rcases Set.mem_range.mp hw with ⟨y, rfl⟩
      obtain ⟨a, rfl⟩ := Quot.exists_rep y
      have hcls : (show dmFiniteTypeProperStacks.points (schemeOverAsStack Z).X from
          Quot.mk _ ⟨a.S, a.isSpecOfField, a.x.obj⟩) ∈ C :=
        (hWP ⟨a.S, a.isSpecOfField, a.x.obj⟩).mp a.x.property
      rw [hιWPs a]
      exact hcls
    · intro w hw
      obtain ⟨aw, rfl⟩ := Quot.exists_rep w
      have hwC : (show dmFiniteTypeProperStacks.points (schemeOverAsStack Z).X from
          Quot.mk _ aw) ∈ C := hw
      have hprops : WP.objects.prop ⟨op aw.S⟩ aw.x := (hWP aw).mpr hwC
      exact ⟨show dmFiniteTypeProperStacks.points WP.toStack from
          Quot.mk _ ⟨aw.S, aw.isSpecOfField, ⟨aw.x, hprops⟩⟩,
        hιWPs ⟨aw.S, aw.isSpecOfField, ⟨aw.x, hprops⟩⟩⟩
  -- The dimension of `D` as the Krull dimension of its point support `T`.
  have hdimD : D.dimension =
      topologicalKrullDim (Set.range ιD) := by
    rw [(integralClosedSubstack_points_dimension (schemeOverAsStack Z) D).symm]
    have hU := IsHomeomorph.topologicalKrullDim_eq _
      (Homeomorph.isHomeomorph (Homeomorph.Set.univ (X := dmFiniteTypeProperStacks.points D.W.toStack)))
    have hV := (hιDclosed.toIsEmbedding.homeomorphImage Set.univ).isHomeomorph.topologicalKrullDim_eq
    rw [Set.image_univ] at hV
    exact hU.symm.trans hV
  have hSubRanges : Set.range ιD ⊆ Set.range ιWP := by
    rw [hD_range, hWP_range]; exact hTC
  have hTDTC : topologicalKrullDim (Set.range ιD) ≤
      topologicalKrullDim (Set.range ιWP) := by
    have hpre : topologicalKrullDim ↥((fun (x : ↥(Set.range ιWP)) => (x :
        dmFiniteTypeProperStacks.points (schemeOverAsStack Z).X)) ⁻¹' Set.range ιD) =
        topologicalKrullDim ↥(Set.range ιD) := by
      have h : Topology.IsEmbedding (fun (x : ↥(Set.range ιWP)) =>
          (x : dmFiniteTypeProperStacks.points (schemeOverAsStack Z).X)) :=
        ⟨Topology.IsInducing.subtypeVal (t := Set.range ιWP), Subtype.coe_injective⟩
      have h2 := h.topologicalKrullDim_preimage
        (Set.range ιD : Set (dmFiniteTypeProperStacks.points (schemeOverAsStack Z).X))
      rwa [Subtype.range_coe_subtype,
        show {x : dmFiniteTypeProperStacks.points (schemeOverAsStack Z).X |
          x ∈ Set.range ιWP} = Set.range ιWP from rfl,
        Set.inter_eq_self_of_subset_left hSubRanges] at h2
    rw [← hpre]
    exact topologicalKrullDim_subspace_le _ _
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points WP.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology WP.toStack
  have hWPdim : topologicalKrullDim (dmFiniteTypeProperStacks.points WP.toStack) =
      topologicalKrullDim (Set.range ιWP) := by
    have hU := IsHomeomorph.topologicalKrullDim_eq _
      (Homeomorph.isHomeomorph (Homeomorph.Set.univ (dmFiniteTypeProperStacks.points WP.toStack)))
    have hV := (hιWPclosed.toIsEmbedding.homeomorphImage Set.univ).isHomeomorph.topologicalKrullDim_eq
    rw [Set.image_univ] at hV
    exact hU.symm.trans hV
  have hDdim : D.dimension ≤ topologicalKrullDim (dmFiniteTypeProperStacks.points WP.toStack) := by
    rw [hdimD, hWPdim]
    exact hTDTC
  -- The remaining bound: the point space of `WP` is at most the dimension of the base change `S`
  -- (child lemma: the Krull dimension of the preimage of the point support of `W` is at most the
  -- Krull dimension of the base change, which is finite over the etale atlas `UW` of `W`, whose
  -- Krull dimension is `W.dimension`).
  have hWPleS : topologicalKrullDim (dmFiniteTypeProperStacks.points WP.toStack) ≤
      topologicalKrullDim S := by
    rw [hWPdim, hWP_range]
    have hCeq : C = (Classical.choose (exists_continuous_points_map_mk p.left)) ⁻¹'
        Set.range (Classical.choose
          (exists_continuous_points_map_mk (W.W.inclusionOver X).left)) := by
      rw [hC, hWp]
      rfl
    rw [hCeq]
    exact finite_cover_base_change_points_dimension X hX Z p hcover hZ W UW uw het hsj S R e
  exact hDdim.trans (hWPleS.trans (hdir.trans hdimW.le))

end HodgeAtoms.Stack
