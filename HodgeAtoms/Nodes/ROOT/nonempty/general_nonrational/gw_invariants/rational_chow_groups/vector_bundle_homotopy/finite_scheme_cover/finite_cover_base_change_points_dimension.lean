module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.finite_surjective_scheme_cover_dm_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.points_map_mk
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_embedding
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.finite_scheme_cover.finite_cover_base_change_points_surjective
import HodgeAtoms.Nodes.«def».chow.stack_points_quasi_sober
import HodgeAtoms.Nodes.«def».chow.stack_points_scheme
import Mathlib.Topology.Inseparable
import TauCeti.Topology.KrullDimension.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open IntegralSubstack

universe u

local notation "schemeOverAsStack" Z =>
  StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (Over.hom Z)))

/-- The preimage of the point support of `W` under the points map of a finite surjective scheme
cover has Krull dimension at most the Krull dimension of the base change of the cover along an
etale atlas of `W` (represented by a scheme, finite over the atlas). -/
@[blueprint "finite_cover_base_change_points_dimension"]
theorem finite_cover_base_change_points_dimension {k : Type u} [Field k]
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
    (UW : Scheme.{u})
    (uw : StackInGroupoids.Hom (schemeStack UW) W.W.toStack)
    (het : IsRepresentableWith (HoldsViaSome @Etale) uw)
    (hsj : IsRepresentableWith (HoldsViaSome @Surjective) uw)
    (S : Scheme.{u})
    (R : SpaceRep p.left
      (Pseudofunctor.StrongTrans.vcomp uw (W.W.inclusionOver X).left))
    (e : yoneda.obj S ≅ R.space) :
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points (schemeOverAsStack Z).X) :=
      dmFiniteTypeProperStacks.pointsTopology (schemeOverAsStack Z).X
    topologicalKrullDim
      (((Classical.choose (exists_continuous_points_map_mk p.left)) ⁻¹'
          Set.range (Classical.choose
            (exists_continuous_points_map_mk (W.W.inclusionOver X).left)) :
        Set (dmFiniteTypeProperStacks.points (schemeOverAsStack Z).X))) ≤
      topologicalKrullDim S := by
    classical
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points (schemeOverAsStack Z).X) :=
      dmFiniteTypeProperStacks.pointsTopology (schemeOverAsStack Z).X
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points X.X) :=
      dmFiniteTypeProperStacks.pointsTopology X.X
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology W.W.toStack
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points (schemeStack S)) :=
      dmFiniteTypeProperStacks.pointsTopology (schemeStack S)
    -- The points map of the `Z`-side projection: continuous, onto the preimage, with the
    -- fibration property over the preimage (child lemma).
    set ψ : dmFiniteTypeProperStacks.points (schemeStack S) →
        dmFiniteTypeProperStacks.points (schemeOverAsStack Z).X :=
      Classical.choose (exists_continuous_points_map_mk
        (HodgeAtoms.schemeStackMap (yoneda.preimage (e.hom ≫ R.toSource)))) with hψdef
    obtain ⟨hψcont, hψrange, hψfib⟩ :=
      finite_cover_base_change_points_surjective X hX Z p hcover hZ W UW uw het hsj S R e
    set C : Set (dmFiniteTypeProperStacks.points (schemeOverAsStack Z).X) :=
      (Classical.choose (exists_continuous_points_map_mk p.left)) ⁻¹'
        Set.range (Classical.choose
          (exists_continuous_points_map_mk (W.W.inclusionOver X).left)) with hCdef
    -- The chosen points map of the inclusion of `W` is the closed embedding of point spaces.
    obtain ⟨ιW, hιWclosed, hιWspec⟩ := W.W.exists_isClosedEmbedding_points
    have hWp : Classical.choose
        (exists_continuous_points_map_mk (W.W.inclusionOver X).left) = ιW := by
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
    have hfpcont : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology
        (schemeOverAsStack Z).X) (dmFiniteTypeProperStacks.pointsTopology X.X)
        (Classical.choose (exists_continuous_points_map_mk p.left)) :=
      (Classical.choose_spec (exists_continuous_points_map_mk p.left)).1
    have hCclosed : @IsClosed _ (dmFiniteTypeProperStacks.pointsTopology
        (schemeOverAsStack Z).X) C := by
      rw [hCdef, hWp]
      exact hιWclosed.isClosed_range.preimage hfpcont
    -- The point space of the `Z`-side is quasi-sober, hence so is its closed subset `C`.
    have hQS : QuasiSober (dmFiniteTypeProperStacks.points (schemeOverAsStack Z).X) :=
      stackPoints_quasiSober (schemeOverAsStack Z) hZ
    have hQSC : QuasiSober C := by
      constructor
      intro T hTirr hTclosed
      obtain ⟨F, hFclosed, hTF⟩ := isClosed_induced_iff.mp hTclosed
      have himgclosed : IsClosed ((Subtype.val : C →
          dmFiniteTypeProperStacks.points (schemeOverAsStack Z).X) '' T) := by
        rw [← hTF, Subtype.image_preimage_val]
        exact hCclosed.inter hFclosed
      have himgirr : IsIrreducible ((Subtype.val : C →
          dmFiniteTypeProperStacks.points (schemeOverAsStack Z).X) '' T) :=
        hTirr.image _ (fun x _ => continuous_subtype_val.continuousWithinAt)
      obtain ⟨η, hη⟩ := hQS.sober himgirr himgclosed
      have hηCF : closure ({η} : Set
          (dmFiniteTypeProperStacks.points (schemeOverAsStack Z).X)) = C ∩ F := by
        rw [hη, ← hTF, Subtype.image_preimage_val]
      have hηin : η ∈ closure ({η} : Set
          (dmFiniteTypeProperStacks.points (schemeOverAsStack Z).X)) :=
        subset_closure (Set.mem_singleton η)
      have hηmem : η ∈ C ∩ F := by
        have h2 : η ∈ closure ({η} : Set
            (dmFiniteTypeProperStacks.points (schemeOverAsStack Z).X)) :=
          subset_closure (Set.mem_singleton η)
        rw [hηCF] at h2
        exact h2
      have hηC : η ∈ C := hηmem.1
      have hηF : η ∈ F := hηmem.2
      refine ⟨⟨η, hηC⟩, ?_⟩
      show closure ({⟨η, hηC⟩} : Set C) = T
      rw [Topology.IsInducing.closure_eq_preimage_closure_image
        (Topology.IsInducing.subtypeVal (t := C))]
      have himg : (Subtype.val : C →
          dmFiniteTypeProperStacks.points (schemeOverAsStack Z).X) '' {⟨η, hηC⟩} = {η} := by
        simp
      rw [himg, hηCF, Set.preimage_inter]
      have hvalC : (Subtype.val : C →
          dmFiniteTypeProperStacks.points (schemeOverAsStack Z).X) ⁻¹' C = Set.univ :=
        Set.eq_univ_of_forall fun x => Set.mem_preimage.2 x.property
      rw [hvalC, Set.univ_inter, ← hTF]
    -- The points map of `S` restricted to `C` is surjective, continuous, and a fibration for the
    -- specialization order of the subspace `C`.
    have hmem : ∀ a : dmFiniteTypeProperStacks.points (schemeStack S), ψ a ∈ C := fun a => by
      rw [← hψrange.trans hCdef.symm]
      exact Set.mem_range_self a
    have hψ'surj : Function.Surjective
        (fun a : dmFiniteTypeProperStacks.points (schemeStack S) => (⟨ψ a, hmem a⟩ : C)) := by
      rintro ⟨c, hc⟩
      rw [← hψrange.trans hCdef.symm] at hc
      obtain ⟨a, ha⟩ := hc
      exact ⟨a, Subtype.ext ha⟩
    have hψ'cont : Continuous
        (fun a : dmFiniteTypeProperStacks.points (schemeStack S) => (⟨ψ a, hmem a⟩ : C)) :=
      Continuous.subtype_mk hψcont hmem
    have hψ'gen : @GeneralizingMap _ _
        (dmFiniteTypeProperStacks.pointsTopology (schemeStack S)) _
        (fun a : dmFiniteTypeProperStacks.points (schemeStack S) => (⟨ψ a, hmem a⟩ : C)) := by
      intro a b hb
      have hb' : (b : dmFiniteTypeProperStacks.points (schemeOverAsStack Z).X) ⤳ ψ a :=
        (Topology.IsInducing.specializes_iff
          (Topology.IsInducing.subtypeVal (t := C))).mpr hb
      obtain ⟨a', ha'a, ha'eq⟩ := hψfib a b hb' b.property
      exact ⟨a', ha'a, Subtype.ext ha'eq⟩
    have hbound : topologicalKrullDim C ≤
        topologicalKrullDim (dmFiniteTypeProperStacks.points (schemeStack S)) :=
      GeneralizingMap.topologicalKrullDim_le_of_surjective hψ'gen hψ'cont hψ'surj
    have hhomeo : topologicalKrullDim (dmFiniteTypeProperStacks.points (schemeStack S)) =
        topologicalKrullDim S :=
      IsHomeomorph.topologicalKrullDim_eq _
        (isHomeomorph_stackPointsOfScheme_id S) |>.symm
    exact hbound.trans hhomeo.le

end HodgeAtoms.Stack
