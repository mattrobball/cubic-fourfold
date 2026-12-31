module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_presentation_partition
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.Concepts.clopen_substack_loci
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.qc_uc
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».scheme_stack_map_app_obj_point
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.closed_substack_mem_of_points_eq
import HodgeAtoms.Nodes.«def».chow.stack_points.api
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.def.stack_layer.stacks_bridge.separated_descent_cover_isom_pointwise

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A finite clopen partition of a stack pulls back along a map from a scheme `W` to an open cover
of `W` whose members map into the pieces. -/
theorem exists_opens_cover_over_pieces {S : Scheme.{u}} {X : StackOver S} {ι : Type} [Finite ι]
    (part : ConePresentationPartition X ι) (W : Scheme.{u})
    (p : StackInGroupoids.Hom (schemeStack W) X.X) :
    ∃ V : ι → W.Opens, (∀ w : W, ∃ i, w ∈ V i) ∧
      ∀ (i : ι) (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
        (z : (schemeStack (V i).toScheme).toSchPseudofunctor.obj T),
        (part.piece i).objects.prop T
          ((((HodgeAtoms.schemeStackMap (V i).ι).vcomp p).app T).toFunctor.obj z) := by
  let wW : (schemeStack W).toSchPseudofunctor.obj ⟨op W⟩ :=
    (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj W) (op W)).symm (𝟙 W)
  let x0 : X.X.toSchPseudofunctor.obj ⟨op W⟩ := (p.app ⟨op W⟩).toFunctor.obj wW
  choose V hVc hV using fun i => part.exists_clopen_mem_iff i W x0
  refine ⟨V, fun w => ?_, fun i T z => ?_⟩
  · let F : Scheme.{u} := Spec (W.residueField w)
    let hF : IsSpecOfField F := ⟨W.residueField w, Field.toIsField _, ⟨Iso.refl _⟩⟩
    let g : F ⟶ W := W.fromSpecResidueField w
    let xF := (X.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x0
    have hmem : (Quot.mk _ ⟨F, hF, xF⟩ : StackPoints X.X) ∈
        (⋃ i, (Set.range (points_map_continuous ((part.piece i).inclusionOver X).left).choose :
          Set (StackPoints X.X))) := by
      rw [part.covers]; trivial
    obtain ⟨j, z, hz⟩ := Set.mem_iUnion.mp hmem
    induction z using Quot.ind with
    | mk b =>
      have hprop : (part.piece j).objects.prop ⟨op F⟩ xF :=
        ClosedSubstack.mem_of_points_eq (part.piece j) ⟨F, hF, xF⟩ ⟨b.S, b.isSpecOfField, b.x.obj⟩
          (hz.symm.trans (pointsMap_mk ((part.piece j).inclusionOver X).left b.S b.isSpecOfField
            b.x)) b.x.property
      have : Nonempty F := (isSpecOfField_subsingleton hF).2
      have hv := (hV j F g).mp hprop (Classical.arbitrary F)
      rw [show g (Classical.arbitrary F) = w from W.fromSpecResidueField_apply w _] at hv
      exact ⟨j, hv⟩
  · rcases T with ⟨Tas⟩
    let e := Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (V i).toScheme) Tas
    let a : Tas.unop ⟶ (V i).toScheme := e z
    let g : Tas.unop ⟶ W := a ≫ (V i).ι
    have hbase : (part.piece i).objects.prop ⟨Tas⟩
        ((X.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x0) :=
      (hV i Tas.unop g).mpr fun v => by
        change (V i).ι (a v) ∈ (V i : Set W)
        rw [← Scheme.Opens.range_ι (U := V i)]
        exact Set.mem_range_self (a v)
    let gW : (schemeStack W).toSchPseudofunctor.obj ⟨Tas⟩ :=
      (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj W) Tas).symm g
    have hg : ((schemeStack W).toSchPseudofunctor.map g.op.toLoc).toFunctor.obj wW = gW := by
      have h := StacksBridge.schemeStack_map_toLoc_mapObj (S := W) g.op (𝟙 W)
      rw [StacksBridge.mapObj_eq (𝟙 W), StacksBridge.mapObj_eq (g.op.unop ≫ 𝟙 W),
        Category.comp_id] at h
      exact h
    have hnat : (p.app ⟨Tas⟩).toFunctor.obj gW ≅
        (X.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x0 := by
      have h := (Cat.Hom.toNatIso (p.naturality g.op.toLoc)).app wW
      change (p.app ⟨Tas⟩).toFunctor.obj
        (((schemeStack W).toSchPseudofunctor.map g.op.toLoc).toFunctor.obj wW) ≅ _ at h
      rw [hg] at h
      exact h
    have hz : (((HodgeAtoms.schemeStackMap (V i).ι).vcomp p).app ⟨Tas⟩).toFunctor.obj z =
        (p.app ⟨Tas⟩).toFunctor.obj gW := by
      rw [show z = e.symm a from (e.symm_apply_apply z).symm]
      exact congrArg (p.app ⟨Tas⟩).toFunctor.obj (schemeStackMap_app_obj_point (V i).ι a)
    rw [hz]
    have := (part.piece i).isClosedUnderIsomorphisms
    exact ((part.piece i).objects.prop ⟨Tas⟩).prop_of_iso hnat.symm hbase

end HodgeAtoms.Stack
