module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site_public.topology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site.api
public import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site_public.precoverage.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site_public.topology.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_precoverage_stable_base_change.points_lift_of_presheaf_isPullback
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.iso_isEtaleSpaceHom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.simplicialCotangentChartRestrictionIso
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.stacks_08F4_dm_derived_pullback_qcoh_children.stacks_08F4_ringed_site_equivalence
import Mathlib.CategoryTheory.Sites.Continuous
import Mathlib.CategoryTheory.Sites.Pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.underlying_inverse_image_identification.api
import HodgeAtoms.Nodes.Concepts.simplicial_lisse_module_extension.covering_pullback

/-! # Reindexing the total étale site along a functor on indices

For `G : C ⥤ C` and a diagram `D : Cᵒᵖ ⥤ AlgSpace`, restricting along `G`
gives a functor from the total étale site of `G.op ⋙ D` to that of `D`,
sending a chart `W ⟶ D (G n)` to itself read in degree `G n`. It is
continuous and cocontinuous for the total étale topologies. The pullback of a
chart map with invertible indexing component along an arbitrary chart map is
the levelwise fibre product of the underlying algebraic spaces in the degree
of the second map. -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack.SimplicialSpaceEtaleSite

universe u v w

variable {C : Type v} [Category.{w} C] {D : Cᵒᵖ ⥤ AlgSpace.{u}}

set_option backward.isDefEq.respectTransparency false in
/-- A chart map whose underlying map of algebraic spaces is étale in the
form used by the precoverage (through the `source` functor) implies the same
for its left component. -/
theorem isEtaleSpaceHom_hom_left_of_source {U W : SimplicialSpaceEtaleSite D}
    (t : W ⟶ U) (ht : IsEtaleSpaceHom ((source).map t)) :
    IsEtaleSpaceHom t.hom.left :=
  ht

/-- Reindexing a chart of `G.op ⋙ D` at degree `n` as a chart of `D` at
degree `G n`, with the same underlying space and structure map. -/
def reindexObj (G : C ⥤ C) (D : Cᵒᵖ ⥤ AlgSpace.{u})
    (U : SimplicialSpaceEtaleSite (G.op ⋙ D)) : SimplicialSpaceEtaleSite D :=
  ⟨⟨(ObjectProperty.FullSubcategory.obj U).left,
    G.op.obj (ObjectProperty.FullSubcategory.obj U).right,
    (ObjectProperty.FullSubcategory.obj U).hom⟩,
    ObjectProperty.FullSubcategory.property U⟩

/-- Reindexing a chart map of `G.op ⋙ D` as a chart map of `D`: the same map
of underlying spaces and the image of its indexing map under `G`. -/
def reindexMap (G : C ⥤ C) (D : Cᵒᵖ ⥤ AlgSpace.{u})
    {U V : SimplicialSpaceEtaleSite (G.op ⋙ D)} (f : U ⟶ V) :
    reindexObj G D U ⟶ reindexObj G D V :=
  ObjectProperty.homMk ⟨f.hom.left, G.op.map f.hom.right, f.hom.w⟩

/-- Reindexing the total étale site along `G`: charts and chart maps of
`G.op ⋙ D` read in `D` in the reindexed degrees. -/
def reindexFunctor (G : C ⥤ C) (D : Cᵒᵖ ⥤ AlgSpace.{u}) :
    SimplicialSpaceEtaleSite (G.op ⋙ D) ⥤ SimplicialSpaceEtaleSite D where
  obj := reindexObj G D
  map := reindexMap G D
  map_id U := by
    apply ObjectProperty.hom_ext
    refine CommaMorphism.ext ?_ ?_ <;> simp [reindexMap, reindexObj]
  map_comp f g := by
    apply ObjectProperty.hom_ext
    refine CommaMorphism.ext ?_ ?_
    · simp [reindexMap, reindexObj]
    · simp [reindexMap, reindexObj, Functor.map_comp]

theorem reindexFunctor_obj (G : C ⥤ C) (U : SimplicialSpaceEtaleSite (G.op ⋙ D)) :
    ObjectProperty.FullSubcategory.obj ((reindexFunctor G D).obj U) =
      ⟨(ObjectProperty.FullSubcategory.obj U).left,
        G.op.obj (ObjectProperty.FullSubcategory.obj U).right,
        (ObjectProperty.FullSubcategory.obj U).hom⟩ := by
  simp only [reindexFunctor, reindexObj]

@[simp]
theorem reindexFunctor_obj_left (G : C ⥤ C) (U : SimplicialSpaceEtaleSite (G.op ⋙ D)) :
    ((ObjectProperty.FullSubcategory.obj ((reindexFunctor G D).obj U))).left =
      (ObjectProperty.FullSubcategory.obj U).left := by
  simp only [reindexFunctor, reindexObj]

@[simp]
theorem reindexFunctor_obj_right (G : C ⥤ C) (U : SimplicialSpaceEtaleSite (G.op ⋙ D)) :
    ((ObjectProperty.FullSubcategory.obj ((reindexFunctor G D).obj U))).right =
      G.op.obj (ObjectProperty.FullSubcategory.obj U).right := by
  simp only [reindexFunctor, reindexObj]

set_option backward.isDefEq.respectTransparency false in
@[simp]
theorem reindexFunctor_source_obj (G : C ⥤ C) (U : SimplicialSpaceEtaleSite (G.op ⋙ D)) :
    (source.obj ((reindexFunctor G D).obj U)) = (source.obj U) := by
  rw [source_obj, source_obj, reindexFunctor_obj]

/-- The fibre product of the underlying algebraic spaces of two chart maps
into a common chart. -/
abbrev rightIsoPullbackSpace {U Y W : SimplicialSpaceEtaleSite D} (t : W ⟶ U)
    (f : Y ⟶ U) : AlgSpace.{u} :=
  ⟨pullback t.hom.left.hom f.hom.left.hom,
    isAlgebraicSpace_pullback _ _
      (ObjectProperty.FullSubcategory.obj W).left.property
      (ObjectProperty.FullSubcategory.obj Y).left.property
      (ObjectProperty.FullSubcategory.obj U).left.property⟩

/-- The second projection of the levelwise fibre product for a chart map is
étale: it is the base change of an étale map of algebraic spaces. -/
theorem isEtaleSpaceHom_rightIsoPullbackSnd {U Y W : SimplicialSpaceEtaleSite D}
    (t : W ⟶ U) (f : Y ⟶ U) (ht : IsEtaleSpaceHom t.hom.left) :
    IsEtaleSpaceHom (ObjectProperty.homMk
      (pullback.snd t.hom.left.hom f.hom.left.hom) :
        rightIsoPullbackSpace t f ⟶ (ObjectProperty.FullSubcategory.obj Y).left) :=
  isEtaleSpaceHom_of_isPullback_fst _ _ _ _
    (IsPullback.of_hasPullback _ _).flip ht

/-- The pullback chart of a chart map `t` with étale underlying map along an
arbitrary chart map `f`: the fibre product of the underlying spaces in the
degree of `Y`. -/
def rightIsoPullbackObj {U Y W : SimplicialSpaceEtaleSite D} (t : W ⟶ U) (f : Y ⟶ U)
    (ht : IsEtaleSpaceHom t.hom.left) : SimplicialSpaceEtaleSite D :=
  ⟨⟨rightIsoPullbackSpace t f,
    (ObjectProperty.FullSubcategory.obj Y).right,
    ObjectProperty.homMk (pullback.snd t.hom.left.hom f.hom.left.hom) ≫
      (ObjectProperty.FullSubcategory.obj Y).hom⟩,
    isEtaleSpaceHom_comp _ _ (isEtaleSpaceHom_rightIsoPullbackSnd t f ht)
      (ObjectProperty.FullSubcategory.property Y)⟩

theorem rightIsoPullbackObj_left {U Y W : SimplicialSpaceEtaleSite D} (t : W ⟶ U)
    (f : Y ⟶ U) (ht : IsEtaleSpaceHom t.hom.left) :
    (ObjectProperty.FullSubcategory.obj (rightIsoPullbackObj t f ht)).left = rightIsoPullbackSpace t f := by
  simp only [rightIsoPullbackObj]

theorem rightIsoPullbackObj_right {U Y W : SimplicialSpaceEtaleSite D} (t : W ⟶ U)
    (f : Y ⟶ U) (ht : IsEtaleSpaceHom t.hom.left) :
    (ObjectProperty.FullSubcategory.obj (rightIsoPullbackObj t f ht)).right =
      (ObjectProperty.FullSubcategory.obj Y).right := by
  simp only [rightIsoPullbackObj]

/-- The projection from the right-iso pullback chart to `Y`. -/
def rightIsoPullbackFst {U Y W : SimplicialSpaceEtaleSite D} (t : W ⟶ U) (f : Y ⟶ U)
    (ht : IsEtaleSpaceHom t.hom.left) : rightIsoPullbackObj t f ht ⟶ Y :=
  ObjectProperty.homMk ⟨(ObjectProperty.homMk
    (pullback.snd t.hom.left.hom f.hom.left.hom) :
      rightIsoPullbackSpace t f ⟶ (ObjectProperty.FullSubcategory.obj Y).left),
    𝟙 (ObjectProperty.FullSubcategory.obj Y).right, by
    simp [rightIsoPullbackObj]⟩

/-- The projection from the right-iso pullback chart to `W`. -/
def rightIsoPullbackSnd {U Y W : SimplicialSpaceEtaleSite D} (t : W ⟶ U) (f : Y ⟶ U)
    [IsIso t.hom.right] (ht : IsEtaleSpaceHom t.hom.left) :
    rightIsoPullbackObj t f ht ⟶ W :=
  ObjectProperty.homMk ⟨(ObjectProperty.homMk
    (pullback.fst t.hom.left.hom f.hom.left.hom) :
      rightIsoPullbackSpace t f ⟶ (ObjectProperty.FullSubcategory.obj W).left),
    f.hom.right ≫ CategoryTheory.inv t.hom.right, by
    have hcond : (ObjectProperty.homMk (pullback.fst t.hom.left.hom f.hom.left.hom) :
          rightIsoPullbackSpace t f ⟶ (ObjectProperty.FullSubcategory.obj W).left) ≫
          t.hom.left =
        (ObjectProperty.homMk (pullback.snd t.hom.left.hom f.hom.left.hom) :
          rightIsoPullbackSpace t f ⟶ (ObjectProperty.FullSubcategory.obj Y).left) ≫
          f.hom.left := by
      apply ObjectProperty.hom_ext
      exact pullback.condition
    have hw_t : t.hom.left ≫ (ObjectProperty.FullSubcategory.obj U).hom =
        (ObjectProperty.FullSubcategory.obj W).hom ≫ D.map t.hom.right := t.hom.w
    have hw_f : f.hom.left ≫ (ObjectProperty.FullSubcategory.obj U).hom =
        (ObjectProperty.FullSubcategory.obj Y).hom ≫ D.map f.hom.right := f.hom.w
    have hmap : D.map (f.hom.right ≫ CategoryTheory.inv t.hom.right) ≫
          D.map t.hom.right = D.map f.hom.right := by
      rw [← Functor.map_comp, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    simp only [rightIsoPullbackObj]
    apply (cancel_mono (D.map t.hom.right)).mp
    calc ((ObjectProperty.homMk (pullback.fst t.hom.left.hom f.hom.left.hom) :
            rightIsoPullbackSpace t f ⟶ (ObjectProperty.FullSubcategory.obj W).left) ≫
          (ObjectProperty.FullSubcategory.obj W).hom) ≫ D.map t.hom.right
        = (ObjectProperty.homMk (pullback.fst t.hom.left.hom f.hom.left.hom) :
            rightIsoPullbackSpace t f ⟶ (ObjectProperty.FullSubcategory.obj W).left) ≫
            (t.hom.left ≫ (ObjectProperty.FullSubcategory.obj U).hom) := by
          rw [Category.assoc, hw_t]
      _ = (ObjectProperty.homMk (pullback.snd t.hom.left.hom f.hom.left.hom) :
            rightIsoPullbackSpace t f ⟶ (ObjectProperty.FullSubcategory.obj Y).left) ≫
            (f.hom.left ≫ (ObjectProperty.FullSubcategory.obj U).hom) := by
          rw [← Category.assoc, hcond, Category.assoc]
      _ = ((ObjectProperty.homMk (pullback.snd t.hom.left.hom f.hom.left.hom) :
            rightIsoPullbackSpace t f ⟶ (ObjectProperty.FullSubcategory.obj Y).left) ≫
            (ObjectProperty.FullSubcategory.obj Y).hom) ≫ D.map f.hom.right := by
          rw [hw_f, ← Category.assoc]
      _ = (((ObjectProperty.homMk (pullback.snd t.hom.left.hom f.hom.left.hom) :
            rightIsoPullbackSpace t f ⟶ (ObjectProperty.FullSubcategory.obj Y).left) ≫
            (ObjectProperty.FullSubcategory.obj Y).hom) ≫
            D.map (f.hom.right ≫ CategoryTheory.inv t.hom.right)) ≫ D.map t.hom.right := by
          rw [← hmap]
          simp only [Category.assoc]⟩

set_option backward.isDefEq.respectTransparency false in
/-- The right-iso pullback chart is a pullback in the total étale site. -/
theorem rightIsoPullback_isPullback {U Y W : SimplicialSpaceEtaleSite D} (t : W ⟶ U)
    (f : Y ⟶ U) [IsIso t.hom.right] (ht : IsEtaleSpaceHom t.hom.left) :
    IsPullback (rightIsoPullbackFst t f ht) (rightIsoPullbackSnd t f ht) f t := by
  have heq : rightIsoPullbackFst t f ht ≫ f = rightIsoPullbackSnd t f ht ≫ t := by
    apply ObjectProperty.hom_ext
    refine CommaMorphism.ext ?_ ?_
    · apply ObjectProperty.hom_ext
      simp only [rightIsoPullbackFst, rightIsoPullbackSnd,
        ObjectProperty.FullSubcategory.comp_hom, Comma.comp_left,
        ObjectProperty.homMk_hom]
      exact (pullback.condition).symm
    · show (𝟙 (ObjectProperty.FullSubcategory.obj Y).right) ≫ f.hom.right =
        (f.hom.right ≫ CategoryTheory.inv t.hom.right) ≫ t.hom.right
      rw [Category.id_comp, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  refine IsPullback.of_isLimit' ⟨heq⟩ (PullbackCone.IsLimit.mk heq
    (fun s => ObjectProperty.homMk ⟨ObjectProperty.homMk
      (pullback.lift s.snd.hom.left.hom s.fst.hom.left.hom
        (congrArg (fun m => m.hom.left.hom) s.condition).symm),
      s.fst.hom.right, by
      apply ObjectProperty.hom_ext
      show pullback.lift s.snd.hom.left.hom s.fst.hom.left.hom _ ≫
          pullback.snd t.hom.left.hom f.hom.left.hom ≫
            (ObjectProperty.FullSubcategory.obj Y).hom.hom =
        (ObjectProperty.FullSubcategory.obj s.pt).hom.hom ≫ (D.map s.fst.hom.right).hom
      rw [← Category.assoc, pullback.lift_snd]
      exact congrArg (fun h => h.hom) s.fst.hom.w⟩)
    (fun s => by
      apply ObjectProperty.hom_ext
      refine CommaMorphism.ext ?_ ?_
      · apply ObjectProperty.hom_ext
        show pullback.lift s.snd.hom.left.hom s.fst.hom.left.hom _ ≫
            pullback.snd t.hom.left.hom f.hom.left.hom = s.fst.hom.left.hom
        exact pullback.lift_snd _ _ _
      · simp only [rightIsoPullbackFst, ObjectProperty.FullSubcategory.comp_hom,
          Comma.comp_right, ObjectProperty.homMk_hom]
        exact Category.comp_id _)
    (fun s => by
      apply ObjectProperty.hom_ext
      refine CommaMorphism.ext ?_ ?_
      · apply ObjectProperty.hom_ext
        show pullback.lift s.snd.hom.left.hom s.fst.hom.left.hom _ ≫
            pullback.fst t.hom.left.hom f.hom.left.hom = s.snd.hom.left.hom
        exact pullback.lift_fst _ _ _
      · show s.fst.hom.right ≫ (f.hom.right ≫ CategoryTheory.inv t.hom.right) =
          s.snd.hom.right
        have hcondR : s.fst.hom.right ≫ f.hom.right =
            s.snd.hom.right ≫ t.hom.right :=
          congrArg (fun m => m.hom.right) s.condition
        rw [← Category.assoc, hcondR, Category.assoc, IsIso.hom_inv_id, Category.comp_id])
    (fun s m hm1 hm2 => by
      apply ObjectProperty.hom_ext
      refine CommaMorphism.ext ?_ ?_
      · apply ObjectProperty.hom_ext
        apply pullback.hom_ext
        · show m.hom.left.hom ≫ pullback.fst t.hom.left.hom f.hom.left.hom =
            pullback.lift s.snd.hom.left.hom s.fst.hom.left.hom _ ≫
              pullback.fst t.hom.left.hom f.hom.left.hom
          rw [pullback.lift_fst]
          exact congrArg (fun h => h.hom.left.hom) hm2
        · show m.hom.left.hom ≫ pullback.snd t.hom.left.hom f.hom.left.hom =
            pullback.lift s.snd.hom.left.hom s.fst.hom.left.hom _ ≫
              pullback.snd t.hom.left.hom f.hom.left.hom
          rw [pullback.lift_snd]
          exact congrArg (fun h => h.hom.left.hom) hm1
      · have h : m.hom.right ≫ 𝟙 (ObjectProperty.FullSubcategory.obj Y).right =
            s.fst.hom.right :=
          congrArg (fun h => h.hom.right) hm1
        exact (Category.comp_id _).symm.trans h))

/-- Reindexing preserves pullbacks of covering chart maps: both cones are
the explicit right-iso pullback charts, with the same underlying fibre
product of algebraic spaces. -/
theorem precoverage_pullbacksPreservedBy_reindex (G : C ⥤ C) (D : Cᵒᵖ ⥤ AlgSpace.{u}) :
    (precoverage (G.op ⋙ D)).PullbacksPreservedBy (reindexFunctor G D) where
  preservesPairwisePullbacks_of_mem X R hR := by
    refine ⟨fun {Y' Z' f g} hf hg => ?_⟩
    obtain ⟨hgiso, hget⟩ := (((precoverage_mem_iff _ _ _ _).mp hR).1) g hg
    haveI : IsIso g.hom.right := hgiso
    have hgetl := isEtaleSpaceHom_hom_left_of_source g hget
    have hc : IsLimit (PullbackCone.mk (rightIsoPullbackFst g f hgetl)
        (rightIsoPullbackSnd g f hgetl) (rightIsoPullback_isPullback g f hgetl).w) :=
      (rightIsoPullback_isPullback g f hgetl).isLimit
    haveI : IsIso ((reindexFunctor G D).map g).hom.right := by
      show IsIso (G.op.map g.hom.right)
      infer_instance
    have hvetl : IsEtaleSpaceHom ((reindexFunctor G D).map g).hom.left := hgetl
    have hPBt := rightIsoPullback_isPullback ((reindexFunctor G D).map g)
      ((reindexFunctor G D).map f) hvetl
    have hmap : IsPullback ((reindexFunctor G D).map (rightIsoPullbackFst g f hgetl))
        ((reindexFunctor G D).map (rightIsoPullbackSnd g f hgetl))
        ((reindexFunctor G D).map f) ((reindexFunctor G D).map g) :=
      hPBt.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    have hlim1 : IsLimit (PullbackCone.mk
        ((reindexFunctor G D).map (rightIsoPullbackFst g f hgetl))
        ((reindexFunctor G D).map (rightIsoPullbackSnd g f hgetl)) hmap.w) :=
      hmap.isLimit
    have hlim2 : IsLimit ((Cone.postcompose
        (diagramIsoCospan (cospan f g ⋙ reindexFunctor G D)).hom).obj
        ((reindexFunctor G D).mapCone (PullbackCone.mk
          (rightIsoPullbackFst g f hgetl) (rightIsoPullbackSnd g f hgetl)
          (rightIsoPullback_isPullback g f hgetl).w))) :=
      IsLimit.ofIsoLimit hlim1 (PullbackCone.isoMk
        ((reindexFunctor G D).mapCone (PullbackCone.mk
          (rightIsoPullbackFst g f hgetl) (rightIsoPullbackSnd g f hgetl)
          (rightIsoPullback_isPullback g f hgetl).w))).symm
    refine (preservesLimit_iff_isLimit_mapCone hc).mpr ⟨?_⟩
    exact (IsLimit.postcomposeInvEquiv
      (diagramIsoCospan (cospan f g ⋙ reindexFunctor G D)).symm _) hlim2
    · apply ObjectProperty.hom_ext
      refine CommaMorphism.ext ?_ ?_
      · exact (congrArg (fun m => m.hom.left) (Category.comp_id
          (rightIsoPullbackFst ((reindexFunctor G D).map g)
            ((reindexFunctor G D).map f) hvetl))).trans
          (congrArg (fun m => m.hom.left) (Category.id_comp
            ((reindexFunctor G D).map (rightIsoPullbackFst g f hgetl)))).symm
      · exact (congrArg (fun m => m.hom.right) (Category.comp_id
          (rightIsoPullbackFst ((reindexFunctor G D).map g)
            ((reindexFunctor G D).map f) hvetl))).trans
          ((CategoryTheory.Functor.map_id G.op _).symm.trans
            (congrArg (fun m => m.hom.right) (Category.id_comp
              ((reindexFunctor G D).map (rightIsoPullbackFst g f hgetl)))).symm)
    · apply ObjectProperty.hom_ext
      refine CommaMorphism.ext ?_ ?_
      · exact (congrArg (fun m => m.hom.left) (Category.comp_id
          (rightIsoPullbackSnd ((reindexFunctor G D).map g)
            ((reindexFunctor G D).map f) hvetl))).trans
          (congrArg (fun m => m.hom.left) (Category.id_comp
            ((reindexFunctor G D).map (rightIsoPullbackSnd g f hgetl)))).symm
      · have hm : (rightIsoPullbackSnd ((reindexFunctor G D).map g)
              ((reindexFunctor G D).map f) hvetl).hom.right =
            ((reindexFunctor G D).map (rightIsoPullbackSnd g f hgetl)).hom.right := by
          simp only [rightIsoPullbackSnd, reindexFunctor, reindexMap,
            ObjectProperty.homMk_hom]
          exact (congrArg _ (CategoryTheory.Functor.map_inv G.op g.hom.right)).symm.trans
            (CategoryTheory.Functor.map_comp G.op _ _).symm
        exact (congrArg (fun m => m.hom.right) (Category.comp_id
          (rightIsoPullbackSnd ((reindexFunctor G D).map g)
            ((reindexFunctor G D).map f) hvetl))).trans
          (hm.trans (congrArg (fun m => m.hom.right) (Category.id_comp
            ((reindexFunctor G D).map (rightIsoPullbackSnd g f hgetl)))).symm)
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- Reindexing along `G` is continuous for the total étale topologies. -/
instance reindex_isContinuous (G : C ⥤ C) (D : Cᵒᵖ ⥤ AlgSpace.{u}) :
    (reindexFunctor G D).IsContinuous (topology (G.op ⋙ D)) (topology D) := by
  have hE : ∀ {A B E : AlgSpace.{u}} (a : A ⟶ B) (b : B ⟶ E),
      IsEtaleSpaceHom a → IsEtaleSpaceHom b → IsEtaleSpaceHom (a ≫ b) :=
    fun a b ha hb => isEtaleSpaceHom_comp a b ha hb
  haveI := precoverage_isStableUnderBaseChange (X := D) (P := @IsEtaleSpaceHom) hE
  haveI := precoverage_isStableUnderBaseChange (X := G.op ⋙ D) (P := @IsEtaleSpaceHom) hE
  haveI := precoverage_hasPullbacks (X := D) (P := @IsEtaleSpaceHom) hE
  haveI := precoverage_hasPullbacks (X := G.op ⋙ D) (P := @IsEtaleSpaceHom) hE
  haveI := precoverage_pullbacksPreservedBy_reindex G D
  rw [topology_eq, topology_eq]
  refine Functor.isContinuous_toGrothendieck_of_pullbacksPreservedBy
    (reindexFunctor G D) (precoverage (G.op ⋙ D)) (precoverage D) ?_
  intro U R hR
  rw [precoverage_mem_iff] at hR
  rw [Precoverage.mem_comap_iff, precoverage_mem_iff]
  obtain ⟨h1, h2⟩ := hR
  refine ⟨?_, ?_⟩
  · intro W' a ha
    cases ha with
    | of hf =>
      rename_i f
      obtain ⟨hiso, het⟩ := h1 f hf
      haveI : IsIso f.hom.right := hiso
      refine ⟨?_, ?_⟩
      · show IsIso (G.op.map f.hom.right)
        infer_instance
      · exact het
  · intro x
    obtain ⟨W, f, hf, w, hw⟩ := h2 x
    exact ⟨(reindexFunctor G D).obj W, (reindexFunctor G D).map f,
      Presieve.map.of hf, w, hw⟩

/-- Reindexing along `G` is cocontinuous for the total étale topologies:
pulling back a covering sieve along a reindexed chart factors through the
levelwise fibre product in the reindexed degree. -/
instance reindex_isCocontinuous (G : C ⥤ C) (D : Cᵒᵖ ⥤ AlgSpace.{u}) :
    (reindexFunctor G D).IsCocontinuous (topology (G.op ⋙ D)) (topology D) := by
  classical
  set F := reindexFunctor G D with hFdef
  have key : ∀ (X : SimplicialSpaceEtaleSite D) (S : Sieve X),
      Precoverage.Saturate (precoverage D) X S →
      ∀ (W : SimplicialSpaceEtaleSite (G.op ⋙ D)) (f0 : F.obj W ⟶ X),
        (S.pullback f0).functorPullback F ∈ (topology (G.op ⋙ D)) W := by
    intro X S hS
    induction hS with
    | of X R0 hR0 =>
      intro W f0
      rw [precoverage_mem_iff] at hR0
      obtain ⟨hR0iso, hR0surj⟩ := hR0
      let P : Presieve W := fun {Z} (g : Z ⟶ W) =>
        IsIso g.hom.right ∧ IsEtaleSpaceHom ((source).map g) ∧
          Sieve.generate R0 (F.map g ≫ f0)
      have hPcov : Sieve.generate P ∈ (topology (G.op ⋙ D)) W := by
        rw [topology_eq]
        refine Precoverage.generate_mem_toGrothendieck ?_
        rw [precoverage_mem_iff]
        refine ⟨fun {Z} g hg => ⟨hg.1, hg.2.1⟩, ?_⟩
        intro xw
        obtain ⟨Y, h, hhR, y, hy⟩ :=
          hR0surj (Points.map (source.map f0).hom xw)
        obtain ⟨hhiso, hhet⟩ := hR0iso h hhR
        haveI : IsIso h.hom.right := hhiso
        let sh := (source).map h
        let sf := (source).map f0
        let Pspace : AlgSpace.{u} := ⟨pullback sh.hom sf.hom,
          isAlgebraicSpace_pullback _ _ (source.obj Y).property
            (source.obj W).property (source.obj X).property⟩
        let p1 : Pspace ⟶ (source).obj Y := ⟨pullback.fst _ _⟩
        let p2 : Pspace ⟶ (source).obj W := ⟨pullback.snd _ _⟩
        have hpb : IsPullback p1.hom p2.hom sh.hom sf.hom :=
          IsPullback.of_hasPullback _ _
        have hp2et : IsEtaleSpaceHom p2 :=
          isEtaleSpaceHom_of_isPullback_fst p2 p1 sf sh hpb.flip hhet
        obtain ⟨zpt, hzpt⟩ :=
          points_lift_of_presheaf_isPullback hpb.flip xw y hy.symm
        let φZ : Pspace ⟶ D.obj (G.op.obj (ObjectProperty.FullSubcategory.obj W).right) :=
          p2 ≫ (ObjectProperty.FullSubcategory.obj W).hom
        have hφZet : IsEtaleSpaceHom φZ :=
          isEtaleSpaceHom_comp p2 _ hp2et (ObjectProperty.FullSubcategory.property W)
        let Zobj : SimplicialSpaceEtaleSite (G.op ⋙ D) :=
          ⟨⟨Pspace, (ObjectProperty.FullSubcategory.obj W).right, φZ⟩, hφZet⟩
        let g : Zobj ⟶ W := ObjectProperty.homMk ⟨p2, 𝟙 _, by
          show p2 ≫ (ObjectProperty.FullSubcategory.obj W).hom =
            (p2 ≫ (ObjectProperty.FullSubcategory.obj W).hom) ≫
              (G.op ⋙ D).map (𝟙 _)
          simp⟩
        let rs : (ObjectProperty.FullSubcategory.obj (F.obj W)).right ⟶
            (ObjectProperty.FullSubcategory.obj Y).right :=
          f0.hom.right ≫ CategoryTheory.inv h.hom.right
        have hrs : rs ≫ h.hom.right = f0.hom.right := by
          show (f0.hom.right ≫ CategoryTheory.inv h.hom.right) ≫ h.hom.right =
            f0.hom.right
          rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
        have hf0w : sf ≫ (ObjectProperty.FullSubcategory.obj X).hom =
            (ObjectProperty.FullSubcategory.obj W).hom ≫ D.map f0.hom.right :=
          f0.hom.w
        have hhw : sh ≫ (ObjectProperty.FullSubcategory.obj X).hom =
            (ObjectProperty.FullSubcategory.obj Y).hom ≫ D.map h.hom.right :=
          h.hom.w
        have hpbw : p1 ≫ sh = p2 ≫ sf := by
          apply ObjectProperty.hom_ext
          exact hpb.w
        have hw : p1 ≫ (ObjectProperty.FullSubcategory.obj Y).hom =
            φZ ≫ D.map rs := by
          haveI : IsIso (D.map h.hom.right) := Functor.map_isIso D h.hom.right
          apply (cancel_mono (D.map h.hom.right)).mp
          calc (p1 ≫ (ObjectProperty.FullSubcategory.obj Y).hom) ≫ D.map h.hom.right
              = p1 ≫ (sh ≫ (ObjectProperty.FullSubcategory.obj X).hom) :=
                (Category.assoc _ _ _).trans (congrArg (p1 ≫ ·) hhw.symm)
            _ = p2 ≫ (sf ≫ (ObjectProperty.FullSubcategory.obj X).hom) :=
                (Category.assoc _ _ _).symm.trans
                  ((congrArg (· ≫ (ObjectProperty.FullSubcategory.obj X).hom) hpbw).trans
                    (Category.assoc _ _ _))
            _ = (p2 ≫ (ObjectProperty.FullSubcategory.obj W).hom) ≫
                  D.map f0.hom.right :=
                (congrArg (p2 ≫ ·) hf0w).trans (Category.assoc _ _ _).symm
            _ = (φZ ≫ D.map rs) ≫ D.map h.hom.right := by
                change (p2 ≫ (ObjectProperty.FullSubcategory.obj W).hom) ≫
                    D.map f0.hom.right =
                  ((p2 ≫ (ObjectProperty.FullSubcategory.obj W).hom) ≫ D.map rs) ≫
                    D.map h.hom.right
                exact (congrArg
                  (fun t => (p2 ≫ (ObjectProperty.FullSubcategory.obj W).hom) ≫ D.map t)
                  hrs.symm).trans
                  ((congrArg _ (CategoryTheory.Functor.map_comp D rs h.hom.right)).trans
                    (Category.assoc _ _ _).symm)
        let s : F.obj Zobj ⟶ Y := ObjectProperty.homMk ⟨p1, rs, by
          show p1 ≫ (ObjectProperty.FullSubcategory.obj Y).hom = φZ ≫ D.map rs
          exact hw⟩
        have hcomp : F.map g ≫ f0 = s ≫ h := by
          apply ObjectProperty.hom_ext
          refine CommaMorphism.ext ?_ ?_
          · show p2 ≫ sf = p1 ≫ sh
            exact hpbw.symm
          · show G.op.map (𝟙 (ObjectProperty.FullSubcategory.obj W).right) ≫
                f0.hom.right = rs ≫ h.hom.right
            exact (congrArg (· ≫ f0.hom.right)
              (CategoryTheory.Functor.map_id G.op _)).trans
              ((Category.id_comp _).trans hrs.symm)
        refine ⟨Zobj, g, ⟨?_, ?_, ?_⟩, zpt, ?_⟩
        · show IsIso (𝟙 (ObjectProperty.FullSubcategory.obj W).right)
          infer_instance
        · exact hp2et
        · rw [hcomp]
          exact (Sieve.generate R0).downward_closed
            (Sieve.le_generate R0 Y h hhR) s
        · exact hzpt
      refine GrothendieckTopology.superset_covering _ ?_ hPcov
      rw [Sieve.generate_le_iff]
      intro Z g hg
      exact hg.2.2
    | top X =>
      intro W f0
      rw [Sieve.pullback_top, Sieve.functorPullback_top]
      exact (topology (G.op ⋙ D)).top_mem _
    | pullback X S hS Y f ih =>
      intro W f0
      rw [← Sieve.pullback_comp]
      exact ih W (f0 ≫ f)
    | transitive X S R hS hR ihS ihR =>
      intro W f0
      refine (topology (G.op ⋙ D)).transitive (ihS W f0) _ ?_
      intro Z g hgZ
      have hgS : S (F.map g ≫ f0) := hgZ
      have h1 := ihR hgS Z (𝟙 (F.obj Z))
      rw [Sieve.pullback_id] at h1
      rw [← Sieve.functorPullback_pullback, ← Sieve.pullback_comp]
      exact h1
  constructor
  intro W S hS
  rw [topology_eq] at hS
  have hS' : Precoverage.Saturate (precoverage D) (F.obj W) S := hS
  have hmain := key (F.obj W) S hS' W (𝟙 (F.obj W))
  rwa [Sieve.pullback_id] at hmain

/-- The geometric morphism given by reindexing: its inverse image restricts a sheaf
along `reindexFunctor G D`. -/
def simplicialSpaceEtaleSiteReindexGeometric (G : SemiSimplexCategory ⥤ SemiSimplexCategory)
    (D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}) :
    GeometricMorphism (topology D) (topology (G.op ⋙ D)) :=
  { L := (reindexFunctor G D).sheafPushforwardContinuous (Type (u + 1))
      (topology (G.op ⋙ D)) (topology D)
    R := (reindexFunctor G D).sheafPushforwardCocontinuous (Type (u + 1))
      (topology (G.op ⋙ D)) (topology D)
    adj := (reindexFunctor G D).sheafAdjunctionCocontinuous (Type (u + 1))
      (topology (G.op ⋙ D)) (topology D)
    preservesFiniteLimits := inferInstance }

theorem simplicialSpaceEtaleSiteReindexGeometric_L
    (G : SemiSimplexCategory ⥤ SemiSimplexCategory) (D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}) :
    (simplicialSpaceEtaleSiteReindexGeometric G D).L =
      (reindexFunctor G D).sheafPushforwardContinuous (Type (u + 1))
        (topology (G.op ⋙ D)) (topology D) := by
  rfl

/-- Global functions on a reindexed chart are global functions on the chart. -/
def reindexStructurePresheafIso (G : SemiSimplexCategory ⥤ SemiSimplexCategory)
    (D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}) :
    (SimplicialSpaceEtaleSite.structurePresheaf (G.op ⋙ D) ⋙
        commRingUniverseLift.{0, u + 1}) ≅
      (reindexFunctor G D).op ⋙ (SimplicialSpaceEtaleSite.structurePresheaf D ⋙
        commRingUniverseLift.{0, u + 1}) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro U V f
    ext s
    rfl)

/-- The structure sheaf of the reindexed diagram is the restriction of the structure
sheaf along reindexing. -/
def reindexStructureSheafIso (G : SemiSimplexCategory ⥤ SemiSimplexCategory)
    (D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}) :
    SimplicialSpaceEtaleSite.structureSheaf (G.op ⋙ D) ≅
      ((reindexFunctor G D).sheafPushforwardContinuous CommRingCat.{u + 1}
        (topology (G.op ⋙ D)) (topology D)).obj (SimplicialSpaceEtaleSite.structureSheaf D) :=
  ObjectProperty.isoMk _
    ((isoSheafify _ (simplicialSpaceEtaleSite_structurePresheaf_isSheaf
        (G.op ⋙ D))).symm ≪≫ reindexStructurePresheafIso G D ≪≫
      Functor.isoWhiskerLeft _ (isoSheafify _
        (simplicialSpaceEtaleSite_structurePresheaf_isSheaf D)))

/-- On a function, the structure sheaf comparison of reindexing is the identity. -/
theorem reindexStructureSheafIso_hom_toSheafify
    (G : SemiSimplexCategory ⥤ SemiSimplexCategory) (D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}) :
    toSheafify (topology (G.op ⋙ D)) (SimplicialSpaceEtaleSite.structurePresheaf (G.op ⋙ D) ⋙
        commRingUniverseLift.{0, u + 1}) ≫
      (reindexStructureSheafIso G D).hom.hom =
    (reindexStructurePresheafIso G D).hom ≫ Functor.whiskerLeft (reindexFunctor G D).op
      (toSheafify (topology D) (SimplicialSpaceEtaleSite.structurePresheaf D ⋙
        commRingUniverseLift.{0, u + 1})) := by
  change toSheafify _ _ ≫
      (((isoSheafify _ (simplicialSpaceEtaleSite_structurePresheaf_isSheaf
        (G.op ⋙ D))).symm ≪≫ reindexStructurePresheafIso G D ≪≫
      Functor.isoWhiskerLeft _ (isoSheafify _
        (simplicialSpaceEtaleSite_structurePresheaf_isSheaf D))).hom) = _
  rw [← isoSheafify_hom _ (simplicialSpaceEtaleSite_structurePresheaf_isSheaf (G.op ⋙ D)),
    Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id_assoc, Iso.trans_hom,
    Functor.isoWhiskerLeft_hom, isoSheafify_hom]

/-- The ringed-topos morphism given by reindexing along `G`, with the structure
sheaf of the reindexed diagram identified with the restricted one. -/
def simplicialSpaceEtaleSiteReindexRinged (G : SemiSimplexCategory ⥤ SemiSimplexCategory)
    (D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}) :
    RingedToposMorphism (SimplicialSpaceEtaleSite.structureSheaf D)
      (SimplicialSpaceEtaleSite.structureSheaf (G.op ⋙ D)) :=
  ⟨simplicialSpaceEtaleSiteReindexGeometric G D,
    (ringedInverseImageIsoOfIso (simplicialSpaceEtaleSiteReindexGeometric G D)
      (reindexFunctor G D) (SimplicialSpaceEtaleSite.structureSheaf D) (Iso.refl _)).hom ≫
      (reindexStructureSheafIso G D).inv⟩

/-- The underlying geometric morphism of the reindexing ringed morphism. -/
theorem simplicialSpaceEtaleSiteReindexRinged_geometric
    (G : SemiSimplexCategory ⥤ SemiSimplexCategory) (D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}) :
    (simplicialSpaceEtaleSiteReindexRinged G D).geometric =
      simplicialSpaceEtaleSiteReindexGeometric G D := by
  rfl

/-- The inverse image of the reindexing morphism is restriction of sheaves along
`reindexFunctor G D`. -/
def simplicialSpaceEtaleSiteReindexInverseImageIso
    (G : SemiSimplexCategory ⥤ SemiSimplexCategory) (D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}) :
    (simplicialSpaceEtaleSiteReindexRinged G D).geometric.L ≅
      (reindexFunctor G D).sheafPushforwardContinuous (Type (u + 1))
        (topology (G.op ⋙ D)) (topology D) :=
  Iso.refl _

/-- On underlying sheaves of sets the structure map of reindexing is the inverse of
the structure sheaf comparison. -/
theorem simplicialSpaceEtaleSiteReindexRinged_structureMap_underlying
    (G : SemiSimplexCategory ⥤ SemiSimplexCategory) (D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}) :
    (RingedToposMorphism.underlyingInverseImageIdentification
        (simplicialSpaceEtaleSiteReindexRinged G D).geometric).hom.app
          (SimplicialSpaceEtaleSite.structureSheaf D) ≫
      (sheafCompose (topology (G.op ⋙ D)) (forget CommRingCat.{u + 1})).map
        (simplicialSpaceEtaleSiteReindexRinged G D).structureMap =
    (simplicialSpaceEtaleSiteReindexInverseImageIso G D).hom.app
        ((sheafCompose (topology D) (forget CommRingCat.{u + 1})).obj
          (SimplicialSpaceEtaleSite.structureSheaf D)) ≫
      (sheafCompose (topology (G.op ⋙ D)) (forget CommRingCat.{u + 1})).map
        (reindexStructureSheafIso G D).inv := by
  rw [RingedToposMorphism.underlyingInverseImageIdentification_hom_app_id]
  apply ObjectProperty.hom_ext
  refine NatTrans.ext (funext fun V => ?_)
  refine ConcreteCategory.hom_ext _ _ fun s => ?_
  exact congrArg (fun y => (reindexStructureSheafIso G D).inv.hom.app V y)
    (ringedInverseImageIsoOfIso_hom_app (simplicialSpaceEtaleSiteReindexGeometric G D)
      (reindexFunctor G D) (SimplicialSpaceEtaleSite.structureSheaf D) (Iso.refl _) V s)

end HodgeAtoms.Stack.SimplicialSpaceEtaleSite
