module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».etale_chart_slice
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.marked_section_cotangent_line.chart_local_trivialization_general
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_projective_bundle.etale_chart_slice_inverse_image_restriction
public import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_projective_bundle.etale_chart_slice_ringed_factor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.etaleSchemeChartPullbackSliceIsoGeneral
public import HodgeAtoms.Nodes.def.first_chern_operation_dm_stacks.sheaf_of_modules_is_invertible_module_pullback
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.LocalTriviality
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.LocalBasis
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Over
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_coproduct_chart_object.over_lift
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.def.stack_layer.users.obstruction_theory.scheme_chart_cover_dense
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_presheaf_is_sheaf
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.section_pair_local_cover_lifting.points_surjective_comp_atlas
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_comp
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_space_hom_of_stack_maps
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.api.etalePrecoverage_mem_iff
import HodgeAtoms.Nodes.def.chow.virtual_localization.equivariant_conormal_differential.chart_comparison.pair_restrict
import StacksFrontier.CategoryTheory.Sites.Modules.LocallyBijectiveCovering
import StacksFrontier.CategoryTheory.Sites.LocallyConstant.FiniteTypeLocality
import StacksFrontier.CategoryTheory.Sites.SliceTopos.IteratedSliceSheafification

public section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

/-- The slice-chart objects over the local trivializations of a chart restriction form a
covering family of the étale slice over the chart. -/
theorem relativeChartRestriction_chartCover
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (M : DifferentialStackModules X)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (t : TauCeti.SheafOfModules.LocalTrivializations.{u + 1, u + 1, u + 1}
      ((relativeChartRestriction V).obj M)) :
    ((etaleTopology X.toSchPseudofunctor).over V).CoversTop
      (fun i : t.I => Over.mk (sliceChartArrow hX V (t.X i).object)) := by
  classical
  let F := relativeChartSiteFunctor V
  let Y (i : t.I) : Over V :=
    Over.mk (sliceChartArrow hX V (t.X i).object)
  intro q
  obtain ⟨A, aa, haa⟩ := q.left.V.property.exists_etaleAtlas
  let s0 : AlgSpace.ofScheme.obj A ⟶ q.left.V := ObjectProperty.homMk aa
  have hs0Et : IsEtaleSpaceHom s0 := isEtaleSpaceHom_of_etaleAtlas s0 haa
  have hqEt : IsEtaleSpaceHom (EtaleSiteHom.φ q.hom) :=
    isEtaleSpaceHom_of_stackMaps_repEtale _ _ _
      (EtaleSiteHom.iso q.hom) q.left.isEtale V.isEtale
  let b : AlgSpace.ofScheme.obj A ⟶ V.V := s0 ≫ EtaleSiteHom.φ q.hom
  let B0obj : AlgebraicSpaceEtaleObject (ofAlgSpace V.V).toSchPseudofunctor :=
    { V := AlgSpace.ofScheme.obj A
      v := HodgeAtoms.Stack.ofPresheafHom b.hom
      isEtale := (isEtaleSpaceHom_iff b).1 (isEtaleSpaceHom_comp _ _ hs0Et hqEt) }
  let B0 : InducedCategory
      (AlgebraicSpaceEtaleObject (ofAlgSpace V.V).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace V.V).toSchPseudofunctor =>
        A.object) :=
    (⟨B0obj, A, Iso.refl _⟩ :
      SchemeChartEtaleObjectData (ofAlgSpace V.V).toSchPseudofunctor)
  have hslice : sliceMap B0.object = b := by
    apply ObjectProperty.hom_ext
    ext T x
    rfl
  obtain ⟨s, hsφ, hsp⟩ := etaleSite_overLift
    (sliceChartArrow hX V B0.object) q.hom s0 (by
      change s0 ≫ EtaleSiteHom.φ q.hom = sliceMap B0.object
      rw [hslice])
  let sf : F.obj B0 ⟶ q.left := s
  have hsfp : sf ≫ q.hom = sliceChartArrow hX V B0.object := hsp
  have hsfφ : EtaleSiteHom.φ sf = s0 := hsφ
  have hs_et : IsEtaleSpaceHom (EtaleSiteHom.φ sf) := by
    rw [hsfφ]
    exact hs0Et
  have hsingle : Sieve.ofArrows (fun _ : PUnit.{u + 1} => F.obj B0) (fun _ => sf) ∈
      etaleTopology X.toSchPseudofunctor q.left := by
    apply Precoverage.generate_mem_toGrothendieck
    rw [etalePrecoverage_mem_iff]
    refine ⟨?_, ?_⟩
    · intro Y' f hf
      obtain ⟨i⟩ := hf
      exact hs_et
    · intro x
      obtain ⟨y, hy⟩ := points_map_comp_etaleAtlas_surjective (𝟙 (yoneda.obj A)) (by
        refine ⟨⟨A, 𝟙 _, EtaleAtlas.of_isIso (𝟙 _)⟩, ?_⟩
        simpa using (inferInstance : AlgebraicGeometry.Surjective (𝟙 A))) aa haa x
      exact ⟨F.obj B0, sf, Presieve.ofArrows.mk PUnit.unit, y, by rw [hsfφ]; exact hy⟩
  haveI : F.IsContinuous (schemeObjectSite (ofAlgSpace V.V).toSchPseudofunctor)
      (etaleTopology X.toSchPseudofunctor) :=
    relativeChartSiteFunctor_continuous V
  have hpush := (CoverPreserving.of_isContinuous F
    (schemeObjectSite (ofAlgSpace V.V).toSchPseudofunctor)
    (etaleTopology X.toSchPseudofunctor)).cover_preserve (t.coversTop B0)
  let T : Sieve q := Sieve.ofObjects Y q
  have hs_pull : ((Sieve.overEquiv q T).pullback sf) ∈
      etaleTopology X.toSchPseudofunctor (F.obj B0) := by
    refine (etaleTopology X.toSchPseudofunctor).superset_covering ?_ hpush
    intro Z g hg
    obtain ⟨Zc, β, α, hβ, rfl⟩ := hg
    obtain ⟨i, ⟨m⟩⟩ := (Sieve.mem_ofObjects_iff _ β).mp hβ
    rw [Sieve.pullback_apply, Sieve.overEquiv_iff, Sieve.mem_ofObjects_iff]
    refine ⟨i, ⟨Over.homMk (α ≫ F.map m) ?_⟩⟩
    dsimp only [Y]
    calc
      (α ≫ F.map m) ≫ sliceChartArrow hX V (t.X i).object
          = α ≫ (F.map m ≫ sliceChartArrow hX V (t.X i).object) :=
            Category.assoc _ _ _
      _ = α ≫ sliceChartArrow hX V Zc.object := by
            rw [relativeChartSiteFunctor_map_sliceChartArrow hX V m]
      _ = α ≫ (F.map β ≫ (sf ≫ q.hom)) := by
            rw [hsfp, relativeChartSiteFunctor_map_sliceChartArrow hX V β]
    change α ≫ F.map β ≫ sf ≫ q.hom = ((α ≫ F.map β) ≫ sf) ≫ q.hom
    rw [Category.assoc, Category.assoc]
  rw [GrothendieckTopology.mem_over_iff]
  refine (etaleTopology X.toSchPseudofunctor).transitive hsingle
    (Sieve.overEquiv q T) ?_
  intro Z f hf
  rw [Sieve.mem_ofArrows_iff] at hf
  obtain ⟨⟨⟩, k, rfl⟩ := hf
  rw [Sieve.pullback_comp]
  exact (etaleTopology X.toSchPseudofunctor).pullback_stable k hs_pull

/-- If a stack module is invertible after restriction to a chart, then its restriction to the
étale slice over that chart is invertible. -/
theorem objectOver_isInvertible_of_relativeChartRestriction
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (M : DifferentialStackModules X)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (hInv : TauCeti.SheafOfModules.IsInvertible.{u + 1, u + 1, u + 1}
      ((relativeChartRestriction V).obj M)) :
    TauCeti.SheafOfModules.IsInvertible.{u + 1, u + 1, u + 1} (M.over V) := by
  classical
  let F := relativeChartSiteFunctor V
  let Φ : SheafOfModules.{u + 1} ⟨_, chartRealizationStructureRingPresheaf_isSheaf V.V⟩ :=
    (relativeChartRestriction V).obj M
  haveI : TauCeti.SheafOfModules.IsInvertible.{u + 1, u + 1, u + 1} Φ := hInv
  let t : TauCeti.SheafOfModules.LocalTrivializations.{u + 1, u + 1, u + 1} Φ :=
    TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible Φ
  let Y (i : t.I) : Over V :=
    Over.mk (sliceChartArrow hX V (t.X i).object)
  have hCov : ((etaleTopology X.toSchPseudofunctor).over V).CoversTop Y :=
    relativeChartRestriction_chartCover hX M V t
  let sM (i : t.I) : (M.over V).val.obj (op (Y i)) :=
    show M.val.obj (op (F.obj (t.X i))) from
      SheafOfModules.overSectionsEquiv Φ (t.X i)
        (((Φ.over (t.X i)).unitHomEquiv
          (((TauCeti.SheafOfModules.freePUnitIsoUnit _).symm.trans (t.iso i)).hom)))
  let R_o : Sheaf ((etaleTopology X.toSchPseudofunctor).over V) RingCat.{u + 1} :=
    (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing X.toSchPseudofunctor)).over V
  letI : ∀ Z : Over V, CategoryTheory.HasWeakSheafify
      (((etaleTopology X.toSchPseudofunctor).over V).over Z) AddCommGrpCat.{u + 1} :=
    fun Z => Stacks.ConstantSheaf.hasWeakSheafify_over_over
      (J := etaleTopology X.toSchPseudofunctor) (D := AddCommGrpCat.{u + 1}) V Z
  letI : ∀ Z : Over V,
      (((etaleTopology X.toSchPseudofunctor).over V).over Z).WEqualsLocallyBijective
        AddCommGrpCat.{u + 1} :=
    fun Z => Stacks.CategoryTheory.wEqualsLocallyBijective_over_over
      (J := etaleTopology X.toSchPseudofunctor) (A := AddCommGrpCat.{u + 1}) Z
  refine TauCeti.SheafOfModules.IsInvertible.of_bijective_smul Y hCov sM ?_
  intro i q f
  let W := F.obj (t.X i)
  let g : q.left ⟶ W := f.left
  obtain ⟨e, he⟩ := isIso_unit_of_chart_localTrivialization_general (X := X) V M i
  haveI : IsIso (e.hom.val.app (op (Over.mk g))) := by
    refine ⟨⟨e.inv.val.app (op (Over.mk g)), ?_, ?_⟩⟩
    · have h := congrArg (fun φ => φ.val.app (op (Over.mk g))) e.hom_inv_id
      simp only [SheafOfModules.comp_val, SheafOfModules.id_val,
        NatTrans.comp_app, NatTrans.id_app] at h
      exact h
    · have h := congrArg (fun φ => φ.val.app (op (Over.mk g))) e.inv_hom_id
      simp only [SheafOfModules.comp_val, SheafOfModules.id_val,
        NatTrans.comp_app, NatTrans.id_app] at h
      exact h
  have hbij : Function.Bijective
      (fun r => e.hom.val.app (op (Over.mk g)) r) :=
    (ConcreteCategory.isIso_iff_bijective
      (e.hom.val.app (op (Over.mk g)))).mp inferInstance
  have hfun : (fun r : R_o.obj.obj (op q) =>
        r • (M.over V).val.map f.op (sM i)) =
      (fun r : R_o.obj.obj (op q) =>
        e.hom.val.app (op (Over.mk g)) r) := by
    funext r
    rw [he, TauCeti.SheafOfModules.unitHomEquiv_symm_overSectionsEquiv_symm_val_app
      (M := M) (X := W) (s := sM i) (Y := Over.mk g) r]
    rfl
  rw [hfun]
  exact hbij

/-- If a stack module is invertible after restriction to the small étale site of a scheme chart,
then its module pullback along the induced étale ringed-topos morphism of that chart is
invertible. -/
theorem modulePullback_isInvertible_of_relativeChartRestriction
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (M : DifferentialStackModules X)
    {U : Scheme.{u}} (v : StackInGroupoids.Hom (schemeStack U) X)
    (hv : IsRepresentableWith (HoldsViaSome @Etale) v)
    (hInv : TauCeti.SheafOfModules.IsInvertible.{u + 1, u + 1, u + 1}
      ((relativeChartRestriction
        ({ V := AlgSpace.ofScheme.obj U, v := v, isEtale := hv } :
          AlgebraicSpaceEtaleObject X.toSchPseudofunctor)).obj M)) :
    TauCeti.SheafOfModules.IsInvertible.{u + 1, u + 1, u + 1}
      ((Sheaf.modulePullback
        (structureSheafCommRing X.toSchPseudofunctor)
        (structureSheafCommRing (schemeStack U).toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism v hX
          (schemeStack_isDeligneMumford U))).obj M) := by
  classical
  let uObj : AlgebraicSpaceEtaleObject X.toSchPseudofunctor :=
    { V := AlgSpace.ofScheme.obj U, v := v, isEtale := hv }
  have hOverInv : TauCeti.SheafOfModules.IsInvertible.{u + 1, u + 1, u + 1}
      (M.over uObj) :=
    objectOver_isInvertible_of_relativeChartRestriction hX M uObj hInv
  obtain ⟨eImg⟩ := chartEtaleSliceInverseImageRestriction hX v hv
  obtain ⟨rEt, vA, sq, hA, hB⟩ :=
    chartEtaleSliceRingedFactor hX v hv (sliceChartDense hX uObj) eImg
  let R_over := (structureSheafCommRing X.toSchPseudofunctor).over uObj
  let S_U := structureSheafCommRing (schemeStack U).toSchPseudofunctor
  let eB : Sheaf.modulePullback R_over S_U vA ≅ normalChartSliceModules hX uObj :=
    Classical.choice hB
  have hInvA : TauCeti.SheafOfModules.IsInvertible.{u + 1, u + 1, u + 1}
      ((Sheaf.modulePullback R_over S_U vA).obj (M.over uObj)) :=
    HodgeAtoms.Stack.isInvertible_modulePullback (hM := hOverInv) R_over S_U vA (M.over uObj)
  letI : TauCeti.SheafOfModules.IsInvertible.{u + 1, u + 1, u + 1}
      ((Sheaf.modulePullback R_over S_U vA).obj (M.over uObj)) := hInvA
  have eBN : (Sheaf.modulePullback R_over S_U vA).obj (M.over uObj) ≅
      (normalChartSliceModules hX uObj).obj (M.over uObj) := eB.app (M.over uObj)
  have hNinv : TauCeti.SheafOfModules.IsInvertible.{u + 1, u + 1, u + 1}
      ((normalChartSliceModules hX uObj).obj (M.over uObj)) :=
    TauCeti.SheafOfModules.IsInvertible.of_iso
      (R := TauCeti.SheafOfModules.ringCatSheaf S_U) (h := hInvA) eBN
  haveI : TauCeti.SheafOfModules.IsInvertible.{u + 1, u + 1, u + 1}
      ((normalChartSliceModules hX uObj).obj (M.over uObj)) := hNinv
  obtain ⟨eChart⟩ :=
    HodgeAtoms.etaleSchemeChartPullbackSliceIsoGeneral hX v hv
  have hCinv : TauCeti.SheafOfModules.IsInvertible.{u + 1, u + 1, u + 1}
      ((SheafOfModules.overFunctor
          (TauCeti.SheafOfModules.ringCatSheaf
            (structureSheafCommRing X.toSchPseudofunctor)) uObj ⋙
        normalChartSliceModules hX uObj).obj M) := hNinv
  exact TauCeti.SheafOfModules.IsInvertible.of_iso
    (R := TauCeti.SheafOfModules.ringCatSheaf S_U) (h := hCinv) (eChart.app M).symm

end HodgeAtoms.Stack
