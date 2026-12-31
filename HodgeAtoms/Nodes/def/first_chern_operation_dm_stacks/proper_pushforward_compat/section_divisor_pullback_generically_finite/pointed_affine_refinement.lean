module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_point
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum.normal_etale_chart
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.chart_locally_of_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.zariski_restriction_object_map
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.dense_open_dimension_helpers.etaleAtlas_points_surjective
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.points.map
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.hom_comp.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.scheme_point_injective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_of_scheme_eq_of_modification
import StacksFrontier.AlgebraicGeometry.GoodNeighbourhood.TowerStep

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Refine a chart at a specified point without losing its image in the normalization. -/
@[blueprint "normalization_pointed_affine_refinement"]
theorem normalization_pointed_affine_refinement
    {K : Type u} [Field K] {Y : StackOver (Spec (CommRingCat.of K))}
    {V : IntegralClosedSubstack Y} (a : normalizationDatum Y V)
    (U : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack U) a.source.X)
    (hp : IsRepresentableWith (HoldsViaSome @Etale) p) (x : U)
    (W : AlgebraicSpaceEtaleObject a.source.X.toSchPseudofunctor)
    (i : W ⟶ ⟨AlgSpace.ofScheme.obj U, p, hp⟩)
    (w : Points W.V.obj) (hw : Points.map (EtaleSiteHom.φ i).hom w = schemePoint U x) :
    ∃ (B : Scheme.{u}) (_ : IsAffine B) (_ : AlgebraicGeometry.IsIntegral B)
      (b : StackInGroupoids.Hom (schemeStack B) a.source.X)
      (hb : IsRepresentableWith (HoldsViaSome @Etale) b)
      (_ : (⟨AlgSpace.ofScheme.obj B, b, hb⟩ :
        AlgebraicSpaceEtaleObject a.source.X.toSchPseudofunctor) ⟶ W)
      (u : B), dmFiniteTypeProperStacks.pointOfScheme a.source.X B b u =
        dmFiniteTypeProperStacks.pointOfScheme a.source.X U p x := by
  obtain ⟨P, g, hg⟩ := W.V.property.exists_etaleAtlas
  obtain ⟨y, hy⟩ := etaleAtlas_points_surjective g hg w
  let φ : AlgSpace.ofScheme.obj P ⟶ W.V := ObjectProperty.homMk g
  let t : StackInGroupoids.Hom (schemeStack P) a.source.X :=
    (ofPresheafHom g).vcomp W.v
  have ht : IsRepresentableWith (HoldsViaSome @Etale) t :=
    compositionRepresentableEtale _ _
      ((isEtaleSpaceHom_iff _).1 (isEtaleSpaceHom_of_etaleAtlas φ hg)) W.isEtale
  let A : AlgebraicSpaceEtaleObject a.source.X.toSchPseudofunctor :=
    ⟨AlgSpace.ofScheme.obj P, t, ht⟩
  let k : A ⟶ W := ⟨φ, Iso.refl _⟩
  let l : EtaleSiteHom A (⟨AlgSpace.ofScheme.obj U, p, hp⟩ :
      AlgebraicSpaceEtaleObject a.source.X.toSchPseudofunctor) := k ≫ i
  let f : P ⟶ U := yoneda.preimage l.φ.hom
  have hf : yoneda.map f = l.φ.hom := yoneda.map_preimage _
  have hfy : f y = x := by
    apply schemePoint_injective U
    rw [← schemePoint_map, hf]
    change Points.map (g ≫ (EtaleSiteHom.φ i).hom) (schemePoint P y) = _
    rw [pointsMap_comp]
    exact (congrArg (Points.map (EtaleSiteHom.φ i).hom) hy).trans hw
  have him : StackPoints.ofScheme t y = StackPoints.ofScheme p x := by
    have hmod : Pseudofunctor.StrongTrans.Modification t
        ((ofPresheafHom (yoneda.map f)).vcomp p) := by
      rw [hf]
      exact l.iso.hom.as
    exact (StackPoints.ofScheme_eq_of_modification hmod y).trans
      ((StackPoints.ofScheme_precomp p f y).trans (congrArg _ hfy))
  let π : P ⟶ Spec (CommRingCat.of K) := a.source.str ((t.app (.mk (op P))).toFunctor.obj
    (show ULift.{u + 1} (Discrete (P ⟶ P)) from ⟨⟨𝟙 P⟩⟩))
  have : LocallyOfFiniteType π := chart_locallyOfFiniteType a.source a.sourceWhole.isFiniteType P t ht
  have : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian π
  have : IsNormalScheme P := a.normal_etale_chart P t ht
  have : Stacks.AlgebraicGeometry.IsNormal P :=
    (Stacks.AlgebraicGeometry.isNormal_iff_stalk_normal P).2 (fun _ => ⟨inferInstance, inferInstance⟩)
  obtain ⟨O, hyO, hO⟩ :=
    Stacks.AlgebraicGeometry.GoodNeighbourhood.exists_isIntegral_opens_of_isNormal P y
  let yO : O.toScheme := ⟨y, hyO⟩
  obtain ⟨B, hB, hyB, -⟩ := exists_isAffineOpen_mem_and_subset
    (show yO ∈ (⊤ : O.toScheme.Opens) from trivial)
  have : Nonempty B.toScheme := ⟨⟨yO, hyB⟩⟩
  let tO := (ofPresheafHom (yoneda.map O.ι)).vcomp t
  have htO := openRestriction_isEtale a.source.X.toSchPseudofunctor P t ht O
  let tB := (ofPresheafHom (yoneda.map B.ι)).vcomp tO
  have htB := openRestriction_isEtale a.source.X.toSchPseudofunctor O.toScheme tO htO B
  let AO : AlgebraicSpaceEtaleObject a.source.X.toSchPseudofunctor :=
    ⟨AlgSpace.ofScheme.obj O.toScheme, tO, htO⟩
  let AB : AlgebraicSpaceEtaleObject a.source.X.toSchPseudofunctor :=
    ⟨AlgSpace.ofScheme.obj B.toScheme, tB, htB⟩
  let jO : AO ⟶ A := ⟨AlgSpace.ofScheme.map O.ι, Iso.refl _⟩
  let jB : AB ⟶ AO := ⟨AlgSpace.ofScheme.map B.ι, Iso.refl _⟩
  exact ⟨B.toScheme, hB, isIntegral_of_isOpenImmersion B.ι, tB, htB, jB ≫ jO ≫ k,
    ⟨yO, hyB⟩, (StackPoints.ofScheme_precomp tO B.ι ⟨yO, hyB⟩).trans
      ((StackPoints.ofScheme_precomp t O.ι yO).trans him)⟩

end HodgeAtoms.Stack
