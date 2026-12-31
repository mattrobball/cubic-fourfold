module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.schemeModulePullbackSquare
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.action_product_chart_lifts
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
import TauCeti.CategoryTheory.Sites.Descent.Yoneda
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.schemeModulePullbackSquare.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.chart_lift
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api
import HodgeAtoms.Nodes.«def».stack_layer.points.map
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_qc_bounded
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.stable_map_intrinsic_relative_normal_cone_from_pieces.dm_to_artin_relative_cone_embedding_charts.atlas_lifts

/-!
# Cartesian charts which receive the pieces of an atlas cover the source

Let `t : U ⟶ F` be an étale atlas and let étale maps `B a ⟶ U` hit every point of `U`. The composites
`B a ⟶ F` cover `F`. If each `B a` maps to the target of a Cartesian chart of `i : F ⟶ X`, compatibly
with the maps to `X`, then the sources of these charts cover `F`.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

attribute [local instance] CategoryTheory.uliftCategory

/-- Étale maps to an étale atlas which hit every point of the atlas give charts which cover the
stack. -/
theorem coversTop_of_etale_over_atlas {F : StackInGroupoids.{u}} (hF : IsDeligneMumford F)
    {U : Scheme.{u}} (t : StackInGroupoids.Hom (schemeStack U) F)
    (ht : IsRepresentableWith (HoldsViaSome @Etale) t)
    (hs : IsRepresentableWith (HoldsViaSome @Surjective) t)
    {J : Type u} (B : J → Scheme.{u}) (e : ∀ a, B a ⟶ U) (he : ∀ a, Etale (e a))
    (hmem : ∀ x : U, ∃ a, x ∈ Set.range (e a)) :
    (etaleTopology F.toSchPseudofunctor).CoversTop (fun a : J =>
      (⟨AlgSpace.ofScheme.obj (B a), (ofPresheafHom (yoneda.map (e a))).vcomp t,
        have := he a
        isRepresentableWith_etale_ofPresheafHom_vcomp (e a) t ht⟩ :
        AlgebraicSpaceEtaleObject F.toSchPseudofunctor)) := by
  refine jointEtaleCharts_coversTop hF B (fun a => (ofPresheafHom (yoneda.map (e a))).vcomp t)
    (fun a => have := he a; isRepresentableWith_etale_ofPresheafHom_vcomp (e a) t ht) ?_
  intro Q s z
  obtain ⟨R, π, hπ⟩ := ((isRepresentableWith_iff t).mp hs).2.2 Q s
  obtain ⟨z', hz'⟩ := hπ.surj z
  let w : π.U ⟶ U := yoneda.preimage (π.a ≫ R.toSource)
  let b : π.U ⟶ Q := yoneda.preimage (π.a ≫ R.toBase)
  obtain ⟨a, y, hy⟩ := hmem (w z')
  have := he a
  obtain ⟨R', _⟩ := (isRepresentableWith_etale_ofPresheafHom_vcomp (e a) t ht).2.2 Q s
  obtain ⟨q, -, hq⟩ := AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback y z' hy
  let P := pullback (e a) w
  let k : P ⟶ B a := pullback.fst (e a) w
  let l : P ⟶ π.U := pullback.snd (e a) w
  let r : R.space.obj (op P) := π.a.app (op P) l
  have hw : l ≫ w = R.toSource.app (op P) r :=
    congrArg (fun φ : yoneda.obj π.U ⟶ yoneda.obj U => φ.app (op P) l)
      (yoneda.map_preimage (π.a ≫ R.toSource))
  have hb : l ≫ b = R.toBase.app (op P) r :=
    congrArg (fun φ : yoneda.obj π.U ⟶ yoneda.obj Q => φ.app (op P) l)
      (yoneda.map_preimage (π.a ≫ R.toBase))
  have h1 : (ULift.up (Discrete.mk (k ≫ e a)) : (schemeStack U).toSchPseudofunctor.obj ⟨op P⟩) =
      (R.objOf r).fst := by
    apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) (op P)).injective
    refine Eq.trans (show _ = k ≫ e a from rfl) ((pullback.condition.trans hw).trans ?_)
    rw [SpaceRep.toSource_app, ← SpaceRep.objOf_eq]
  have h2 : (R.objOf r).snd =
      (ULift.up (Discrete.mk (l ≫ b)) : (schemeStack Q).toSchPseudofunctor.obj ⟨op P⟩) := by
    apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj Q) (op P)).injective
    refine Eq.trans ?_ (show l ≫ b = _ from rfl)
    rw [hb, SpaceRep.toBase_app]
  obtain ⟨m, -, hm⟩ := R'.exists_map_of_iso k (l ≫ b)
    (eqToIso (congrArg (t.app ⟨op P⟩).toFunctor.obj h1) ≪≫ (R.objOf r).iso ≪≫
      eqToIso (congrArg (s.app ⟨op P⟩).toFunctor.obj h2))
  refine ⟨a, R', Points.map m (schemePoint P q), ?_⟩
  rw [← pointsMap_comp, hm, schemePoint_map]
  refine congrArg (schemePoint Q) ?_
  rw [Scheme.Hom.comp_apply]
  exact (congrArg b hq).trans hz'

/-- Let `t : U ⟶ F` be an étale atlas and let étale maps `e a : B a ⟶ U` hit every point of `U`. If
each `B a` has a map `q a` to the target of a Cartesian chart `c a` of `i : F ⟶ X` such that the two maps
to `X` are isomorphic, then the sources of the charts cover `F`. -/
theorem cartesianCharts_coversTop_of_atlas {F X : StackInGroupoids.{u}}
    {i : StackInGroupoids.Hom F X} {hF : IsDeligneMumford F} {hX : IsDeligneMumford X}
    {U : Scheme.{u}} (t : StackInGroupoids.Hom (schemeStack U) F)
    (ht : IsRepresentableWith (HoldsViaSome @Etale) t)
    (hs : IsRepresentableWith (HoldsViaSome @Surjective) t)
    {J : Type u} (B : J → Scheme.{u}) (e : ∀ a, B a ⟶ U) (he : ∀ a, Etale (e a))
    (hmem : ∀ x : U, ∃ a, x ∈ Set.range (e a))
    (c : J → RelativeDifferentialChart (f := i) (hX := hF) (hY := hX))
    (hc : ∀ a, IsDmCartesianChart (c a)) (q : ∀ a, B a ⟶ (c a).target.U)
    (hq : ∀ a, Nonempty (((t.vcomp i).app ⟨op (B a)⟩).toFunctor.obj (ULift.up (Discrete.mk (e a))) ≅
      ((c a).target.toX.app ⟨op (B a)⟩).toFunctor.obj (ULift.up (Discrete.mk (q a))))) :
    (etaleTopology F.toSchPseudofunctor).CoversTop (fun a : J => (c a).source.object) := by
  intro W
  refine (etaleTopology F.toSchPseudofunctor).superset_covering ?_
    (coversTop_of_etale_over_atlas hF t ht hs B e he hmem W)
  rintro Y g ⟨a, ⟨k⟩⟩
  obtain ⟨sq, h1, h2, h3, _⟩ := (hc a).isTwoCartesianWithCell.exists_square
  obtain ⟨θ⟩ := hq a
  have := he a
  let Z : AlgebraicSpaceEtaleObject F.toSchPseudofunctor :=
    ⟨AlgSpace.ofScheme.obj (B a), (ofPresheafHom (yoneda.map (e a))).vcomp t,
      isRepresentableWith_etale_ofPresheafHom_vcomp (e a) t ht⟩
  let b : StackInGroupoids.Hom (schemeStack (B a)) (ofAlgSpace (c a).target.object.V) :=
    (ofPresheafHom (yoneda.map (q a))).vcomp (ofPresheafHom (c a).target.chart.inv.hom)
  let E := Pseudofunctor.yonedaEquiv.{u + 1} X.toSchPseudofunctor (B a)
  let ptIso : E.functor.obj (Z.v.vcomp i) ≅ E.functor.obj (b.vcomp (c a).target.object.v) :=
    eqToIso (congrArg (fun m : B a ⟶ U => ((t.vcomp i).app ⟨op (B a)⟩).toFunctor.obj
        (ULift.up (Discrete.mk m))) (Category.id_comp (e a))) ≪≫ θ ≪≫
      eqToIso (congrArg (fun m : B a ⟶ (c a).target.U =>
        ((c a).target.toX.app ⟨op (B a)⟩).toFunctor.obj (ULift.up (Discrete.mk m)))
          (Category.id_comp (q a))).symm
  obtain ⟨k'⟩ := nonempty_etaleHom_of_isTwoCartesian (i := i) (c a).source.object Z
    (c a).target.object ⟨sq, h1, h2, h3⟩ b (E.functor.preimageIso ptIso)
  exact ⟨a, ⟨k ≫ k'⟩⟩

end HodgeAtoms
