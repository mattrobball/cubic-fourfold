module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.FunctionField
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.normalization_datumChild1
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datumChild1.api
import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_function_field
import HodgeAtoms.Nodes.«def».chow.stack_function_field.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api
import HodgeAtoms.Nodes.«def».chow.stack_closed_substack_mem_of_reduced_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_regular_rep_open_restriction.open_subset
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_regular_rep_open_restriction.factor_through
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_regular_rep_open_restriction.factor_through.point_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.scheme_open_from_projection.pullback_open_representation
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.affine_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.representable_of_fiberwise_equiv
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_surjective
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.coarse_map_points_homeomorph
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.points_map_continuous
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child4
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
import HodgeAtoms.Nodes.«def».stack_layer.points.basic
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import TauCeti.AlgebraicGeometry.Stack.Yoneda
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».chow.stack_points.rel_trans
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum.points_map_unique
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_isClosed_range
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_injective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.open_order.dense_open_chart_generic_point_represents
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_point_of_scheme_specializes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child1
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion.api.iff
import Mathlib.AlgebraicGeometry.IdealSheaf.IrreducibleComponent
import StacksFrontier.AlgebraicGeometry.ProperCoherentImage.ChowProjective
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.closedSubstack_inherits_stack_properties
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.space_representation_iso_over_base
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import StacksFrontier.AlgebraicGeometry.Descent.SchemeProperty.Reduced
import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.Noetherian
import StacksFrontier.AlgebraicGeometry.Spaces.ReducedClosedSubspace
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points.api
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_every_etale_presentation.api
import StacksFrontier.AlgebraicGeometry.Spaces.GenericallyFinite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.integral_substack_atlas_generic_point
import HodgeAtoms.Nodes.«def».chow.stack_points_topology.api

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

private lemma stackPoints_ofObj_iso {Y : StackInGroupoids.{u}} {T : Scheme.{u}}
    {z z' : Y.toSchPseudofunctor.obj (.mk (op T))} (i : z ≅ z') (t : T) :
    StackPoints.ofObj z t = StackPoints.ofObj z' t := by
  rw [StackPoints.ofObj_eq_quot_mk, StackPoints.ofObj_eq_quot_mk]
  refine Quot.sound ⟨Spec (T.residueField t),
    ⟨T.residueField t, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
  exact (Y.toSchPseudofunctor.map (𝟙 (Spec (T.residueField t))).op.toLoc).toFunctor.mapIso
    ((Y.toSchPseudofunctor.map (T.fromSpecResidueField t).op.toLoc).toFunctor.mapIso i)

private lemma stackPoints_ofObj_map {Y : StackInGroupoids.{u}} {T T' : Scheme.{u}}
    (g : T' ⟶ T) (y : Y.toSchPseudofunctor.obj (.mk (op T))) (t : T') :
    StackPoints.ofObj ((Y.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj y) t =
      StackPoints.ofObj y (g t) := by
  rw [StackPoints.ofObj_eq_quot_mk, StackPoints.ofObj_eq_quot_mk]
  refine Quot.sound ⟨Spec (T'.residueField t),
    ⟨T'.residueField t, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _,
    Spec.map (g.residueFieldMap t), ⟨?_⟩⟩
  let e1 : (Y.toSchPseudofunctor.map (𝟙 (Spec (T'.residueField t))).op.toLoc).toFunctor.obj
        ((Y.toSchPseudofunctor.map (T'.fromSpecResidueField t).op.toLoc).toFunctor.obj
          ((Y.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj y)) ≅
      (Y.toSchPseudofunctor.map (T'.fromSpecResidueField t).op.toLoc).toFunctor.obj
        ((Y.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj y) :=
    (Cat.Hom.toNatIso (Y.toSchPseudofunctor.mapId
      (.mk (op (Spec (T'.residueField t)))))).app _
  let e2 : (Y.toSchPseudofunctor.map (T'.fromSpecResidueField t).op.toLoc).toFunctor.obj
        ((Y.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj y) ≅
      (Y.toSchPseudofunctor.map (T'.fromSpecResidueField t ≫ g).op.toLoc).toFunctor.obj y :=
    ((Cat.Hom.toNatIso (Y.toSchPseudofunctor.mapComp g.op.toLoc
      (T'.fromSpecResidueField t).op.toLoc)).app y).symm
  let e3 : (Y.toSchPseudofunctor.map (T'.fromSpecResidueField t ≫ g).op.toLoc).toFunctor.obj y ≅
      (Y.toSchPseudofunctor.map (Spec.map (g.residueFieldMap t) ≫
        T.fromSpecResidueField (g t)).op.toLoc).toFunctor.obj y :=
    eqToIso (by rw [g.SpecMap_residueFieldMap_fromSpecResidueField t])
  let e4 : (Y.toSchPseudofunctor.map (Spec.map (g.residueFieldMap t) ≫
        T.fromSpecResidueField (g t)).op.toLoc).toFunctor.obj y ≅
      (Y.toSchPseudofunctor.map (Spec.map (g.residueFieldMap t)).op.toLoc).toFunctor.obj
        ((Y.toSchPseudofunctor.map (T.fromSpecResidueField (g t)).op.toLoc).toFunctor.obj y) :=
    (Cat.Hom.toNatIso (Y.toSchPseudofunctor.mapComp (T.fromSpecResidueField (g t)).op.toLoc
      (Spec.map (g.residueFieldMap t)).op.toLoc)).app y
  exact e1 ≪≫ e2 ≪≫ e3 ≪≫ e4

private lemma exists_stackPointsMap_ofObj {V Y : StackInGroupoids.{u}}
    (φ : StackInGroupoids.Hom V Y) :
    ∃ f : StackPoints V → StackPoints Y,
      (∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) V) (s : T),
        f (dmFiniteTypeProperStacks.pointOfScheme V T t s) =
          dmFiniteTypeProperStacks.pointOfScheme Y T (t.vcomp φ) s) ∧
      ∀ (T : Scheme.{u}) (x : V.toSchPseudofunctor.obj (.mk (op T))) (t : T),
        f (StackPoints.ofObj x t) =
          StackPoints.ofObj ((φ.app (.mk (op T))).toFunctor.obj x) t := by
  obtain ⟨f, -, hf⟩ := points_map_continuous φ
  refine ⟨f, hf, fun T x t => ?_⟩
  let p : StackInGroupoids.Hom (schemeStack T) V :=
    (StackInGroupoids.yonedaEquiv T V).inverse.obj x
  let ε : ((p.app (.mk (op T))).toFunctor.obj
      (show (schemeStack T).toSchPseudofunctor.obj (.mk (op T)) from ⟨⟨𝟙 T⟩⟩)) ≅ x :=
    (StackInGroupoids.yonedaEquiv T V).counitIso.app x
  have h1 : f (StackPoints.ofObj x t) =
      dmFiniteTypeProperStacks.pointOfScheme Y T (p.vcomp φ) t := by
    rw [← hf T p t]
    congr 1
    show StackPoints.ofObj x t =
      StackPoints.ofScheme p t
    rw [StackPoints.ofScheme_eq_ofObj]
    exact (stackPoints_ofObj_iso ε t).symm
  rw [h1]
  show StackPoints.ofScheme (p.vcomp φ) t = _
  rw [StackPoints.ofScheme_eq_ofObj]
  exact stackPoints_ofObj_iso ((φ.app (.mk (op T))).toFunctor.mapIso ε) t

private lemma nonempty_iso_of_openImmersion_lifts {V Y : StackInGroupoids.{u}}
    (φ : StackInGroupoids.Hom V Y)
    (hφ : representableOpenImmersion Y.toSchPseudofunctor V.toSchPseudofunctor φ)
    {T : Scheme.{u}} {a b : V.toSchPseudofunctor.obj (.mk (op T))}
    {y : Y.toSchPseudofunctor.obj (.mk (op T))}
    (α : (φ.app (.mk (op T))).toFunctor.obj a ≅ y)
    (β : (φ.app (.mk (op T))).toFunctor.obj b ≅ y) :
    Nonempty (a ≅ b) := by
  classical
  let p : StackInGroupoids.Hom (schemeStack T) Y :=
    (StackInGroupoids.yonedaEquiv T Y).inverse.obj y
  let ε : ((p.app (.mk (op T))).toFunctor.obj
      (show (schemeStack T).toSchPseudofunctor.obj (.mk (op T)) from ⟨⟨𝟙 T⟩⟩)) ≅ y :=
    (StackInGroupoids.yonedaEquiv T Y).counitIso.app y
  obtain ⟨R, hP⟩ := hφ.2.2 T p
  obtain ⟨U, e, hιopen⟩ := hP
  let ι0 : U ⟶ T := yoneda.preimage (e.inv ≫ R.toBase)
  have hι0map : yoneda.map ι0 = e.inv ≫ R.toBase := yoneda.map_preimage _
  haveI : (R.equiv (op T)).IsEquivalence := R.isEquivalence (op T)
  let E := (R.equiv (op T)).asEquivalence
  let A : Limits.CategoricalPullback (φ.app (.mk (op T))).toFunctor
      (p.app (.mk (op T))).toFunctor :=
    ⟨a, ⟨⟨𝟙 T⟩⟩, α ≪≫ ε.symm⟩
  let B : Limits.CategoricalPullback (φ.app (.mk (op T))).toFunctor
      (p.app (.mk (op T))).toFunctor :=
    ⟨b, ⟨⟨𝟙 T⟩⟩, β ≪≫ ε.symm⟩
  let wA := E.inverse.obj A
  let wB := E.inverse.obj B
  have hfstA : ((R.equiv (op T)).obj wA).fst ≅ a :=
    (Limits.CategoricalPullback.π₁ _ _).mapIso (E.counitIso.app A)
  have hfstB : ((R.equiv (op T)).obj wB).fst ≅ b :=
    (Limits.CategoricalPullback.π₁ _ _).mapIso (E.counitIso.app B)
  have hsndA : R.toBase.app (op T) wA.down.as = 𝟙 T :=
    hom_eq (yoneda.obj T) (E.counitIso.app A).hom.snd
  have hsndB : R.toBase.app (op T) wB.down.as = 𝟙 T :=
    hom_eq (yoneda.obj T) (E.counitIso.app B).hom.snd
  have hHI : ∀ w : R.space.obj (op T), e.inv.app (op T) (e.hom.app (op T) w) = w :=
    fun w => by
      have h := congrArg (fun η : R.space ⟶ R.space => η.app (op T) w) e.hom_inv_id
      simpa using h
  let mA : T ⟶ U := e.hom.app (op T) wA.down.as
  let mB : T ⟶ U := e.hom.app (op T) wB.down.as
  have key : ∀ w : R.space.obj (op T), R.toBase.app (op T) w = 𝟙 T →
      (e.hom.app (op T) w) ≫ ι0 = 𝟙 T := fun w hw => by
    apply yoneda.map_injective
    rw [Functor.map_comp, hι0map]
    ext b x
    show R.toBase.app b (e.inv.app b (x ≫ e.hom.app (op T) w)) = x ≫ 𝟙 T
    have hnat : e.inv.app b (x ≫ e.hom.app (op T) w) = (R.space.map x.op) w := by
      have h := e.inv.naturality_apply x.op (e.hom.app (op T) w)
      rw [yoneda_obj_map, hHI w] at h
      exact h
    rw [hnat, R.toBase.naturality_apply x.op w, hw, yoneda_obj_map]
    simp
  have hmA : mA ≫ ι0 = 𝟙 T := key _ hsndA
  have hmB : mB ≫ ι0 = 𝟙 T := key _ hsndB
  haveI : IsOpenImmersion ι0 := hιopen
  have hm : mA = mB := (cancel_mono ι0).mp (hmA.trans hmB.symm)
  have hdown : wA.down.as = wB.down.as := by
    have h1 : e.hom.app (op T) wA.down.as = e.hom.app (op T) wB.down.as := hm
    have h2 := congrArg (e.inv.app (op T)) h1
    rwa [hHI, hHI] at h2
  have hw : wA = wB := ULift.ext (Discrete.ext hdown)
  exact ⟨hfstA.symm ≪≫ eqToIso (congrArg (fun w => ((R.equiv (op T)).obj w).fst) hw) ≪≫ hfstB⟩

private lemma exists_obj_factor_openImmersion {V Y : StackInGroupoids.{u}}
    (φ : StackInGroupoids.Hom V Y)
    (hφ : representableOpenImmersion Y.toSchPseudofunctor V.toSchPseudofunctor φ)
    (f : dmFiniteTypeProperStacks.points V → dmFiniteTypeProperStacks.points Y)
    (hf : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) V) (s : T),
      f (dmFiniteTypeProperStacks.pointOfScheme V T t s) =
        dmFiniteTypeProperStacks.pointOfScheme Y T (t.vcomp φ) s)
    {T : Scheme.{u}} (y : Y.toSchPseudofunctor.obj (.mk (op T)))
    (hy : ∀ t : T, ∃ v, f v =
      dmFiniteTypeProperStacks.pointOfScheme Y T
        ((StackInGroupoids.yonedaEquiv T Y).inverse.obj y) t) :
    ∃ x : V.toSchPseudofunctor.obj (.mk (op T)),
      Nonempty ((φ.app (.mk (op T))).toFunctor.obj x ≅ y) := by
  classical
  let p : StackInGroupoids.Hom (schemeStack T) Y :=
    (StackInGroupoids.yonedaEquiv T Y).inverse.obj y
  let ε : ((p.app (.mk (op T))).toFunctor.obj
      (show (schemeStack T).toSchPseudofunctor.obj (.mk (op T)) from ⟨⟨𝟙 T⟩⟩)) ≅ y :=
    (StackInGroupoids.yonedaEquiv T Y).counitIso.app y
  obtain ⟨U, ι, η, hι, hηeq, hsnd, -⟩ :=
    representableOpenImmersion_pullback_representation p φ hφ
  obtain ⟨hsnd⟩ := hsnd
  have hsurj : Function.Surjective ι := fun t =>
    chartRegularRep_openRestriction_factorThrough_pointLift φ f hf T U p ι η hηeq
      ⟨hsnd⟩ t (hy t)
  haveI : IsOpenImmersion ι := hι
  haveI : Epi ι.base := (TopCat.epi_iff_surjective ι.base).mpr hsurj
  haveI : IsIso ι := IsOpenImmersion.isIso ι
  let z := (η.app (.mk (op T))).toFunctor.obj
    (show ULift.{u + 1} (Discrete (T ⟶ U)) from ⟨⟨inv ι⟩⟩)
  have hiso := (Cat.Hom.toNatIso
    (Pseudofunctor.StrongTrans.isoApp hsnd (.mk (op T)))).app
    (show (schemeStack U).toSchPseudofunctor.obj (.mk (op T)) from ⟨⟨inv ι⟩⟩)
  have hsndobj : z.snd =
      (show (schemeStack T).toSchPseudofunctor.obj (.mk (op T)) from ⟨⟨𝟙 T⟩⟩) := by
    have h := hom_eq (yoneda.obj T) hiso.hom
    change z.snd.down.as = inv ι ≫ ι at h
    rw [IsIso.inv_hom_id] at h
    exact ULift.ext (Discrete.ext h)
  refine ⟨z.fst, ⟨z.iso ≪≫ eqToIso (congrArg
    (fun w => (p.app (.mk (op T))).toFunctor.obj w) hsndobj) ≪≫ ε⟩⟩

private lemma stackPoints_eq_implies_rel {X : StackInGroupoids.{u}}
    {a b : StackFieldPoint X.toSchPseudofunctor}
    (h : Quot.mk (fun a b : StackFieldPoint X.toSchPseudofunctor =>
      ∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (i : L ⟶ a.S) (j : L ⟶ b.S),
        Nonempty (((X.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj a.x) ≅
          ((X.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj b.x))) a =
      Quot.mk _ b) :
    ∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (i : L ⟶ a.S) (j : L ⟶ b.S),
      Nonempty (((X.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj a.x) ≅
        ((X.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj b.x)) := by
  have heqv := Quot.eq.mp h
  clear h
  induction heqv with
  | rel x y h => exact h
  | refl x => exact ⟨x.S, x.isSpecOfField, 𝟙 _, 𝟙 _, ⟨Iso.refl _⟩⟩
  | symm x y _ ih =>
    obtain ⟨L, hL, i, j, ⟨e⟩⟩ := ih
    exact ⟨L, hL, j, i, ⟨e.symm⟩⟩
  | trans x y z _ _ ih₁ ih₂ =>
    exact StackPoints.rel_trans ih₁ ih₂

private lemma stackPointsMap_injective_openImmersion {V Y : StackInGroupoids.{u}}
    (φ : StackInGroupoids.Hom V Y)
    (hφ : representableOpenImmersion Y.toSchPseudofunctor V.toSchPseudofunctor φ)
    {f : StackPoints V → StackPoints Y}
    (hf : ∀ (T : Scheme.{u}) (x : V.toSchPseudofunctor.obj (.mk (op T))) (t : T),
      f (StackPoints.ofObj x t) =
        StackPoints.ofObj ((φ.app (.mk (op T))).toFunctor.obj x) t) :
    Function.Injective f := by
  classical
  have hspec_pt : ∀ {S : Scheme.{u}}, IsSpecOfField S → Nonempty S := by
    rintro S ⟨K, hK, ⟨eS⟩⟩
    obtain ⟨I, hI⟩ := @Ideal.exists_maximal K _ hK.nontrivial
    exact ⟨eS.inv.base ⟨I, hI.isPrime⟩⟩
  have hfmk : ∀ a : StackFieldPoint V.toSchPseudofunctor,
      f (Quot.mk _ a) = Quot.mk _
        ⟨a.S, a.isSpecOfField, (φ.app (.mk (op a.S))).toFunctor.obj a.x⟩ := by
    intro a
    obtain ⟨t⟩ := hspec_pt a.isSpecOfField
    have h1 : (Quot.mk _ a : StackPoints V) = StackPoints.ofObj a.x t := by
      rw [StackPoints.ofObj_eq_quot_mk]
      refine Quot.sound ⟨Spec (a.S.residueField t),
        ⟨a.S.residueField t, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        a.S.fromSpecResidueField t, 𝟙 _, ⟨?_⟩⟩
      exact ((Cat.Hom.toNatIso (V.toSchPseudofunctor.mapId _)).app _).symm
    rw [h1, hf, StackPoints.ofObj_eq_quot_mk]
    refine Quot.sound ⟨Spec (a.S.residueField t),
      ⟨a.S.residueField t, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _,
      a.S.fromSpecResidueField t, ⟨?_⟩⟩
    exact (Cat.Hom.toNatIso (Y.toSchPseudofunctor.mapId _)).app _
  intro p q hpq
  obtain ⟨a, rfl⟩ := Quot.exists_rep p
  obtain ⟨b, rfl⟩ := Quot.exists_rep q
  rw [hfmk, hfmk] at hpq
  obtain ⟨L, hL, i, j, ⟨e⟩⟩ := stackPoints_eq_implies_rel hpq
  have e' : ((φ.app (.mk (op L))).toFunctor.obj
        ((V.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj a.x)) ≅
      ((φ.app (.mk (op L))).toFunctor.obj
        ((V.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj b.x)) :=
    (Cat.Hom.toNatIso (φ.naturality i.op.toLoc)).app a.x ≪≫ e ≪≫
      ((Cat.Hom.toNatIso (φ.naturality j.op.toLoc)).app b.x).symm
  obtain ⟨i'⟩ := nonempty_iso_of_openImmersion_lifts φ hφ e' (Iso.refl _)
  exact Quot.sound ⟨L, hL, i, j, ⟨i'⟩⟩

private noncomputable def functionFieldEquiv_of_section {V Y : StackInGroupoids.{u}}
    (φ : StackInGroupoids.Hom V Y) (ξV : StackPoints V) (ξY : StackPoints Y)
    (sec : ∀ (T : Scheme.{u}) (y : Y.toSchPseudofunctor.obj (.mk (op T))),
      AlgebraicGeometry.IsReduced T → (∀ t : T, StackPoints.ofObj y t = ξY) →
      V.toSchPseudofunctor.obj (.mk (op T)))
    (hξ : ∀ (T : Scheme.{u}) (x : V.toSchPseudofunctor.obj (.mk (op T))),
      (∀ t : T, StackPoints.ofObj ((φ.app (.mk (op T))).toFunctor.obj x) t = ξY) ↔
        ∀ t : T, StackPoints.ofObj x t = ξV)
    (hsec_iso : ∀ (T : Scheme.{u}) (y : Y.toSchPseudofunctor.obj (.mk (op T)))
        (hred : AlgebraicGeometry.IsReduced T) (hy : ∀ t : T, StackPoints.ofObj y t = ξY),
      Nonempty ((φ.app (.mk (op T))).toFunctor.obj (sec T y hred hy) ≅ y))
    (hsec_pull : ∀ {T T' : Scheme.{u}} (g : T' ⟶ T)
      (y : Y.toSchPseudofunctor.obj (.mk (op T))) (hred : AlgebraicGeometry.IsReduced T)
      (hred' : AlgebraicGeometry.IsReduced T') (hy : ∀ t : T, StackPoints.ofObj y t = ξY),
      Nonempty ((V.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj (sec T y hred hy) ≅
        sec T' ((Y.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj y) hred'
          (fun t => (stackPoints_ofObj_map g y t).trans (hy (g t)))))
    (hliftiso : ∀ {T : Scheme.{u}} {a b : V.toSchPseudofunctor.obj (.mk (op T))}
      {y : Y.toSchPseudofunctor.obj (.mk (op T))},
      Nonempty ((φ.app (.mk (op T))).toFunctor.obj a ≅ y) →
      Nonempty ((φ.app (.mk (op T))).toFunctor.obj b ≅ y) → Nonempty (a ≅ b))
    (hsecφ : ∀ (T : Scheme.{u}) (x : V.toSchPseudofunctor.obj (.mk (op T)))
        (hred : AlgebraicGeometry.IsReduced T) (hx : ∀ t : T, StackPoints.ofObj x t = ξV),
      Nonempty (sec T ((φ.app (.mk (op T))).toFunctor.obj x) hred
        ((hξ T x).mpr hx) ≅ x)) :
    functionField Y ξY ≃+* functionField V ξV := by
  classical
  have hsecpts : ∀ {T : Scheme.{u}} (y : Y.toSchPseudofunctor.obj (.mk (op T)))
      (hred : AlgebraicGeometry.IsReduced T) (hy : ∀ t : T, StackPoints.ofObj y t = ξY) (t : T),
      StackPoints.ofObj (sec T y hred hy) t = ξV := fun y hred hy t =>
    (hξ _ _).mp (fun t => (stackPoints_ofObj_iso
      (Classical.choice (hsec_iso _ y hred hy)) t).trans (hy t)) t
  let pairY : ∀ b : {a : (T : Scheme.{u}) × V.toSchPseudofunctor.obj (.mk (op T)) //
        AlgebraicGeometry.IsReduced a.1 ∧ ∀ t : a.1, StackPoints.ofObj a.2 t = ξV},
      {a : (T : Scheme.{u}) × Y.toSchPseudofunctor.obj (.mk (op T)) //
        AlgebraicGeometry.IsReduced a.1 ∧ ∀ t : a.1, StackPoints.ofObj a.2 t = ξY} :=
    fun b => ⟨⟨b.1.1, (φ.app (.mk (op b.1.1))).toFunctor.obj b.1.2⟩, b.2.1,
      fun t => (hξ b.1.1 b.1.2).mpr b.2.2 t⟩
  let pairSec : ∀ a : {a : (T : Scheme.{u}) × Y.toSchPseudofunctor.obj (.mk (op T)) //
        AlgebraicGeometry.IsReduced a.1 ∧ ∀ t : a.1, StackPoints.ofObj a.2 t = ξY},
      {a : (T : Scheme.{u}) × V.toSchPseudofunctor.obj (.mk (op T)) //
        AlgebraicGeometry.IsReduced a.1 ∧ ∀ t : a.1, StackPoints.ofObj a.2 t = ξV} :=
    fun a => ⟨⟨a.1.1, sec a.1.1 a.1.2 a.2.1 a.2.2⟩, a.2.1, hsecpts a.1.2 a.2.1 a.2.2⟩
  let toV : functionField Y ξY → functionField V ξV := fun s =>
    ⟨fun b => s.1 (pairY b), (mem_functionField_iff V ξV _).mpr fun b₁ b₂ g hg => by
      obtain ⟨hg⟩ := hg
      exact (mem_functionField_iff Y ξY _).mp s.2 (pairY b₁) (pairY b₂) g
        ⟨(φ.app (.mk (op b₂.1.1))).toFunctor.mapIso hg ≪≫
          (Cat.Hom.toNatIso (φ.naturality g.op.toLoc)).app b₁.1.2⟩⟩
  let toY : functionField V ξV → functionField Y ξY := fun s =>
    ⟨fun a => s.1 (pairSec a), (mem_functionField_iff Y ξY _).mpr fun a b g hg => by
      obtain ⟨hg⟩ := hg
      have hpbpts : ∀ t : b.1.1,
          StackPoints.ofObj ((Y.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj a.1.2) t =
            ξY := fun t => (stackPoints_ofObj_map g a.1.2 t).trans (a.2.2 (g t))
      let pullPair : {a : (T : Scheme.{u}) × V.toSchPseudofunctor.obj (.mk (op T)) //
          AlgebraicGeometry.IsReduced a.1 ∧ ∀ t : a.1, StackPoints.ofObj a.2 t = ξV} :=
        ⟨⟨b.1.1, (V.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
          (sec a.1.1 a.1.2 a.2.1 a.2.2)⟩, b.2.1, fun t =>
          (stackPoints_ofObj_map g (sec a.1.1 a.1.2 a.2.1 a.2.2) t).trans (hsecpts a.1.2 a.2.1 a.2.2 (g t))⟩
      have hiso1 : sec b.1.1 b.1.2 b.2.1 b.2.2 ≅ sec b.1.1
          ((Y.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj a.1.2) b.2.1 hpbpts :=
        Classical.choice (hliftiso ⟨Classical.choice (hsec_iso b.1.1 b.1.2 b.2.1 b.2.2) ≪≫ hg⟩
          (hsec_iso b.1.1 _ b.2.1 hpbpts))
      have hiso : sec b.1.1 b.1.2 b.2.1 b.2.2 ≅
          (V.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
            (sec a.1.1 a.1.2 a.2.1 a.2.2) :=
        hiso1 ≪≫ (Classical.choice (hsec_pull g a.1.2 a.2.1 b.2.1 a.2.2)).symm
      have h1 := (mem_functionField_iff V ξV _).mp s.2 pullPair (pairSec b) (𝟙 _)
        ⟨hiso ≪≫ ((Cat.Hom.toNatIso (V.toSchPseudofunctor.mapId
          (.mk (op b.1.1)))).app _).symm⟩
      have h2 := (mem_functionField_iff V ξV _).mp s.2 (pairSec a) pullPair g
        ⟨Iso.refl _⟩
      rw [h1, h2]
      exact CategoryTheory.id_apply _⟩
  have hinv1 : ∀ s : functionField V ξV, toV (toY s) = s := fun s =>
    Subtype.ext (funext fun b => by
      have h := (mem_functionField_iff V ξV _).mp s.2 (pairSec (pairY b)) b (𝟙 _)
        ⟨(Classical.choice (hsecφ b.1.1 b.1.2 b.2.1 b.2.2)).symm ≪≫
          ((Cat.Hom.toNatIso (V.toSchPseudofunctor.mapId
            (.mk (op b.1.1)))).app _).symm⟩
      show s.1 (pairSec (pairY b)) = s.1 b
      exact h.symm)
  have hinv2 : ∀ s : functionField Y ξY, toY (toV s) = s := fun s =>
    Subtype.ext (funext fun a => by
      have h := (mem_functionField_iff Y ξY _).mp s.2 (pairY (pairSec a)) a (𝟙 _)
        ⟨(Classical.choice (hsec_iso a.1.1 a.1.2 a.2.1 a.2.2)).symm ≪≫
          ((Cat.Hom.toNatIso (Y.toSchPseudofunctor.mapId
            (.mk (op a.1.1)))).app _).symm⟩
      show s.1 (pairY (pairSec a)) = s.1 a
      exact h.symm)
  refine ⟨⟨toV, toY, hinv2, hinv1⟩, ?_, ?_⟩
  · intro s t
    apply Subtype.ext
    funext b
    rfl
  · intro s t
    apply Subtype.ext
    funext b
    rfl

private lemma representableOpenImmersion_twoFiberProduct_fst {S W V : StackInGroupoids.{u}}
    (ν : StackInGroupoids.Hom S W) (j : StackInGroupoids.Hom V W)
    (hj : representableOpenImmersion W.toSchPseudofunctor V.toSchPseudofunctor j) :
    representableOpenImmersion S.toSchPseudofunctor
      (twoFibreProductStack ν j).toSchPseudofunctor
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ν j) := by
  classical
  refine ⟨fun T => inferInstance, fun T => inferInstance, fun T t => ?_⟩
  obtain ⟨R, hP⟩ := hj.2.2 T (t.vcomp ν)
  let Ψst := (TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} j (t.vcomp ν)).vcomp
    ((Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence
      (TauCeti.Stack.twoFiberProduct.pullbackRightPullbackFst.{u + 1, u} ν j t)).inv.vcomp
      (TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} t
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ν j)))
  let Φ : ∀ b : Scheme.{u}ᵒᵖ,
      Limits.CategoricalPullback (j.app (.mk b)).toFunctor
        ((t.vcomp ν).app (.mk b)).toFunctor ⥤
      Limits.CategoricalPullback
        ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ν j).app (.mk b)).toFunctor
        (t.app (.mk b)).toFunctor := fun b => (Ψst.app (.mk b)).toFunctor
  haveI : ∀ b : Scheme.{u}ᵒᵖ, (Φ b).IsEquivalence := fun b =>
    inferInstanceAs (CategoryTheory.Functor.IsEquivalence
      ((((TauCeti.Stack.twoFiberProduct.swap j (t.vcomp ν)).app (.mk b)).toFunctor ⋙
        (((TauCeti.Stack.twoFiberProduct.pullbackRightPullbackFst ν j t).app
            (.mk b)).toFunctor.inv ⋙
          ((TauCeti.Stack.twoFiberProduct.swap t
            (TauCeti.Stack.twoFiberProduct.fst ν j)).app (.mk b)).toFunctor))))
  have hΦnat : ∀ (b b' : Scheme.{u}ᵒᵖ) (u : b ⟶ b'),
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} j (t.vcomp ν) u ⋙ Φ b') ≅
        (Φ b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u}
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ν j) t u) :=
    fun b b' u => NatIso.ofComponents (fun c =>
      ⟨(Ψst.naturality u.toLoc).hom.toNatTrans.app c,
        (Ψst.naturality u.toLoc).inv.toNatTrans.app c,
        (Cat.Hom.toNatIso (Ψst.naturality u.toLoc)).hom_inv_id_app c,
        (Cat.Hom.toNatIso (Ψst.naturality u.toLoc)).inv_hom_id_app c⟩)
      (fun φ => (Ψst.naturality u.toLoc).hom.toNatTrans.naturality φ)
  let R' : SpaceRep (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ν j) t :=
    { space := R.space
      isAlgebraicSpace := R.isAlgebraicSpace
      equiv := fun b => (R.equiv b) ⋙ Φ b
      isEquivalence := fun b => by
        have := R.isEquivalence b
        infer_instance
      naturality := fun u =>
        Functor.isoWhiskerRight (R.naturality u) (Φ _) ≪≫
          Functor.isoWhiskerLeft (R.equiv _) (hΦnat _ _ u) }
  have hpt : ∀ (b : Scheme.{u}ᵒᵖ)
      (y : Limits.CategoricalPullback ((t.vcomp ν).app (.mk b)).toFunctor
        (j.app (.mk b)).toFunctor),
      ((((TauCeti.Stack.twoFiberProduct.pullbackRightPullbackFst.{u + 1, u} ν j t).app
          (.mk b)).toFunctor.inv.obj y).fst).down.as = y.fst.down.as := by
    intro b y
    exact @Discrete.eq_of_hom _
      ((((TauCeti.Stack.twoFiberProduct.pullbackRightPullbackFst.{u + 1, u} ν j t).app
          (.mk b)).toFunctor.inv.obj y).fst).down (y.fst).down
      ((((TauCeti.Stack.twoFiberProduct.pullbackRightPullbackFst.{u + 1, u} ν j t).app
          (.mk b)).toFunctor.objObjPreimageIso y).hom.fst)
  have htoBase : R'.toBase = R.toBase := by
    ext b x
    simp only [HodgeAtoms.Stack.SpaceRep.toBase, R', CategoryTheory.Functor.comp_obj]
    congr 1
    exact congrArg ConcreteCategory.hom (congrArg TypeCat.ofHom (funext fun x =>
      hpt b (((TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} j (t.vcomp ν)).app
        (.mk b)).toFunctor.obj ((R.equiv b).obj ⟨⟨x⟩⟩))))
  refine ⟨R', ?_⟩
  obtain ⟨U, e, hι⟩ := hP
  exact ⟨U, e, htoBase.symm ▸ hι⟩

private lemma isGenericPoint_coarse_chart {B : Scheme.{u}} [IsLocallyNoetherian B]
    {Y : StackOver B} {M : AlgSpace.{u}} {π : StackInGroupoids.Hom Y.X (ofAlgSpace M)}
    (hDM : IsDeligneMumford Y.X)
    (hSep : dmFiniteTypeProperStacks.IsSeparatedStack Y)
    (hFT : dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (hCoarse : coarseModuliSpaceDMStack Y hDM hSep hFT M π)
    {Vsch : Scheme.{u}} [AlgebraicGeometry.IsIntegral Vsch] {jAW : yoneda.obj Vsch ⟶ M.obj}
    (hjAW : (@IsOpenImmersion).presheaf jAW)
    (hdAW : DenseRange (Points.map jAW))
    {T : Scheme.{u}} [AlgebraicGeometry.IsIntegral T] {g : T ⟶ Vsch} [IsDominant g]
    {tchart : StackInGroupoids.Hom (schemeStack T) Y.X}
    (hm : Nonempty (Pseudofunctor.StrongTrans.Modification (tchart.vcomp π)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map g ≫ jAW)))) :
    @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology Y.X)
      (StackPoints.ofObj ((tchart.app (.mk (op T))).toFunctor.obj
        (show (schemeStack T).toSchPseudofunctor.obj (.mk (op T)) from ⟨⟨𝟙 T⟩⟩))
        (genericPoint T)) Set.univ := by
  classical
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points Y.X) :=
    dmFiniteTypeProperStacks.pointsTopology Y.X
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points (ofAlgSpace M)) :=
    dmFiniteTypeProperStacks.pointsTopology (ofAlgSpace M)
  let ηT : T := genericPoint T
  let ηV : Vsch := genericPoint Vsch
  let tobj : Y.X.toSchPseudofunctor.obj (.mk (op T)) :=
    (tchart.app (.mk (op T))).toFunctor.obj ⟨⟨𝟙 T⟩⟩
  let ξ : StackPoints Y.X := StackPoints.ofObj tobj ηT
  obtain ⟨e, he⟩ := coarseMap_pointsHomeomorph_overBase Y hDM hSep hFT M π hCoarse
  have hfield_nonempty : ∀ {S : Scheme.{u}}, IsSpecOfField S → Nonempty S := by
    rintro S ⟨K, hK, ⟨eS⟩⟩
    obtain ⟨I, hI⟩ := @Ideal.exists_maximal K _ hK.nontrivial
    exact ⟨eS.inv.base ⟨I, hI.isPrime⟩⟩
  have hgenV : IsGenericPoint (schemePoint Vsch ηV) Set.univ := by
    rw [isGenericPoint_iff_specializes]
    intro p
    constructor
    · intro _
      exact Set.mem_univ _
    · intro _
      obtain ⟨a, rfl⟩ := Points.exists_rep p
      obtain ⟨l⟩ := hfield_nonempty a.isSpecOfField
      let f : a.S ⟶ Vsch := a.x
      have hp_eq : Points.mk a = schemePoint Vsch (f l) := by
        rw [← schemePoint_map f l]
        simp only [schemePoint, Points.map_mk]
        exact Points.sound ⟨Spec (a.S.residueField l),
          ⟨a.S.residueField l, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          a.S.fromSpecResidueField l, 𝟙 _, by
            change a.S.fromSpecResidueField l ≫ a.x = a.S.fromSpecResidueField l ≫ f
            rfl⟩
      rw [hp_eq]
      rw [specializes_iff_forall_open]
      intro U hU hmem
      have hpre : IsOpen (schemePoint Vsch ⁻¹' U) := by
        have h := isOpen_iSup_iff.mp (isOpen_iSup_iff.mp hU Vsch) (𝟙 (yoneda.obj Vsch))
        rw [isOpen_coinduced] at h
        have hfun : (fun y => Points.map (𝟙 (yoneda.obj Vsch)) (schemePoint Vsch y)) =
            schemePoint Vsch := funext fun y => pointsMap_id _ _
        rwa [hfun] at h
      have hsp : ηV ⤳ f l :=
        (genericPoint_spec Vsch).specializes_iff_mem.2 (Set.mem_univ _)
      exact hsp.mem_open hpre hmem
  have hgenM : IsGenericPoint (Points.map jAW (schemePoint Vsch ηV)) Set.univ := by
    show closure {Points.map jAW (schemePoint Vsch ηV)} = Set.univ
    apply Set.Subset.antisymm (Set.subset_univ _)
    have h1 : Points.map jAW '' closure ({schemePoint Vsch ηV} : Set _) ⊆
        closure (Points.map jAW '' {schemePoint Vsch ηV}) :=
      image_closure_subset_closure_image (pointsMap_continuous jAW)
    rw [hgenV.def, Set.image_univ, Set.image_singleton] at h1
    rw [← hdAW.closure_eq]
    exact closure_minimal h1 isClosed_closure
  obtain ⟨eM, heM⟩ := HodgeAtoms.Stack.points_space_agreement_homeomorph M
  have hgenMdm : IsGenericPoint (eM (Points.map jAW (schemePoint Vsch ηV))) Set.univ := by
    show closure {eM (Points.map jAW (schemePoint Vsch ηV))} = Set.univ
    calc closure {eM (Points.map jAW (schemePoint Vsch ηV))}
        = eM '' closure {Points.map jAW (schemePoint Vsch ηV)} := by
          rw [Homeomorph.image_closure]
          congr 1
          rw [Set.image_singleton]
      _ = Set.univ := by
          rw [hgenM.def]
          exact Set.image_univ_of_surjective (EquivLike.surjective eM)
  have heξ : e ξ = eM (Points.map jAW (schemePoint Vsch ηV)) := by
    let objκ : (schemeStack T).toSchPseudofunctor.obj (.mk (op (Spec (T.residueField ηT)))) :=
      ⟨⟨T.fromSpecResidueField ηT⟩⟩
    have hnat : (Y.X.toSchPseudofunctor.map (T.fromSpecResidueField ηT).op.toLoc).toFunctor.obj
        tobj ≅ (tchart.app (.mk (op (Spec (T.residueField ηT))))).toFunctor.obj
          objκ :=
      ((Cat.Hom.toNatIso (tchart.naturality (T.fromSpecResidueField ηT).op.toLoc)).app
        ⟨⟨𝟙 T⟩⟩).symm
    have hiso := asIso (((Classical.choice hm).app
      (.mk (op (Spec (T.residueField ηT))))).toNatTrans.app objκ)
    have helem : ((M.obj.map (𝟙 (Spec (T.residueField ηT))).op)
          (((π.app (.mk (op (Spec (T.residueField ηT))))).toFunctor.obj
            ((Y.X.toSchPseudofunctor.map (T.fromSpecResidueField ηT).op.toLoc).toFunctor.obj
              tobj)).down.as)) =
        ((M.obj.map (Spec.map (g.residueFieldMap ηT)).op)
          (jAW.app (op (Spec (Vsch.residueField (g ηT))))
            (Vsch.fromSpecResidueField (g ηT)))) := by
      have h1 := hom_eq (M.obj)
        (((π.app (.mk (op (Spec (T.residueField ηT))))).toFunctor.mapIso hnat).hom)
      have h2 := hom_eq (M.obj) hiso.hom
      have h3 : (jAW.app (op (Spec (T.residueField ηT))))
          ((yoneda.map g).app (op (Spec (T.residueField ηT))) (T.fromSpecResidueField ηT)) =
          ((M.obj.map (Spec.map (g.residueFieldMap ηT)).op)
            (jAW.app (op (Spec (Vsch.residueField (g ηT))))
              (Vsch.fromSpecResidueField (g ηT)))) := by
        rw [← jAW.naturality_apply (Spec.map (g.residueFieldMap ηT)).op
          (Vsch.fromSpecResidueField (g ηT))]
        congr 1
        exact (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField g ηT).symm
      simp only [show ((𝟙 (Spec (T.residueField ηT))).op) =
          𝟙 (op (Spec (T.residueField ηT))) from rfl,
        CategoryTheory.Functor.map_id, CategoryTheory.id_apply] at *
      exact h1.trans (h2.trans h3)
    have heξ : e ξ = eM (Points.map jAW (schemePoint Vsch ηV)) :=
      (he (⟨Spec (T.residueField ηT), IsSpecOfField.ofSpec (T.residueField ηT) (Field.toIsField _),
          ((Y.X.toSchPseudofunctor.map (T.fromSpecResidueField ηT).op.toLoc).toFunctor.obj
            tobj)⟩ : StackFieldPoint Y.X.toSchPseudofunctor)).trans (by
        change Quot.mk _ ⟨Spec (T.residueField ηT), IsSpecOfField.ofSpec _ (Field.toIsField _),
          (π.app (.mk (op (Spec (T.residueField ηT))))).toFunctor.obj
            ((Y.X.toSchPseudofunctor.map (T.fromSpecResidueField ηT).op.toLoc).toFunctor.obj
              tobj)⟩ =
          eM (Points.map jAW (schemePoint Vsch (genericPoint Vsch)))
        rw [← g.genericPoint_eq_of_isDominant, schemePoint_eq, Points.map_mk]
        dsimp only
        have hdisc : Discrete.mk ((M.obj.map (𝟙 (Spec (T.residueField ηT))).op)
              (((π.app (.mk (op (Spec (T.residueField ηT))))).toFunctor.obj
                ((Y.X.toSchPseudofunctor.map (T.fromSpecResidueField ηT).op.toLoc).toFunctor.obj
                  tobj)).down.as)) =
            Discrete.mk ((M.obj.map (Spec.map (g.residueFieldMap ηT)).op)
              (jAW.app (op (Spec (Vsch.residueField (g ηT))))
                (Vsch.fromSpecResidueField (g ηT)))) :=
          Discrete.ext helem
        have hrel : (Quot.mk _
              (⟨Spec (T.residueField ηT), IsSpecOfField.ofSpec _ (Field.toIsField _),
                (π.app (.mk (op (Spec (T.residueField ηT))))).toFunctor.obj
                  ((Y.X.toSchPseudofunctor.map (T.fromSpecResidueField ηT).op.toLoc).toFunctor.obj
                    tobj)⟩ : StackFieldPoint (ofAlgSpace M).toSchPseudofunctor) :
              dmFiniteTypeProperStacks.points (ofAlgSpace M)) =
            (Quot.mk _
              (StackFieldPoint.mk (Spec (Vsch.residueField (g ηT)))
                (IsSpecOfField.ofSpec _ (Field.toIsField _))
                (ULift.up (Discrete.mk
                  (jAW.app (op (Spec (Vsch.residueField (g ηT))))
                    (Vsch.fromSpecResidueField (g ηT)))))) :
                dmFiniteTypeProperStacks.points (ofAlgSpace M)) := by
          apply Quot.sound
          refine ⟨Spec (T.residueField ηT), IsSpecOfField.ofSpec _ (Field.toIsField _),
            𝟙 _, Spec.map (g.residueFieldMap ηT), ⟨?_⟩⟩
          exact eqToIso (ULift.ext hdisc)
        have hlift : eM (Points.mk ⟨Spec (Vsch.residueField (g ηT)),
              IsSpecOfField.ofSpec _ (Field.toIsField _),
              jAW.app (op (Spec (Vsch.residueField (g ηT))))
                (Vsch.fromSpecResidueField (g ηT))⟩) =
            Quot.mk _ ⟨Spec (Vsch.residueField (g ηT)), IsSpecOfField.ofSpec _ (Field.toIsField _),
              ⟨⟨jAW.app (op (Spec (Vsch.residueField (g ηT))))
                (Vsch.fromSpecResidueField (g ηT))⟩⟩⟩ :=
          heM _
        exact hrel.trans hlift.symm)
    exact heξ
  exact @isGenericPoint_iff_specializes _ (dmFiniteTypeProperStacks.pointsTopology Y.X) _ _
    |>.mpr (fun y => ⟨fun _ => Set.mem_univ _, fun _ => by
      have h1 : e ξ ⤳ e y := by
        rw [heξ]
        exact hgenMdm.specializes (Set.mem_univ _)
      have h2 := h1.map e.continuous_invFun
      show ξ ⤳ y
      exact (Homeomorph.symm_apply_apply e ξ).symm ▸
        (Homeomorph.symm_apply_apply e y).symm ▸ h2⟩)

private lemma exists_genericPoint_atlas_twoFiberProduct {B : Scheme.{u}} [B.IsSeparated]
    [CompactSpace B] [IsLocallyNoetherian B]
    (X : StackOver B) (W : IntegralClosedSubstack X)
    (S : StackOver B) (sourceWhole : IntegralClosedSubstack S)
    (source_is_whole : sourceWhole.W.objects.prop = ⊤)
    (ν : StackOver.Hom S (W.W.toStackOver X))
    (birationalOpen : StackOver B)
    (birationalOpenMap : StackOver.Hom birationalOpen (W.W.toStackOver X))
    (birationalOpenImmersion : dmStackOpenImmersion (W.W.toStackOver X) birationalOpen birationalOpenMap)
    (birationalDense :
      (letI : TopologicalSpace (dmFiniteTypeProperStacks.points birationalOpen.X) :=
        dmFiniteTypeProperStacks.pointsTopology birationalOpen.X
      letI : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
        dmFiniteTypeProperStacks.pointsTopology W.W.toStack
      ∃ f : dmFiniteTypeProperStacks.points birationalOpen.X →
          dmFiniteTypeProperStacks.points W.W.toStack,
        Continuous f ∧
          (∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) birationalOpen.X) (s : T),
            f (dmFiniteTypeProperStacks.pointOfScheme birationalOpen.X T t s) =
              dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T
                (t.vcomp birationalOpenMap.left) s) ∧
          DenseRange f))
    (birationalProjectionEquivalence : ∀ b : Scheme.{u}ᵒᵖ,
      ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ν.left birationalOpenMap.left).app ⟨b⟩).toFunctor.IsEquivalence)
    {U0 : Scheme.{u}}
    (tProd : (schemeStack U0).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} ν.left birationalOpenMap.left))
    (_hEt : IsRepresentableWith (HoldsViaSome @Etale) tProd)
    (_hSurj : IsRepresentableWith (HoldsViaSome @Surjective) tProd) :
    ∃ u : U0,
      @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology S.X)
        (dmFiniteTypeProperStacks.pointOfScheme S.X U0
          (tProd.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ν.left birationalOpenMap.left)) u)
        Set.univ ∧
      @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology birationalOpen.X)
        (dmFiniteTypeProperStacks.pointOfScheme birationalOpen.X U0
          (tProd.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ν.left birationalOpenMap.left)) u)
        Set.univ := by
  classical
  obtain ⟨-, -, -, -, -, -, hjrep⟩ := birationalOpenImmersion
  -- Points maps with continuity and object compatibility, for any stack morphism.
  have hmap : ∀ {A B : StackInGroupoids.{u}} (φ : StackInGroupoids.Hom A B),
      ∃ f : StackPoints A → StackPoints B,
        @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology A)
          (dmFiniteTypeProperStacks.pointsTopology B) f ∧
        (∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) A) (s : T),
          f (dmFiniteTypeProperStacks.pointOfScheme A T t s) =
            dmFiniteTypeProperStacks.pointOfScheme B T (t.vcomp φ) s) ∧
        ∀ (T : Scheme.{u}) (x : A.toSchPseudofunctor.obj (.mk (op T))) (t : T),
          f (StackPoints.ofObj x t) =
            StackPoints.ofObj ((φ.app (.mk (op T))).toFunctor.obj x) t := by
    intro A B φ
    obtain ⟨f, hfcompat, hfobj⟩ := exists_stackPointsMap_ofObj φ
    obtain ⟨f', hf'cont, hf'compat⟩ := points_map_continuous φ
    have hff : f' = f := points_map_unique φ hf'compat hfcompat
    exact ⟨f, hff.symm ▸ hf'cont, hfcompat, hfobj⟩
  have hpt_eq : ∀ {Y : StackInGroupoids.{u}} {T : Scheme.{u}}
      {η θ : StackInGroupoids.Hom (schemeStack T) Y}
      (Γ : Pseudofunctor.StrongTrans.Modification η θ) (x : T),
      dmFiniteTypeProperStacks.pointOfScheme Y T η x =
        dmFiniteTypeProperStacks.pointOfScheme Y T θ x := by
    intro Y T η θ Γ x
    rw [HodgeAtoms.Stack.dmFiniteTypeProperStacks_pointOfScheme,
      HodgeAtoms.Stack.dmFiniteTypeProperStacks_pointOfScheme,
      StackPoints.ofScheme_eq_ofObj, StackPoints.ofScheme_eq_ofObj]
    exact stackPoints_ofObj_iso (asIso (((Γ.app (.mk (op T))).toNatTrans.app ⟨⟨𝟙 T⟩⟩))) x
  have hspec_pt : ∀ {S : Scheme.{u}}, IsSpecOfField S → Nonempty S := by
    rintro S ⟨K, hK, ⟨eS⟩⟩
    obtain ⟨I, hI⟩ := @Ideal.exists_maximal K _ hK.nontrivial
    exact ⟨eS.inv.base ⟨I, hI.isPrime⟩⟩
  have hmk : ∀ {A : StackInGroupoids.{u}} (a : StackFieldPoint A.toSchPseudofunctor) (t : a.S),
      (Quot.mk _ a : StackPoints A) = StackPoints.ofObj a.x t := by
    intro A a t
    rw [StackPoints.ofObj_eq_quot_mk]
    refine Quot.sound ⟨Spec (a.S.residueField t),
      ⟨a.S.residueField t, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      a.S.fromSpecResidueField t, 𝟙 _, ⟨?_⟩⟩
    exact ((Cat.Hom.toNatIso (A.toSchPseudofunctor.mapId _)).app _).symm
  -- The open immersion's points map is an open map.
  obtain ⟨fJ, hfJcont, hfJcompat, hfJobj⟩ := hmap birationalOpenMap.left
  have hfJinj : Function.Injective fJ :=
    stackPointsMap_injective_openImmersion _ hjrep hfJobj
  have hfJopen : @IsOpenMap _ _ (dmFiniteTypeProperStacks.pointsTopology birationalOpen.X)
      (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) fJ := by
    intro U hU
    have hU' : @IsOpen _ (StackPoints.instTopologicalSpace birationalOpen.X) U := hU
    change @IsOpen _ (StackPoints.instTopologicalSpace W.W.toStack) (fJ '' U)
    rw [StackPoints.isOpen_iff_ofScheme]
    intro T' t'
    obtain ⟨U', ι0, φpb, hι0, hφequiv, hsndmod, hfstmod⟩ :=
      representableOpenImmersion_pullback_representation t' birationalOpenMap.left hjrep
    obtain ⟨hfstmod⟩ := hfstmod
    obtain ⟨hsndmod⟩ := hsndmod
    haveI : IsOpenImmersion ι0 := hι0
    have hcomp : ∀ y : U',
        fJ (StackPoints.ofScheme
          (φpb.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
            birationalOpenMap.left t')) y) =
          StackPoints.ofScheme t' (ι0 y) := by
      intro y
      have step2 : dmFiniteTypeProperStacks.pointOfScheme _ U'
            ((φpb.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
              birationalOpenMap.left t')).vcomp birationalOpenMap.left) y =
          dmFiniteTypeProperStacks.pointOfScheme _ U'
            ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map ι0)).vcomp t') y :=
        (hpt_eq hfstmod.hom.as y).symm
      have step3 : dmFiniteTypeProperStacks.pointOfScheme _ U'
            ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map ι0)).vcomp t') y =
          StackPoints.ofScheme t' (ι0 y) := by
        show StackPoints.ofScheme
            ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map ι0)).vcomp t') y = _
        refine (StackPoints.ofScheme_eq_ofObj _ y).trans ?_
        refine (stackPoints_ofObj_iso
          ((Cat.Hom.toNatIso (t'.naturality ι0.op.toLoc)).app ⟨⟨𝟙 T'⟩⟩) y).trans ?_
        refine (stackPoints_ofObj_map ι0 _ y).trans ?_
        exact (StackPoints.ofScheme_eq_ofObj t' (ι0 y)).symm
      have step1 : fJ (StackPoints.ofScheme
            (φpb.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
              birationalOpenMap.left t')) y) =
          dmFiniteTypeProperStacks.pointOfScheme _ U'
            ((φpb.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
              birationalOpenMap.left t')).vcomp birationalOpenMap.left) y := by
        show fJ (dmFiniteTypeProperStacks.pointOfScheme _ U'
            (φpb.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
              birationalOpenMap.left t')) y) = _
        rw [hfJcompat]
      exact step1.trans (step2.trans step3)
    have hpre : (StackPoints.ofScheme t') ⁻¹' (fJ '' U) =
        ι0 '' ((StackPoints.ofScheme
          (φpb.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
            birationalOpenMap.left t'))) ⁻¹' U) := by
      ext s
      constructor
      · rintro ⟨v, hvU, hv⟩
        obtain ⟨y, hy⟩ := chartRegularRep_openRestriction_factorThrough_pointLift
          birationalOpenMap.left fJ hfJcompat T' U' t' ι0 φpb hφequiv ⟨hsndmod⟩ s ⟨v, hv⟩
        refine ⟨y, ?_, hy⟩
        have h1 : fJ (StackPoints.ofScheme
            (φpb.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
              birationalOpenMap.left t')) y) = fJ v := by
          rw [hcomp y, hy, ← hv]
        have h2 : StackPoints.ofScheme
            (φpb.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
              birationalOpenMap.left t')) y = v :=
          hfJinj h1
        show StackPoints.ofScheme
          (φpb.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
            birationalOpenMap.left t')) y ∈ U
        rw [h2]; exact hvU
      · rintro ⟨y, hy, rfl⟩
        exact ⟨StackPoints.ofScheme
          (φpb.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
            birationalOpenMap.left t')) y, hy, hcomp y⟩
    rw [hpre]
    exact (AlgebraicGeometry.Scheme.Hom.isOpenEmbedding ι0).isOpenMap _
      ((StackPoints.isOpen_iff_ofScheme.mp hU') U'
      (φpb.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
        birationalOpenMap.left t')))
  -- Points maps for the two projections, `ν`, the whole inclusion, and the equivalence inverse.
  let fstH : StackInGroupoids.Hom (twoFibreProductStack ν.left birationalOpenMap.left) S.X :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ν.left birationalOpenMap.left
  let sndH : StackInGroupoids.Hom (twoFibreProductStack ν.left birationalOpenMap.left)
      birationalOpen.X :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ν.left birationalOpenMap.left
  obtain ⟨fFst, hfFstcont, hfFstcompat, hfFstobj⟩ := hmap fstH
  obtain ⟨fν, hfνcont, hfνcompat, hfνobj⟩ := hmap ν.left
  obtain ⟨fIncl, hfInclcont, hfInclcompat, hfInclobj⟩ :=
    hmap (ClosedSubstack.inclusionOver S sourceWhole.W).left
  haveI : ∀ b : Scheme.{u}ᵒᵖ, ((sndH.app ⟨b⟩).toFunctor).IsEquivalence :=
    birationalProjectionEquivalence
  let eqv := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence sndH
  have heqvh : eqv.hom = sndH :=
    Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_hom sndH
  obtain ⟨fSnd, hfSndcont, hfSndcompat, hfSndobj⟩ := hmap eqv.hom
  rw [heqvh] at hfSndcompat hfSndobj
  obtain ⟨fInv, hfInvcont, hfInvcompat, hfInvobj⟩ := hmap eqv.inv
  have hfSndInv : ∀ y, fSnd (fInv y) = y := by
    intro y
    induction y using Quot.ind with
    | _ a =>
      obtain ⟨t⟩ := hspec_pt a.isSpecOfField
      rw [hmk a t, hfInvobj, hfSndobj, ← heqvh]
      exact stackPoints_ofObj_iso
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eqv.counit
          (.mk (op a.S)))).app a.x) t
  have hfInvSnd : ∀ z, fInv (fSnd z) = z := by
    intro z
    induction z using Quot.ind with
    | _ a =>
      obtain ⟨t⟩ := hspec_pt a.isSpecOfField
      rw [hmk a t, hfSndobj, hfInvobj, ← heqvh]
      exact stackPoints_ofObj_iso
        (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eqv.unit
          (.mk (op a.S)))).app a.x).symm) t
  have hfSndinj : Function.Injective fSnd := fun a b h => by
    rw [← hfInvSnd a, ← hfInvSnd b, h]
  -- The dense range of `fJ` and the generic point of `S`.
  obtain ⟨fV, hfVcont, hfVcompat, hfVdense⟩ := birationalDense
  have hfJ_eq : fJ = fV := points_map_unique _ hfJcompat hfVcompat
  have hfJdense : DenseRange fJ := hfJ_eq ▸ hfVdense
  obtain ⟨U1, p1, hp1Et, hp1Surj⟩ := sourceWhole.etaleAtlas_exists
  obtain ⟨z1, -, -, -, hηSW0⟩ :=
    integralClosedSubstack_atlas_genericPoint sourceWhole U1 p1 hp1Et hp1Surj
  have hfInclsurj : Function.Surjective fIncl := by
    intro y
    induction y using Quot.ind with
    | _ a =>
      obtain ⟨t⟩ := hspec_pt a.isSpecOfField
      haveI : ∀ b : Scheme.{u}ᵒᵖ,
          (((ClosedSubstack.inclusionOver S sourceWhole.W).left.app
            ⟨b⟩).toFunctor).IsEquivalence :=
        fun b => ObjectProperty.isEquivalence_ι
          (P := sourceWhole.W.objects.prop ⟨b⟩) (congrArg (fun Q => Q ⟨b⟩) source_is_whole)
      let x0 := (((ClosedSubstack.inclusionOver S sourceWhole.W).left.app
        (.mk (op a.S))).toFunctor.asEquivalence).inverse.obj a.x
      refine ⟨Quot.mk _ ⟨a.S, a.isSpecOfField, x0⟩, ?_⟩
      rw [hmk ⟨a.S, a.isSpecOfField, x0⟩ t, hfInclobj, hmk a t]
      exact stackPoints_ofObj_iso
        ((((ClosedSubstack.inclusionOver S sourceWhole.W).left.app
          (.mk (op a.S))).toFunctor.asEquivalence).counitIso.app a.x) t
  set ηS : StackPoints S.X :=
    fIncl (dmFiniteTypeProperStacks.pointOfScheme sourceWhole.W.toStack U1 p1 z1) with hηSdef
  have hηSgen : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology S.X) ηS Set.univ := by
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points S.X) :=
      dmFiniteTypeProperStacks.pointsTopology S.X
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points sourceWhole.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology sourceWhole.W.toStack
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points S.toOver.left) :=
      dmFiniteTypeProperStacks.pointsTopology S.toOver.left
    letI : TopologicalSpace
        (dmFiniteTypeProperStacks.points (sourceWhole.W.toStackOver S).toOver.left) :=
      dmFiniteTypeProperStacks.pointsTopology (sourceWhole.W.toStackOver S).toOver.left
    show closure {ηS} = Set.univ
    apply Set.eq_univ_of_univ_subset
    intro y _
    obtain ⟨x, hx⟩ := hfInclsurj y
    have hmem : x ∈ closure
        ({dmFiniteTypeProperStacks.pointOfScheme sourceWhole.W.toStack U1 p1 z1} : Set _) :=
      hηSW0.def.symm ▸ Set.mem_univ x
    have h2 := image_closure_subset_closure_image hfInclcont
      (s := {dmFiniteTypeProperStacks.pointOfScheme sourceWhole.W.toStack U1 p1 z1})
      ⟨x, hmem, hx⟩
    exact Set.image_singleton ▸ h2
  -- `ν` composed with `fst` equals `j` composed with `snd` on points.
  have hνfst : fν ∘ fFst = fJ ∘ fSnd := by
    apply points_map_unique (fstH.vcomp ν.left)
    · intro T t s
      show fν (fFst (dmFiniteTypeProperStacks.pointOfScheme _ T t s)) = _
      rw [hfFstcompat]
      change fν (dmFiniteTypeProperStacks.pointOfScheme S.toOver.left T (t.vcomp fstH) s) = _
      rw [hfνcompat]
      exact hpt_eq (Pseudofunctor.StrongTrans.associator t fstH ν.left).hom.as s
    · intro T t s
      show fJ (fSnd (dmFiniteTypeProperStacks.pointOfScheme _ T t s)) = _
      rw [hfSndcompat]
      change fJ (dmFiniteTypeProperStacks.pointOfScheme birationalOpen.toOver.left T
        (t.vcomp sndH) s) = _
      rw [hfJcompat]
      exact (hpt_eq (Pseudofunctor.StrongTrans.associator t sndH
        birationalOpenMap.left).hom.as s).trans
        (hpt_eq (Pseudofunctor.StrongTrans.whiskerLeft t
          (TauCeti.Stack.twoFiberProduct.iso ν.left birationalOpenMap.left).inv).as s)
  have hfνgen : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack)
      (fν ηS) Set.univ := by
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology W.W.toStack
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points S.X) :=
      dmFiniteTypeProperStacks.pointsTopology S.X
    letI : TopologicalSpace
        (dmFiniteTypeProperStacks.points (W.W.toStackOver X).toOver.left) :=
      dmFiniteTypeProperStacks.pointsTopology (W.W.toStackOver X).toOver.left
    show closure {fν ηS} = Set.univ
    apply Set.eq_univ_of_univ_subset
    have hsub : Set.range fJ ⊆ closure ({fν ηS} : Set _) := by
      rintro _ ⟨v, rfl⟩
      have h1 : fν '' closure ({ηS} : Set (StackPoints S.X)) ⊆
          closure ({fν ηS} : Set _) := by
        intro z hz
        have h := image_closure_subset_closure_image hfνcont
          (s := ({ηS} : Set (StackPoints S.X))) hz
        have h' : z ∈ closure ({fν ηS} : Set _) :=
          Set.image_singleton (f := fν) (a := ηS) ▸ h
        exact h'
      apply h1
      refine ⟨fFst (fInv v), ?_, ?_⟩
      · exact hηSgen.def.symm ▸ Set.mem_univ _
      · have h3 := congrFun hνfst (fInv v)
        exact h3.trans (congrArg fJ (hfSndInv v))
    rw [← hfJdense.closure_range]
    exact closure_minimal hsub isClosed_closure
  -- A generic point of `V` over `ν ηS`.
  have hVne : Nonempty (StackPoints birationalOpen.X) := by
    by_contra hcon
    rw [not_nonempty_iff] at hcon
    have hempty : Set.range fJ = (∅ : Set _) := by
      ext y
      constructor
      · rintro ⟨x, -⟩
        exact (hcon.false x).elim
      · intro hy
        exact (Set.notMem_empty y hy).elim
    have h1 := hfJdense.closure_range
    rw [hempty, closure_empty] at h1
    exact Set.eq_empty_iff_forall_notMem.mp h1.symm (fν ηS) (Set.mem_univ _)
  obtain ⟨v0⟩ := hVne
  have hmemrange : fν ηS ∈ Set.range fJ := by
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology W.W.toStack
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points birationalOpen.X) :=
      dmFiniteTypeProperStacks.pointsTopology birationalOpen.X
    have hopen : IsOpen (Set.range fJ) :=
      Set.image_univ (f := fJ) ▸ hfJopen Set.univ isOpen_univ
    have hspec0 : fν ηS ⤳ fJ v0 := hfνgen.specializes (Set.mem_univ (fJ v0))
    exact hspec0.mem_open hopen ⟨v0, rfl⟩
  obtain ⟨ηV', hηV'⟩ := hmemrange
  have hηV'gen : @IsGenericPoint (StackPoints birationalOpen.toOver.left)
      (dmFiniteTypeProperStacks.pointsTopology birationalOpen.toOver.left)
      ηV' Set.univ := by
    letI : TopologicalSpace (StackPoints birationalOpen.toOver.left) :=
      dmFiniteTypeProperStacks.pointsTopology birationalOpen.toOver.left
    letI : TopologicalSpace (StackPoints (W.W.toStackOver X).toOver.left) :=
      dmFiniteTypeProperStacks.pointsTopology (W.W.toStackOver X).toOver.left
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology W.W.toStack
    refine isGenericPoint_iff_specializes.mpr ?_
    intro y
    constructor
    · intro _
      exact Set.mem_univ _
    · intro _
      refine specializes_iff_forall_open.mpr ?_
      intro U hUopen hyU
      have hspec : fJ ηV' ⤳ fJ y := by
        rw [hηV']
        exact hfνgen.specializes (Set.mem_univ _)
      have hmem : fJ ηV' ∈ fJ '' U := hspec.mem_open (hfJopen U hUopen) ⟨y, hyU, rfl⟩
      obtain ⟨z, hzU, hz⟩ := hmem
      have hzy : z = ηV' := hfJinj hz
      rw [← hzy]; exact hzU
  -- The pair point over `(ηS, ηV')` in the 2-fibre product.
  obtain ⟨aSW, haSW⟩ := Quot.exists_rep
    (dmFiniteTypeProperStacks.pointOfScheme sourceWhole.W.toStack U1 p1 z1)
  obtain ⟨tS⟩ := hspec_pt aSW.isSpecOfField
  let sobj := ((ClosedSubstack.inclusionOver S sourceWhole.W).left.app
    (.mk (op aSW.S))).toFunctor.obj aSW.x
  have hηSeq : ηS = StackPoints.ofObj sobj tS := by
    show fIncl _ = _
    rw [← haSW, hmk aSW tS]
    exact hfInclobj aSW.S aSW.x tS
  obtain ⟨bV, haV⟩ := Quot.exists_rep ηV'
  obtain ⟨tV⟩ := hspec_pt bV.isSpecOfField
  have hWobj : StackPoints.ofObj ((ν.left.app (.mk (op aSW.S))).toFunctor.obj sobj) tS =
      StackPoints.ofObj ((birationalOpenMap.left.app (.mk (op bV.S))).toFunctor.obj bV.x) tV := by
    rw [← hfνobj, ← hηSeq, ← hfJobj, ← hmk bV tV, haV]
    exact hηV'.symm
  let Afp : StackFieldPoint W.W.toStack.toSchPseudofunctor :=
    ⟨Spec (aSW.S.residueField tS), ⟨aSW.S.residueField tS, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      (W.W.toStack.toSchPseudofunctor.map
        (aSW.S.fromSpecResidueField tS).op.toLoc).toFunctor.obj
        ((ν.left.app (.mk (op aSW.S))).toFunctor.obj sobj)⟩
  let Bfp : StackFieldPoint W.W.toStack.toSchPseudofunctor :=
    ⟨Spec (bV.S.residueField tV), ⟨bV.S.residueField tV, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      (W.W.toStack.toSchPseudofunctor.map
        (bV.S.fromSpecResidueField tV).op.toLoc).toFunctor.obj
        ((birationalOpenMap.left.app (.mk (op bV.S))).toFunctor.obj bV.x)⟩
  have hA : (Quot.mk _ Afp : StackPoints W.W.toStack) =
      StackPoints.ofObj ((ν.left.app (.mk (op aSW.S))).toFunctor.obj sobj) tS :=
    (StackPoints.ofObj_eq_quot_mk ..).symm
  have hB : (Quot.mk _ Bfp : StackPoints W.W.toStack) =
      StackPoints.ofObj ((birationalOpenMap.left.app (.mk (op bV.S))).toFunctor.obj bV.x) tV :=
    (StackPoints.ofObj_eq_quot_mk ..).symm
  obtain ⟨L, hL, iS, iV, ⟨e⟩⟩ := stackPoints_eq_implies_rel (a := Afp) (b := Bfp) (by
    rw [hA, hB]; exact hWobj)
  let sL := (S.X.toSchPseudofunctor.map
    ((iS ≫ aSW.S.fromSpecResidueField tS).op.toLoc)).toFunctor.obj sobj
  let vL := (birationalOpen.X.toSchPseudofunctor.map
    ((iV ≫ bV.S.fromSpecResidueField tV).op.toLoc)).toFunctor.obj bV.x
  have e' : ((ν.left.app (.mk (op L))).toFunctor.obj sL) ≅
      ((birationalOpenMap.left.app (.mk (op L))).toFunctor.obj vL) :=
    ((Cat.Hom.toNatIso (ν.left.naturality
      ((iS ≫ aSW.S.fromSpecResidueField tS).op.toLoc))).app sobj) ≪≫
    ((Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapComp
      (aSW.S.fromSpecResidueField tS).op.toLoc iS.op.toLoc)).app _) ≪≫
    e ≪≫
    (((Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapComp
      (bV.S.fromSpecResidueField tV).op.toLoc iV.op.toLoc)).app _).symm) ≪≫
    (((Cat.Hom.toNatIso (birationalOpenMap.left.naturality
      ((iV ≫ bV.S.fromSpecResidueField tV).op.toLoc))).app bV.x).symm)
  obtain ⟨tL⟩ := hspec_pt hL
  let zL : (twoFibreProductStack ν.left birationalOpenMap.left).toSchPseudofunctor.obj
      (.mk (op L)) := ⟨sL, vL, e'⟩
  have hfFstz : fFst (StackPoints.ofObj zL tL) = ηS := by
    rw [hfFstobj]
    show StackPoints.ofObj sL tL = ηS
    rw [hηSeq]
    show StackPoints.ofObj ((S.X.toSchPseudofunctor.map
      ((iS ≫ aSW.S.fromSpecResidueField tS).op.toLoc)).toFunctor.obj sobj) tL = _
    exact (stackPoints_ofObj_map (iS ≫ aSW.S.fromSpecResidueField tS) sobj tL).trans
      (congrArg (StackPoints.ofObj sobj) (Scheme.fromSpecResidueField_apply tS (iS tL)))
  have hfSndz : fSnd (StackPoints.ofObj zL tL) = ηV' := by
    rw [hfSndobj]
    show StackPoints.ofObj vL tL = ηV'
    rw [← haV, hmk bV tV]
    show StackPoints.ofObj ((birationalOpen.X.toSchPseudofunctor.map
      ((iV ≫ bV.S.fromSpecResidueField tV).op.toLoc)).toFunctor.obj bV.x) tL = _
    exact (stackPoints_ofObj_map (iV ≫ bV.S.fromSpecResidueField tV) bV.x tL).trans
      (congrArg (StackPoints.ofObj bV.x) (Scheme.fromSpecResidueField_apply tV (iV tL)))
  have hξeq : fInv ηV' = StackPoints.ofObj zL tL := by
    apply hfSndinj
    exact (hfSndInv ηV').trans hfSndz.symm
  have hSm : IsRepresentableWith (HoldsViaSome @Smooth) tProd := by
    refine ⟨_hEt.1, _hEt.2.1, fun T t => ?_⟩
    obtain ⟨R, π, hπ⟩ := _hEt.2.2 T t
    exact ⟨R, π, @AlgebraicGeometry.Etale.instSmooth _ _ _ hπ⟩
  have hsurjFP : Function.Surjective (fun s : U0 =>
      dmFiniteTypeProperStacks.pointOfScheme
        (twoFibreProductStack ν.left birationalOpenMap.left) U0 tProd s) := by
    exact smoothAtlas_pointOfScheme_surjective (twoFibreProductStack ν.left birationalOpenMap.left) ⟨U0, (tProd : StackInGroupoids.Hom (schemeStack U0) (twoFibreProductStack ν.left birationalOpenMap.left)), hSm, _hSurj⟩
  obtain ⟨u, hu⟩ := hsurjFP (fInv ηV')
  dsimp only at hu
  have hfstpt : dmFiniteTypeProperStacks.pointOfScheme S.X U0 (tProd.vcomp fstH) u = ηS :=
    (hfFstcompat U0 tProd u).symm.trans (by rw [hu, hξeq, hfFstz])
  have hsndpt : dmFiniteTypeProperStacks.pointOfScheme birationalOpen.X U0
      (tProd.vcomp sndH) u = ηV' :=
    (hfSndcompat U0 tProd u).symm.trans ((congrArg fSnd hu).trans (hfSndInv ηV'))
  refine ⟨u, ?_, ?_⟩
  · exact hfstpt.symm ▸ hηSgen
  · exact hsndpt.symm ▸ hηV'gen

private lemma atlas_isReduced_isLocallyNoetherian {B : Scheme.{u}} [B.IsSeparated]
    [CompactSpace B] [IsLocallyNoetherian B]
    (X : StackOver B) (W : IntegralClosedSubstack X)
    (birationalOpen : StackOver B)
    (birationalOpenMap : StackOver.Hom birationalOpen (W.W.toStackOver X))
    (birationalOpenImmersion : dmStackOpenImmersion (W.W.toStackOver X) birationalOpen birationalOpenMap)
    {U0 : Scheme.{u}}
    (t0 : StackInGroupoids.Hom (schemeStack U0) birationalOpen.X)
    (_ht0et : IsRepresentableWith (HoldsViaSome @Etale) t0)
    (_ht0surj : IsRepresentableWith (HoldsViaSome @Surjective) t0) :
    AlgebraicGeometry.IsReduced U0 ∧ IsLocallyNoetherian U0 := by
  classical
  obtain ⟨-, -, -, -, -, -, hjrep⟩ := birationalOpenImmersion
  have hjet : IsRepresentableWith (HoldsViaSome @Etale) birationalOpenMap.left := by
    obtain ⟨hSource, hTarget, hReps⟩ := (representableOpenImmersion_iff birationalOpenMap.left).mp hjrep
    refine ⟨hSource, hTarget, fun T p => ?_⟩
    obtain ⟨R, U, e, hUopen⟩ := hReps T p
    refine ⟨R, ⟨⟨U, e.inv, EtaleAtlas.of_isIso _⟩, ?_⟩⟩
    haveI := hUopen
    infer_instance
  set q0 : StackInGroupoids.Hom (schemeStack U0) W.W.toStack :=
    t0.vcomp birationalOpenMap.left with hq0def
  have hqet : IsRepresentableWith (HoldsViaSome @Etale) q0 :=
    HodgeAtoms.Stack.compositionRepresentableEtale t0 birationalOpenMap.left _ht0et hjet
  obtain ⟨hDMW, -, hFTW⟩ := HodgeAtoms.Stack.closedSubstack_inherits_stack_properties X W
  obtain ⟨Uover, pOver, -, hLFT, hpEt0, hpSurj0⟩ :=
    exists_affine_etale_atlas (W.W.toStackOver X) hDMW hFTW
  let pAt : StackInGroupoids.Hom (schemeStack Uover.left) W.W.toStack := pOver.left
  have hpEt : IsRepresentableWith (HoldsViaSome @Etale) pAt := hpEt0
  have hpSurj : IsRepresentableWith (HoldsViaSome @Surjective) pAt := hpSurj0
  haveI : AlgebraicGeometry.IsReduced Uover.left := W.etaleAtlases_reduced _ _ hpEt hpSurj
  haveI : IsLocallyNoetherian Uover.left := by
    haveI := hLFT
    exact LocallyOfFiniteType.isLocallyNoetherian Uover.hom
  obtain ⟨Se, hSe⟩ := hpEt.2.2 U0 q0
  obtain ⟨Ss, hSs⟩ := hpSurj.2.2 U0 q0
  obtain ⟨Rq, hRq⟩ := hqet.2.2 Uover.left pAt
  -- Swap the representation `Se` of `pAt ×_W q0` to a representation of `q0 ×_W pAt`.
  let swapst := TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} pAt q0
  let Φ : ∀ b : Scheme.{u}ᵒᵖ,
      Limits.CategoricalPullback (pAt.app (.mk b)).toFunctor
        (q0.app (.mk b)).toFunctor ⥤
      Limits.CategoricalPullback (q0.app (.mk b)).toFunctor
        (pAt.app (.mk b)).toFunctor := fun b => (swapst.app (.mk b)).toFunctor
  haveI : ∀ b, (Φ b).IsEquivalence := fun b =>
    TauCeti.Stack.twoFiberProduct.isEquivalence_swap_app pAt q0 (.mk b)
  have hΦnat : ∀ (b b' : Scheme.{u}ᵒᵖ) (u : b ⟶ b'),
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} pAt q0 u ⋙ Φ b') ≅
        (Φ b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} q0 pAt u) :=
    fun b b' u => NatIso.ofComponents (fun c =>
      ⟨(swapst.naturality u.toLoc).hom.toNatTrans.app c,
       (swapst.naturality u.toLoc).inv.toNatTrans.app c,
       (Cat.Hom.toNatIso (swapst.naturality u.toLoc)).hom_inv_id_app c,
       (Cat.Hom.toNatIso (swapst.naturality u.toLoc)).inv_hom_id_app c⟩)
      (fun φ => (swapst.naturality u.toLoc).hom.toNatTrans.naturality φ)
  let Se' : SpaceRep q0 pAt :=
    { space := Se.space
      isAlgebraicSpace := Se.isAlgebraicSpace
      equiv := fun b => (Se.equiv b) ⋙ Φ b
      isEquivalence := fun b => by have := Se.isEquivalence b; infer_instance
      naturality := fun {b b'} u =>
        (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (Se.naturality u) (Φ b') ≪≫
        Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft (Se.equiv b) (hΦnat b b' u) ≪≫
        (Functor.associator _ _ _).symm }
  have hSe'toBase : Se'.toBase = Se.toSource := by
    ext b x
    have h1 : (Se'.toBase.app b) x =
        Pseudofunctor.ofPresheaf.objEquiv b
          (((Se.equiv b).obj (show ULift.{u + 1} (Discrete (Se.space.obj b)) from ⟨⟨x⟩⟩)).fst) := by
      rw [HodgeAtoms.Stack.SpaceRep.toBase_app, HodgeAtoms.Stack.SpaceRep.objOf_eq]
      rfl
    have h2 : (Se.toSource.app b) x =
        Pseudofunctor.ofPresheaf.objEquiv b
          (((Se.equiv b).obj (show ULift.{u + 1} (Discrete (Se.space.obj b)) from ⟨⟨x⟩⟩)).fst) :=
      HodgeAtoms.Stack.SpaceRep.toSource_app Se b x
    exact h1.trans h2.symm
  obtain ⟨eR, heR⟩ := HodgeAtoms.Stack.space_representation_iso_over_base Rq Se'
  obtain ⟨πR, hπR⟩ := (holdsViaSome_iff_exists Rq.toBase).mp hRq
  let π' : EtalePresentation Se.space :=
    ⟨πR.U, πR.a ≫ eR.hom, πR.isEtaleAtlas.comp_iso eR⟩
  have hπ' : Etale (yoneda.preimage (π'.a ≫ Se.toSource)) := by
    have heq : π'.a ≫ Se.toSource = πR.a ≫ Rq.toBase := by
      show (πR.a ≫ eR.hom) ≫ Se.toSource = πR.a ≫ Rq.toBase
      rw [← hSe'toBase, Category.assoc, heR]
    rw [heq]; exact hπR
  obtain ⟨eS, heS⟩ := HodgeAtoms.Stack.space_representation_iso_over_base Se Ss
  obtain ⟨πS, hπS⟩ := (holdsViaSome_iff_exists Ss.toBase).mp hSs
  have hSeSurj : HoldsViaSome @Surjective Se.toBase := by
    refine (holdsViaSome_iff_exists Se.toBase).mpr
      ⟨⟨πS.U, πS.a ≫ eS.inv, πS.isEtaleAtlas.comp_iso eS.symm⟩, ?_⟩
    have heq : (πS.a ≫ eS.inv) ≫ Se.toBase = πS.a ≫ Ss.toBase := by
      rw [Category.assoc]
      have hinv : eS.inv ≫ Se.toBase = Ss.toBase := by
        rw [← heS, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
      rw [hinv]
    show Surjective (yoneda.preimage ((πS.a ≫ eS.inv) ≫ Se.toBase))
    rw [heq]; exact hπS
  obtain ⟨σe, hσe⟩ := (holdsViaSome_iff_exists Se.toBase).mp hSe
  have hHe := (holdsViaSome_iff_holdsViaEvery (Or.inr (Or.inl rfl)) Se.isAlgebraicSpace
    Se.toBase).mp hSeSurj
  have hσeSurj : Surjective (yoneda.preimage (σe.a ≫ Se.toBase)) :=
    (holdsViaEvery_iff_forall Se.toBase).mp hHe σe
  let w0 : σe.U ⟶ U0 := yoneda.preimage (σe.a ≫ Se.toBase)
  let wAt : π'.U ⟶ Uover.left := yoneda.preimage (π'.a ≫ Se.toSource)
  haveI : Etale w0 := hσe
  haveI : Surjective w0 := hσeSurj
  haveI : Etale wAt := hπ'
  -- Common refinement of the two presentations `σe` and `π'`.
  let hr := σe.isEtaleAtlas.relativelyRepresentable
  let hr' := π'.isEtaleAtlas.relativelyRepresentable
  let Θ : Scheme.{u} := hr.pullback π'.a
  let Θ' : Scheme.{u} := hr'.pullback σe.a
  let p1 : Θ ⟶ σe.U := hr.fst' π'.a
  let p2 : Θ ⟶ π'.U := hr.snd π'.a
  let q1 : Θ' ⟶ π'.U := hr'.fst' σe.a
  let q2 : Θ' ⟶ σe.U := hr'.snd σe.a
  have hp2Et : Etale p2 := σe.isEtaleAtlas.etale_snd π'.a
  have hq2Et : Etale q2 := π'.isEtaleAtlas.etale_snd σe.a
  have hq2Surj : Surjective q2 := π'.isEtaleAtlas.surjective_snd σe.a
  have hΘpb : IsPullback (yoneda.map p1) (yoneda.map p2) σe.a π'.a := hr.isPullback' π'.a
  have hΘ'pb : IsPullback (yoneda.map q1) (yoneda.map q2) π'.a σe.a := hr'.isPullback' σe.a
  let iΘ : Θ' ⟶ Θ := yoneda.preimage (hΘpb.lift (yoneda.map q2) (yoneda.map q1) hΘ'pb.w.symm)
  let jΘ : Θ ⟶ Θ' := yoneda.preimage (hΘ'pb.lift (yoneda.map p2) (yoneda.map p1) hΘpb.w.symm)
  have hiΘ1 : iΘ ≫ p1 = q2 := by
    apply yoneda.map_injective
    rw [yoneda.map_comp, yoneda.map_preimage, hΘpb.lift_fst]
  have hiΘ2 : iΘ ≫ p2 = q1 := by
    apply yoneda.map_injective
    rw [yoneda.map_comp, yoneda.map_preimage, hΘpb.lift_snd]
  have hjΘ1 : jΘ ≫ q1 = p2 := by
    apply yoneda.map_injective
    rw [yoneda.map_comp, yoneda.map_preimage, hΘ'pb.lift_fst]
  have hjΘ2 : jΘ ≫ q2 = p1 := by
    apply yoneda.map_injective
    rw [yoneda.map_comp, yoneda.map_preimage, hΘ'pb.lift_snd]
  have hcompι : iΘ ≫ jΘ = 𝟙 Θ' := by
    apply yoneda.map_injective
    apply hΘ'pb.hom_ext <;>
      simp only [← yoneda.map_comp, Category.assoc, hiΘ1, hiΘ2, hjΘ1, hjΘ2, yoneda.map_id,
        Category.id_comp]
  have hcompj : jΘ ≫ iΘ = 𝟙 Θ := by
    apply yoneda.map_injective
    apply hΘpb.hom_ext <;>
      simp only [← yoneda.map_comp, Category.assoc, hiΘ1, hiΘ2, hjΘ1, hjΘ2, yoneda.map_id,
        Category.id_comp]
  haveI : IsIso jΘ := ⟨⟨iΘ, hcompj, hcompι⟩⟩
  have hp1eq : p1 = jΘ ≫ q2 := hjΘ2.symm
  haveI : Etale p1 := by
    rw [hp1eq]
    haveI : Etale jΘ := inferInstance
    haveI : Etale q2 := hq2Et
    infer_instance
  haveI : Surjective p1 := by
    rw [hp1eq]
    haveI : Surjective jΘ := inferInstance
    haveI : Surjective q2 := hq2Surj
    infer_instance
  haveI : Etale p2 := hp2Et
  haveI : Etale (p1 ≫ w0) := inferInstance
  haveI : Surjective (p1 ≫ w0) := inferInstance
  haveI : Etale (p2 ≫ wAt) := inferInstance
  haveI : AlgebraicGeometry.IsReduced Θ := Stacks.AlgebraicGeometry.isReduced_of_etale (p2 ≫ wAt)
  haveI : IsLocallyNoetherian Θ := by
    haveI : LocallyOfFiniteType Uover.hom := hLFT
    haveI : LocallyOfFiniteType (p2 ≫ wAt) :=
      Stacks.AlgebraicGeometry.Space.locallyOfFiniteType_of_etale _
    haveI : LocallyOfFiniteType ((p2 ≫ wAt) ≫ Uover.hom) :=
      AlgebraicGeometry.locallyOfFiniteType_comp _ _
    exact LocallyOfFiniteType.isLocallyNoetherian ((p2 ≫ wAt) ≫ Uover.hom)
  refine ⟨Stacks.AlgebraicGeometry.isReduced_of_flat_of_surjective (p1 ≫ w0), ?_⟩
  haveI : ∀ i : Unit, Etale ((fun _ : Unit => p1 ≫ w0) i) := fun _ => inferInstance
  haveI : ∀ i : Unit, IsLocallyNoetherian ((fun _ : Unit => Θ) i) := fun _ => inferInstance
  refine Stacks.AlgebraicGeometry.isLocallyNoetherian_of_etale_jointlySurjective
    (fun _ : Unit => p1 ≫ w0) (fun y => ?_)
  obtain ⟨x, hx⟩ := (inferInstance : Surjective (p1 ≫ w0)).surj y
  exact ⟨Unit.unit, ⟨x, hx⟩⟩

private lemma exists_integralOpen_generic_specializes (P : Scheme.{u})
    [IsLocallyNoetherian P] [AlgebraicGeometry.IsReduced P] (x : P) :
    ∃ (Ω : P.Opens) (η : P) (hη : η ∈ Ω), AlgebraicGeometry.IsIntegral Ω.toScheme ∧
      IsGenericPoint (⟨η, hη⟩ : Ω.toScheme) Set.univ ∧ η ⤳ x := by
  classical
  obtain ⟨V0, hV0aff, hxV0, -⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp P.isBasis_affineOpens)
    (show x ∈ (⊤ : P.Opens) from trivial)
  haveI : IsAffine (Scheme.Opens.toScheme V0) := hV0aff
  haveI : AlgebraicGeometry.IsNoetherian (Scheme.Opens.toScheme V0) :=
    Stacks.AlgebraicGeometry.isNoetherian_of_isAffine_of_isLocallyNoetherian _
  haveI : AlgebraicGeometry.IsReduced (Scheme.Opens.toScheme V0) := inferInstance
  obtain ⟨Z, hZcomp, hxZ⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible
    (closure ({⟨x, hxV0⟩} : Set (Scheme.Opens.toScheme V0))) (isIrreducible_iff_closure.mpr isIrreducible_singleton)
  have hZirr : IsIrreducible Z := hZcomp.1
  have hxQZ : (⟨x, hxV0⟩ : (Scheme.Opens.toScheme V0)) ∈ Z :=
    hxZ (subset_closure (Set.mem_singleton _))
  have hηQgen : IsGenericPoint hZirr.genericPoint Z :=
    hZirr.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents Z hZcomp)
  have hηQZ : hZirr.genericPoint ∈ Z := by
    have hmem : hZirr.genericPoint ∈ closure {hZirr.genericPoint} :=
      subset_closure (Set.mem_singleton _)
    rwa [hηQgen.def] at hmem
  set ΩQ : (Scheme.Opens.toScheme V0).Opens := (Scheme.Opens.toScheme V0).irreducibleComponentOpen Z with hΩQdef
  have hΩQsub : ∀ {y : (Scheme.Opens.toScheme V0)}, y ∈ ΩQ → y ∈ Z := by
    intro y hy
    by_contra hyZ
    obtain ⟨Z'', hZ''comp, hyZ''⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible
      (closure ({y} : Set (Scheme.Opens.toScheme V0)))
      (isIrreducible_iff_closure.mpr isIrreducible_singleton)
    have hyZ''mem : y ∈ Z'' := hyZ'' (subset_closure (Set.mem_singleton _))
    have hZ''ne : Z'' ≠ Z := fun h => hyZ (h ▸ hyZ''mem)
    exact hy (Set.mem_sUnion.mpr ⟨Z'', ⟨hZ''comp, by simp [hZ''ne]⟩, hyZ''mem⟩)
  have hηQΩ : hZirr.genericPoint ∈ ΩQ := by
    rw [hΩQdef]
    intro hmem
    obtain ⟨Z', hZ'mem, hηZ'⟩ := Set.mem_sUnion.mp hmem
    obtain ⟨hZ'comp, hZ'ne⟩ := hZ'mem
    have hZ'closed : IsClosed Z' := isClosed_of_mem_irreducibleComponents Z' hZ'comp
    have hsub : Z ⊆ Z' := by
      rw [← hηQgen]
      exact closure_minimal (Set.singleton_subset_iff.mpr hηZ') hZ'closed
    have hsub' : Z' ⊆ Z := hZcomp.2 hZ'comp.1 hsub
    exact hZ'ne (Set.mem_singleton_iff.mpr (Set.Subset.antisymm hsub' hsub))
  set ΩP : P.Opens := ⟨(Scheme.Opens.ι V0).base '' (ΩQ : Set (Scheme.Opens.toScheme V0)),
    V0.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ ΩQ.isOpen⟩ with hΩPdef
  have hηPΩ : (Scheme.Opens.ι V0).base hZirr.genericPoint ∈ ΩP :=
    ⟨hZirr.genericPoint, hηQΩ, rfl⟩
  have hsub_closure : ((ΩP : P.Opens) : Set P) ⊆
      closure {(Scheme.Opens.ι V0).base hZirr.genericPoint} := by
    intro y hy
    rw [hΩPdef] at hy
    obtain ⟨yQ, hyQΩ, rfl⟩ := hy
    have h1 : hZirr.genericPoint ⤳ yQ :=
      hηQgen.specializes (hΩQsub hyQΩ)
    exact (h1.map (Scheme.Opens.ι V0).continuous).mem_closure
  refine ⟨ΩP, (Scheme.Opens.ι V0).base hZirr.genericPoint, hηPΩ, ?_, ?_, ?_⟩
  · have hirr : IsIrreducible ((ΩP : P.Opens) : Set P) := by
      apply isIrreducible_iff_closure.mp
      have heq : closure ((ΩP : P.Opens) : Set P) =
          closure {(Scheme.Opens.ι V0).base hZirr.genericPoint} := by
        apply Set.Subset.antisymm
        · exact (closure_mono hsub_closure).trans (le_of_eq closure_closure)
        · exact closure_mono (Set.singleton_subset_iff.mpr hηPΩ)
      rw [heq]
      exact isIrreducible_singleton.closure
    haveI : IrreducibleSpace ΩP.toScheme :=
      isIrreducible_iff_irreducibleSpace.mp hirr
    haveI : AlgebraicGeometry.IsReduced ΩP.toScheme :=
      AlgebraicGeometry.isReduced_of_isOpenImmersion ΩP.ι
    exact AlgebraicGeometry.isIntegral_of_irreducibleSpace_of_isReduced _
  · show closure {(⟨(Scheme.Opens.ι V0).base hZirr.genericPoint, hηPΩ⟩ : ΩP.toScheme)} =
      Set.univ
    rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
    simp only [Set.image_singleton]
    exact Set.eq_univ_of_forall fun y => hsub_closure y.2
  · have h1 : hZirr.genericPoint ⤳ (⟨x, hxV0⟩ : (Scheme.Opens.toScheme V0)) :=
      hηQgen.specializes hxQZ
    exact h1.map (Scheme.Opens.ι V0).continuous


private lemma exists_commonOpen_coarseFactor {U : Scheme.{u}} [AlgebraicGeometry.IsReduced U]
    [IsLocallyNoetherian U] {MW MS : SchemePresheaf.{u}}
    {AW AS : Scheme.{u}}
    (cW : yoneda.obj U ⟶ MW) (jW : yoneda.obj AW ⟶ MW)
    (hjW : (@IsOpenImmersion).presheaf jW)
    (cS : yoneda.obj U ⟶ MS) (jS : yoneda.obj AS ⟶ MS)
    (hjS : (@IsOpenImmersion).presheaf jS)
    (u : U)
    (huW : Points.map cW (schemePoint U u) ∈ Set.range (Points.map jW))
    (huS : Points.map cS (schemePoint U u) ∈ Set.range (Points.map jS)) :
    ∃ (P : Scheme.{u}) (ι : P ⟶ U) (g : P ⟶ AW) (i : P ⟶ AS) (p : P),
      IsOpenImmersion ι ∧ ι p = u ∧ AlgebraicGeometry.IsReduced P ∧ IsLocallyNoetherian P ∧
        yoneda.map ι ≫ cW = yoneda.map g ≫ jW ∧
        yoneda.map ι ≫ cS = yoneda.map i ≫ jS := by
  classical
  haveI : IsOpenImmersion (hjW.rep.snd cW) := hjW.property_snd cW
  haveI : IsOpenImmersion (hjS.rep.snd cS) := hjS.property_snd cS
  have hWeq : yoneda.map (hjW.rep.snd cW) ≫ cW = yoneda.map (hjW.rep.fst' cW) ≫ jW := by
    simpa [hjW.rep.map_fst'] using (hjW.rep.w cW).symm
  have hSeq : yoneda.map (hjS.rep.snd cS) ≫ cS = yoneda.map (hjS.rep.fst' cS) ≫ jS := by
    simpa [hjS.rep.map_fst'] using (hjS.rep.w cS).symm
  obtain ⟨pW, hpW⟩ : ∃ pW, hjW.rep.snd cW pW = u := by
    have hu : u ∈ (fun y => Points.map cW (schemePoint U y)) ⁻¹'
        Set.range (Points.map jW) := huW
    rw [chartPreimage_eq_sndRange jW hjW.rep cW] at hu
    exact hu
  obtain ⟨pS, hpS⟩ : ∃ pS, hjS.rep.snd cS pS = u := by
    have hu : u ∈ (fun y => Points.map cS (schemePoint U y)) ⁻¹'
        Set.range (Points.map jS) := huS
    rw [chartPreimage_eq_sndRange jS hjS.rep cS] at hu
    exact hu
  obtain ⟨p, hp1, hp2⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := hjW.rep.snd cW) (g := hjS.rep.snd cS) pW pS (hpW.trans hpS.symm)
  haveI : IsOpenImmersion (Limits.pullback.fst (hjW.rep.snd cW) (hjS.rep.snd cS) ≫
      hjW.rep.snd cW) := by infer_instance
  refine ⟨Limits.pullback (hjW.rep.snd cW) (hjS.rep.snd cS),
    Limits.pullback.fst _ _ ≫ hjW.rep.snd cW,
    Limits.pullback.fst _ _ ≫ hjW.rep.fst' cW,
    Limits.pullback.snd _ _ ≫ hjS.rep.fst' cS, p, inferInstance, ?_,
    AlgebraicGeometry.isReduced_of_isOpenImmersion
      (Limits.pullback.fst _ _ ≫ hjW.rep.snd cW),
    AlgebraicGeometry.isLocallyNoetherian_of_isOpenImmersion
      (Limits.pullback.fst _ _ ≫ hjW.rep.snd cW), ?_, ?_⟩
  · rw [Scheme.Hom.comp_apply, hp1, hpW]
  · rw [yoneda.map_comp, yoneda.map_comp, Category.assoc, hWeq, ← Category.assoc]
  · calc yoneda.map (Limits.pullback.fst _ _ ≫ hjW.rep.snd cW) ≫ cS
        = yoneda.map (Limits.pullback.snd _ _ ≫ hjS.rep.snd cS) ≫ cS := by
          rw [Limits.pullback.condition]
      _ = yoneda.map (Limits.pullback.snd _ _) ≫ (yoneda.map (hjS.rep.snd cS) ≫ cS) := by
          rw [yoneda.map_comp, Category.assoc]
      _ = yoneda.map (Limits.pullback.snd _ _) ≫ (yoneda.map (hjS.rep.fst' cS) ≫ jS) := by
          rw [hSeq]
      _ = yoneda.map (Limits.pullback.snd _ _ ≫ hjS.rep.fst' cS) ≫ jS := by
          rw [← Category.assoc, ← yoneda.map_comp]

private lemma exists_factorThroughWhole_etale {B : Scheme.{u}} (S : StackOver B)
    (sourceWhole : IntegralClosedSubstack S)
    (hwhole : sourceWhole.W.objects.prop = ⊤)
    {U : Scheme.{u}} (φ : StackInGroupoids.Hom (schemeStack U) S.X)
    (hφet : IsRepresentableWith (HoldsViaSome @Etale) φ) :
    ∃ φ' : StackInGroupoids.Hom (schemeStack U) sourceWhole.W.toStack,
      IsRepresentableWith (HoldsViaSome @Etale) φ' ∧
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (φ'.vcomp (ClosedSubstack.inclusionOver S sourceWhole.W).left) φ) := by
  classical
  haveI : ∀ b : Scheme.{u}ᵒᵖ,
      ((ClosedSubstack.inclusionOver S sourceWhole.W).left.app ⟨b⟩).toFunctor.IsEquivalence :=
    fun b => ObjectProperty.isEquivalence_ι
      (P := sourceWhole.W.objects.prop ⟨b⟩) (congrArg (fun Q => Q ⟨b⟩) hwhole)
  let E := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence
    (ClosedSubstack.inclusionOver S sourceWhole.W).left
  let Einv : StackInGroupoids.Hom S.X sourceWhole.W.toStack := E.inv
  have hcounit : Pseudofunctor.StrongTrans.Modification
      (Einv.vcomp (ClosedSubstack.inclusionOver S sourceWhole.W).left)
      (𝟙 S.X.toSchPseudofunctor) := E.counit.hom.as
  have hEinv : Einv.IsFiberwiseEquiv := by
    rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
    intro T
    rw [Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_inv_app]
    exact ((ClosedSubstack.inclusionOver S sourceWhole.W).left.app
      (.mk (op T))).toFunctor.asEquivalence.symm.isEquivalence_functor
  refine ⟨φ.vcomp Einv, ?_, ⟨(Pseudofunctor.StrongTrans.associator φ Einv
      (ClosedSubstack.inclusionOver S sourceWhole.W).left).hom.as.vcomp
    ((Pseudofunctor.StrongTrans.whiskerLeft φ (⟨hcounit⟩)).as.vcomp
      (Pseudofunctor.StrongTrans.rightUnitor φ).hom.as)⟩⟩
  exact HodgeAtoms.Stack.compositionRepresentableEtale φ Einv hφet
    (IsRepresentableWith.of_fiberwiseEquiv Einv hEinv (HoldsViaSome @Etale)
      (fun S => ⟨⟨S, 𝟙 (yoneda.obj S), EtaleAtlas.of_isIso _⟩, by
        simpa using (inferInstance : AlgebraicGeometry.Etale (𝟙 S))⟩))

private lemma isRepresentableWith_etale_of_representableOpenImmersion
    {Y Z : StackInGroupoids.{u}} (φ : StackInGroupoids.Hom Y Z)
    (hφ : representableOpenImmersion Z.toSchPseudofunctor Y.toSchPseudofunctor φ) :
    IsRepresentableWith (HoldsViaSome @Etale) φ := by
  obtain ⟨hSource, hTarget, hReps⟩ := (representableOpenImmersion_iff φ).mp hφ
  refine ⟨hSource, hTarget, fun T p => ?_⟩
  obtain ⟨R, U, e, hUopen⟩ := hReps T p
  refine ⟨R, ⟨⟨U, e.inv, EtaleAtlas.of_isIso _⟩, ?_⟩⟩
  haveI := hUopen
  infer_instance

private lemma isDominant_coarse_comp {T P U AW : Scheme.{u}} [AlgebraicGeometry.IsIntegral T] [AlgebraicGeometry.IsIntegral AW]
    {MW : SchemePresheaf.{u}}
    (a0 : T ⟶ P) (ι0 : P ⟶ U) (g0 : P ⟶ AW)
    (jW : yoneda.obj AW ⟶ MW) (hjW : (@IsOpenImmersion).presheaf jW)
    (cW : yoneda.obj U ⟶ MW)
    (hDWeq : yoneda.map ι0 ≫ cW = yoneda.map g0 ≫ jW)
    (hgen : IsGenericPoint (Points.map cW (schemePoint U (ι0 (a0 (genericPoint T))))) Set.univ) :
    IsDominant (a0 ≫ g0) := by
  classical
  have hschemePoint_inj : ∀ (Y : Scheme.{u}), Function.Injective (schemePoint Y) := by
    intro Y a b hab
    rw [HodgeAtoms.Stack.schemePoint_eq, HodgeAtoms.Stack.schemePoint_eq] at hab
    obtain ⟨L, hL, i, j, hij⟩ := points_mk_eq_iff.mp hab
    obtain ⟨l⟩ := (isSpecOfField_subsingleton hL).2
    have hij' : i ≫ Y.fromSpecResidueField a = j ≫ Y.fromSpecResidueField b := hij
    calc a = Y.fromSpecResidueField a (i l) := (Scheme.fromSpecResidueField_apply a (i l)).symm
      _ = Y.fromSpecResidueField b (j l) := by
        rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hij']
      _ = b := Scheme.fromSpecResidueField_apply b (j l)
  have hmono : ∀ {MW : SchemePresheaf.{u}} {AW : Scheme.{u}} (jW : yoneda.obj AW ⟶ MW)
      (hjW : (@IsOpenImmersion).presheaf jW) {L : Scheme.{u}} (A B : L ⟶ AW),
      yoneda.map A ≫ jW = yoneda.map B ≫ jW → A = B := by
    intro MW AW jW hjW L A B hAB
    have hdiag : hjW.rep.fst' jW = hjW.rep.snd jW := by
      have hsnd_open : IsOpenImmersion (hjW.rep.snd jW) := hjW.property_snd jW
      let d : AW ⟶ hjW.rep.pullback jW := hjW.rep.lift' (𝟙 AW) (𝟙 AW) rfl
      have hd1 : d ≫ hjW.rep.fst' jW = 𝟙 AW := hjW.rep.lift'_fst (𝟙 AW) (𝟙 AW) rfl
      have hd2 : d ≫ hjW.rep.snd jW = 𝟙 AW := hjW.rep.lift'_snd (𝟙 AW) (𝟙 AW) rfl
      have hsurj : Function.Surjective (hjW.rep.snd jW).base := by
        intro y
        refine ⟨d.base y, ?_⟩
        have h := congrArg (fun f : AW ⟶ AW => f.base y) hd2
        simpa using h
      haveI : Epi (hjW.rep.snd jW).base := (TopCat.epi_iff_surjective _).mpr hsurj
      haveI : IsIso (hjW.rep.snd jW) := hsnd_open.isIso _
      have hdsnd : hjW.rep.snd jW ≫ d = 𝟙 _ := by
        apply (cancel_mono (hjW.rep.snd jW)).mp
        calc hjW.rep.snd jW ≫ d ≫ hjW.rep.snd jW
            = hjW.rep.snd jW ≫ (d ≫ hjW.rep.snd jW) := (Category.assoc _ _ _).symm
          _ = hjW.rep.snd jW := by rw [hd2, Category.comp_id]
          _ = 𝟙 _ ≫ hjW.rep.snd jW := (Category.id_comp _).symm
      calc hjW.rep.fst' jW = (hjW.rep.snd jW ≫ d) ≫ hjW.rep.fst' jW := by
            rw [hdsnd, Category.id_comp]
        _ = hjW.rep.snd jW ≫ (d ≫ hjW.rep.fst' jW) := Category.assoc _ _ _
        _ = hjW.rep.snd jW := by rw [hd1, Category.comp_id]
    have h1 : hjW.rep.lift' A B hAB ≫ hjW.rep.fst' jW = A := hjW.rep.lift'_fst A B hAB
    have h2 : hjW.rep.lift' A B hAB ≫ hjW.rep.snd jW = B := hjW.rep.lift'_snd A B hAB
    rw [hdiag] at h1
    rw [h1] at h2
    exact h2
  have hpointsMap_inj : ∀ {MW : SchemePresheaf.{u}} {AW : Scheme.{u}}
      (jW : yoneda.obj AW ⟶ MW) (hjW : (@IsOpenImmersion).presheaf jW),
      Function.Injective (Points.map jW) := by
    intro MW AW jW hjW p q hpq
    obtain ⟨a, rfl⟩ := Points.exists_rep p
    obtain ⟨b, rfl⟩ := Points.exists_rep q
    rw [Points.map_mk, Points.map_mk] at hpq
    obtain ⟨L, hL, i, j, hij⟩ := points_mk_eq_iff.mp hpq
    obtain ⟨l⟩ := (isSpecOfField_subsingleton a.isSpecOfField).2
    obtain ⟨l'⟩ := (isSpecOfField_subsingleton hL).2
    have hnat : MW.map i.op (jW.app (op a.S) a.x) = MW.map j.op (jW.app (op b.S) b.x) := hij
    have hEq : jW.app (op L) (i ≫ a.x) = jW.app (op L) (j ≫ b.x) := by
      calc jW.app (op L) (i ≫ a.x) = MW.map i.op (jW.app (op a.S) a.x) := by
            rw [← jW.naturality_apply i.op a.x]
            rfl
        _ = MW.map j.op (jW.app (op b.S) b.x) := hnat
        _ = jW.app (op L) (j ≫ b.x) := by
            rw [← jW.naturality_apply j.op b.x]
            rfl
    have hAB : yoneda.map (i ≫ a.x) ≫ jW = yoneda.map (j ≫ b.x) ≫ jW := by
      apply yonedaEquiv.injective
      rw [yonedaEquiv_comp, yonedaEquiv_comp, yonedaEquiv_yoneda_map, yonedaEquiv_yoneda_map]
      exact hEq
    obtain ⟨f, hf⟩ : ∃ f : a.S ⟶ AW, f = a.x := ⟨a.x, rfl⟩
    obtain ⟨g, hg⟩ : ∃ g : b.S ⟶ AW, g = b.x := ⟨b.x, rfl⟩
    have hlab : f (i l') = g (j l') := by
      have hAB' : yoneda.map (i ≫ f) ≫ jW = yoneda.map (j ≫ g) ≫ jW := by
        rw [hf, hg]
        exact hAB
      have h := hmono jW hjW (i ≫ f) (j ≫ g) hAB'
      have hl : (i ≫ f) l' = (j ≫ g) l' := by rw [h]
      rwa [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at hl
    have hp_eq : (Points.mk a : Points (yoneda.obj AW)) = schemePoint AW (f (i l')) := by
      rw [hf, ← schemePoint_map (a.x : a.S ⟶ AW) (i l')]
      simp only [schemePoint_eq, Points.map_mk]
      exact Points.sound ⟨Spec (a.S.residueField (i l')),
        ⟨a.S.residueField (i l'), Field.toIsField _, ⟨Iso.refl _⟩⟩,
        a.S.fromSpecResidueField (i l'), 𝟙 _, by
          change a.S.fromSpecResidueField (i l') ≫ a.x = a.S.fromSpecResidueField (i l') ≫ a.x
          rfl⟩
    have hq_eq : (Points.mk b : Points (yoneda.obj AW)) = schemePoint AW (g (j l')) := by
      rw [hg, ← schemePoint_map (b.x : b.S ⟶ AW) (j l')]
      simp only [schemePoint_eq, Points.map_mk]
      exact Points.sound ⟨Spec (b.S.residueField (j l')),
        ⟨b.S.residueField (j l'), Field.toIsField _, ⟨Iso.refl _⟩⟩,
        b.S.fromSpecResidueField (j l'), 𝟙 _, by
          change b.S.fromSpecResidueField (j l') ≫ b.x = b.S.fromSpecResidueField (j l') ≫ b.x
          rfl⟩
    rw [hp_eq, hq_eq, hlab]
  have hmap_open : ∀ {MW : SchemePresheaf.{u}} {AW : Scheme.{u}}
      (jW : yoneda.obj AW ⟶ MW) (hjW : (@IsOpenImmersion).presheaf jW),
      IsOpenMap (fun a : AW => Points.map jW (schemePoint AW a)) := by
    intro MW AW jW hjW V hVopen
    have hιmem : (@IsOpenImmersion).presheaf
        (yoneda.map (Scheme.Opens.ι (⟨V, hVopen⟩ : AW.Opens))) :=
      MorphismProperty.relative_map
        (inferInstance : IsOpenImmersion (Scheme.Opens.ι (⟨V, hVopen⟩ : AW.Opens)))
    have hjW' : (@IsOpenImmersion).presheaf
        (yoneda.map (Scheme.Opens.ι (⟨V, hVopen⟩ : AW.Opens)) ≫ jW) :=
      MorphismProperty.comp_mem _ _ _ hιmem hjW
    have hrange : Set.range (Points.map
        (yoneda.map (Scheme.Opens.ι (⟨V, hVopen⟩ : AW.Opens)) ≫ jW)) =
        (fun a : AW => Points.map jW (schemePoint AW a)) '' V := by
      ext z
      constructor
      · rintro ⟨p, rfl⟩
        obtain ⟨b, rfl⟩ := Points.exists_rep p
        obtain ⟨l⟩ := (isSpecOfField_subsingleton b.isSpecOfField).2
        obtain ⟨f, hf⟩ : ∃ f : b.S ⟶ Scheme.Opens.toScheme (⟨V, hVopen⟩ : AW.Opens),
            f = b.x := ⟨b.x, rfl⟩
        have hp_eq : (Points.mk b : Points
              (yoneda.obj (Scheme.Opens.toScheme (⟨V, hVopen⟩ : AW.Opens)))) =
            schemePoint _ (f l) := by
          rw [hf, ← schemePoint_map (b.x : b.S ⟶ Scheme.Opens.toScheme (⟨V, hVopen⟩ : AW.Opens)) l]
          simp only [schemePoint_eq, Points.map_mk]
          exact Points.sound ⟨Spec (b.S.residueField l),
            ⟨b.S.residueField l, Field.toIsField _, ⟨Iso.refl _⟩⟩,
            b.S.fromSpecResidueField l, 𝟙 _, by
              change b.S.fromSpecResidueField l ≫ b.x = b.S.fromSpecResidueField l ≫ b.x
              rfl⟩
        refine ⟨Scheme.Opens.ι (⟨V, hVopen⟩ : AW.Opens) (f l), (f l).2, ?_⟩
        rw [pointsMap_comp, hp_eq, schemePoint_map]
      · rintro ⟨a, haV, rfl⟩
        refine ⟨schemePoint _ ⟨a, haV⟩, ?_⟩
        show Points.map (yoneda.map (Scheme.Opens.ι (⟨V, hVopen⟩ : AW.Opens)) ≫ jW)
            (schemePoint _ ⟨a, haV⟩) = Points.map jW (schemePoint AW a)
        have hsp : Points.map (yoneda.map (Scheme.Opens.ι (⟨V, hVopen⟩ : AW.Opens)))
            (schemePoint (Scheme.Opens.toScheme (⟨V, hVopen⟩ : AW.Opens)) ⟨a, haV⟩) =
            schemePoint AW (Scheme.Opens.ι (⟨V, hVopen⟩ : AW.Opens) ⟨a, haV⟩) :=
          schemePoint_map _ _
        rw [pointsMap_comp, hsp, Scheme.Opens.ι_apply]
    rw [← hrange]
    exact presheafOpen_range_isOpen _ hjW'
  have hmap_inj : ∀ {MW : SchemePresheaf.{u}} {AW : Scheme.{u}}
      (jW : yoneda.obj AW ⟶ MW) (hjW : (@IsOpenImmersion).presheaf jW),
      Function.Injective (fun a : AW => Points.map jW (schemePoint AW a)) :=
    fun jW hjW => (hpointsMap_inj jW hjW).comp (hschemePoint_inj _)
  rw [isDominant_iff_genericPoint_eq]
  apply ((genericPoint_spec AW).eq ?_).symm
  show closure {((a0 ≫ g0) (genericPoint T))} = Set.univ
  apply Set.eq_univ_of_univ_subset
  intro a _
  have hspec : ((a0 ≫ g0) (genericPoint T)) ⤳ a := by
    rw [specializes_iff_forall_open]
    intro V hVopen haV
    have hpt_eq : (fun a : AW => Points.map jW (schemePoint AW a)) ((a0 ≫ g0) (genericPoint T)) =
        Points.map cW (schemePoint U (ι0 (a0 (genericPoint T)))) := by
      show Points.map jW (schemePoint AW ((a0 ≫ g0) (genericPoint T))) =
        Points.map cW (schemePoint U (ι0 (a0 (genericPoint T))))
      rw [← schemePoint_map (a0 ≫ g0) (genericPoint T), ← pointsMap_comp]
      have hpres : yoneda.map (a0 ≫ g0) ≫ jW = yoneda.map (a0 ≫ ι0) ≫ cW := by
        rw [yoneda.map_comp, Category.assoc, ← hDWeq, ← Category.assoc, yoneda.map_comp]
      rw [hpres, pointsMap_comp, schemePoint_map, Scheme.Hom.comp_apply]
    have hmem : Points.map cW (schemePoint U (ι0 (a0 (genericPoint T)))) ∈
        (fun a : AW => Points.map jW (schemePoint AW a)) '' V :=
      (hgen.specializes (Set.mem_univ _)).mem_open (hmap_open jW hjW V hVopen) ⟨a, haV, rfl⟩
    obtain ⟨a', ha'V, ha'eq⟩ := hmem
    have hEq : a' = (a0 ≫ g0) (genericPoint T) := hmap_inj jW hjW (ha'eq.trans hpt_eq.symm)
    exact hEq ▸ ha'V
  exact hspec.mem_closure

private lemma modification_coarse_comp {T U AW : Scheme.{u}}
    {Y : StackInGroupoids.{u}} {M : AlgSpace.{u}}
    (a : T ⟶ U) (η : StackInGroupoids.Hom (schemeStack U) Y)
    (π : StackInGroupoids.Hom Y (ofAlgSpace M))
    (cW : yoneda.obj U ⟶ M.obj)
    (hcW : (η.vcomp π) = HodgeAtoms.Stack.ofPresheafHom cW)
    (g : T ⟶ AW) (jW : yoneda.obj AW ⟶ M.obj)
    (hpresheafW : yoneda.map a ≫ cW = yoneda.map g ≫ jW) :
    Nonempty (Pseudofunctor.StrongTrans.Modification
      (((schemeStackMap a).vcomp η).vcomp π)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map g ≫ jW))) := by
  have hΓ : Pseudofunctor.StrongTrans.Modification (η.vcomp π)
      (HodgeAtoms.Stack.ofPresheafHom cW) := by
    rw [hcW]
    exact Pseudofunctor.StrongTrans.Modification.id _
  have hΔ : Pseudofunctor.StrongTrans.Modification
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map a ≫ cW))
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map g ≫ jW)) := by
    rw [hpresheafW]
    exact Pseudofunctor.StrongTrans.Modification.id _
  exact ⟨(Pseudofunctor.StrongTrans.associator (schemeStackMap a) η π).hom.as.vcomp
    ((Pseudofunctor.StrongTrans.whiskerLeft (schemeStackMap a) (⟨hΓ⟩)).as.vcomp
    ((Pseudofunctor.ofPresheafMapComp (yoneda.map a) cW).inv.as.vcomp hΔ))⟩

private lemma generic_pointsMap_coarse {B : Scheme.{u}} [IsLocallyNoetherian B]
    {Y : StackOver B} {M : AlgSpace.{u}}
    (hDM : IsDeligneMumford Y.X) (hSep : dmFiniteTypeProperStacks.IsSeparatedStack Y)
    (hFT : dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    {π : StackInGroupoids.Hom Y.X (ofAlgSpace M)}
    (hCoarse : coarseModuliSpaceDMStack Y hDM hSep hFT M π)
    {U : Scheme.{u}} (η : StackInGroupoids.Hom (schemeStack U) Y.X)
    (cW : yoneda.obj U ⟶ M.obj) (hcW : (η.vcomp π) = HodgeAtoms.Stack.ofPresheafHom cW)
    {x : U} (hx : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology Y.X)
      (dmFiniteTypeProperStacks.pointOfScheme Y.X U η x) Set.univ) :
    IsGenericPoint (Points.map cW (schemePoint U x)) Set.univ := by
  classical
  obtain ⟨e, he⟩ := coarseMap_pointsHomeomorph_overBase Y hDM hSep hFT M π hCoarse
  obtain ⟨eM, heM⟩ := points_space_agreement_homeomorph M
  have hgen_map_homeomorph : ∀ {α β : Type (u + 1)} [TopologicalSpace α] [TopologicalSpace β]
      (e : α ≃ₜ β) {ξ : α}, IsGenericPoint ξ Set.univ → IsGenericPoint (e ξ) Set.univ := by
    intro α β _ _ e ξ hξ
    show closure {e ξ} = Set.univ
    rw [← Set.image_singleton, ← e.image_closure, hξ.def, Set.image_univ]
    exact Set.range_eq_univ.mpr (EquivLike.surjective e)
  have hpt : eM (Points.map cW (schemePoint U x)) =
      e (dmFiniteTypeProperStacks.pointOfScheme Y.X U η x) := by
    have hLHS : eM (Points.map cW (schemePoint U x)) =
        (Quot.mk _ ⟨Spec (U.residueField x),
          ⟨U.residueField x, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          (show ULift.{u + 1} (Discrete (M.obj.obj (op (Spec (U.residueField x))))) from
            ⟨⟨cW.app (op (Spec (U.residueField x))) (U.fromSpecResidueField x)⟩⟩)⟩ :
          StackPoints (ofAlgSpace M)) := by
      rw [HodgeAtoms.Stack.schemePoint_eq, Points.map_mk]
      exact heM _
    have hRHS : e (dmFiniteTypeProperStacks.pointOfScheme Y.X U η x) =
        (Quot.mk _ ⟨Spec (U.residueField x),
          ⟨U.residueField x, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          ((π.app (.mk (op (Spec (U.residueField x))))).toFunctor.obj
            ((Y.X.toSchPseudofunctor.map (U.fromSpecResidueField x).op.toLoc).toFunctor.obj
              ((η.app (.mk (op U))).toFunctor.obj ⟨⟨𝟙 U⟩⟩)))⟩ :
          StackPoints (ofAlgSpace M)) := by
      rw [HodgeAtoms.Stack.dmFiniteTypeProperStacks_pointOfScheme,
        StackPoints.ofScheme_eq_ofObj, StackPoints.ofObj_eq_quot_mk]
      exact he ⟨Spec (U.residueField x), ⟨U.residueField x, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        (Y.X.toSchPseudofunctor.map (U.fromSpecResidueField x).op.toLoc).toFunctor.obj
          ((η.app (.mk (op U))).toFunctor.obj ⟨⟨𝟙 U⟩⟩)⟩
    rw [hLHS, hRHS]
    have helem : cW.app (op (Spec (U.residueField x))) (U.fromSpecResidueField x) =
        (((π.app (.mk (op (Spec (U.residueField x))))).toFunctor.obj
          ((Y.X.toSchPseudofunctor.map (U.fromSpecResidueField x).op.toLoc).toFunctor.obj
            ((η.app (.mk (op U))).toFunctor.obj ⟨⟨𝟙 U⟩⟩)))).down.as := by
      have hcW' : cW = homOfStrongTrans (η.vcomp π) := by
        ext s y
        exact (congrArg (fun θ => (homOfStrongTrans θ).app s y) hcW).symm
      have hobj : ((schemeStack U).toSchPseudofunctor.map
          (U.fromSpecResidueField x).op.toLoc).toFunctor.obj ⟨⟨𝟙 U⟩⟩ =
          (⟨⟨U.fromSpecResidueField x ≫ 𝟙 U⟩⟩ :
            ULift (Discrete (Spec (U.residueField x) ⟶ U))) := rfl
      have hnat := (η.naturality (U.fromSpecResidueField x).op.toLoc).hom.toNatTrans.app ⟨⟨𝟙 U⟩⟩
      have hnat' : (((η).app (.mk (op (Spec (U.residueField x))))).toFunctor.obj
            ⟨⟨U.fromSpecResidueField x⟩⟩) ⟶
          ((Y.X.toSchPseudofunctor.map (U.fromSpecResidueField x).op.toLoc).toFunctor.obj
            ((η.app (.mk (op U))).toFunctor.obj ⟨⟨𝟙 U⟩⟩)) :=
        (eqToIso (congrArg (((η).app (.mk (op (Spec (U.residueField x))))).toFunctor.obj)
          (congrArg (fun v => (⟨⟨v⟩⟩ : ULift (Discrete (Spec (U.residueField x) ⟶ U))))
            (Category.comp_id (U.fromSpecResidueField x)).symm))).hom ≫ hnat
      have h2 := Pseudofunctor.ofPresheaf.eq_of_hom
        ((((π).app (.mk (op (Spec (U.residueField x))))).toFunctor.map hnat'))
      rw [hcW']
      exact h2
    refine Quot.sound ⟨Spec (U.residueField x),
      ⟨U.residueField x, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
    exact (Cat.Hom.toNatIso ((ofAlgSpace M).toSchPseudofunctor.mapId
        (.mk (op (Spec (U.residueField x)))))).app _ ≪≫
      eqToIso (ULift.ext (Discrete.ext helem)) ≪≫
      (Cat.Hom.toNatIso ((ofAlgSpace M).toSchPseudofunctor.mapId
        (.mk (op (Spec (U.residueField x)))))).symm.app _
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points Y.X) :=
    dmFiniteTypeProperStacks.pointsTopology Y.X
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points (ofAlgSpace M)) :=
    dmFiniteTypeProperStacks.pointsTopology (ofAlgSpace M)
  have h2 := hgen_map_homeomorph e hx
  have h2' : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology (ofAlgSpace M))
      (eM (Points.map cW (schemePoint U x))) Set.univ :=
    hpt.symm ▸ h2
  have h3 := hgen_map_homeomorph eM.symm h2'
  rwa [Homeomorph.symm_apply_apply] at h3

private lemma generic_pointOfScheme_of_inclusion {B : Scheme.{u}} (S : StackOver B)
    (sourceWhole : IntegralClosedSubstack S) {U : Scheme.{u}}
    (φS0 : StackInGroupoids.Hom (schemeStack U) sourceWhole.W.toStack)
    (φ : StackInGroupoids.Hom (schemeStack U) S.X)
    (hmod : Nonempty (Pseudofunctor.StrongTrans.Modification
      (φS0.vcomp (ClosedSubstack.inclusionOver S sourceWhole.W).left) φ))
    {x : U} (hx : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology S.X)
      (dmFiniteTypeProperStacks.pointOfScheme S.X U φ x) Set.univ) :
    @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology sourceWhole.W.toStack)
      (dmFiniteTypeProperStacks.pointOfScheme sourceWhole.W.toStack U φS0 x) Set.univ := by
  classical
  obtain ⟨ιS, hιSemb, hιS⟩ := sourceWhole.W.exists_isClosedEmbedding_points
  have hpt_eq : dmFiniteTypeProperStacks.pointOfScheme S.X U
        (φS0.vcomp (ClosedSubstack.inclusionOver S sourceWhole.W).left) x =
      dmFiniteTypeProperStacks.pointOfScheme S.X U φ x := by
    rw [HodgeAtoms.Stack.dmFiniteTypeProperStacks_pointOfScheme,
      HodgeAtoms.Stack.dmFiniteTypeProperStacks_pointOfScheme,
      StackPoints.ofScheme_eq_ofObj, StackPoints.ofScheme_eq_ofObj]
    exact stackPoints_ofObj_iso
      (asIso ((((Classical.choice hmod).app (.mk (op U))).toNatTrans.app ⟨⟨𝟙 U⟩⟩))) x
  have hιS_scheme : ιS (dmFiniteTypeProperStacks.pointOfScheme sourceWhole.W.toStack U φS0 x) =
      dmFiniteTypeProperStacks.pointOfScheme S.X U
        (φS0.vcomp (ClosedSubstack.inclusionOver S sourceWhole.W).left) x := by
    have h1 := hιS ⟨Spec (U.residueField x), ⟨U.residueField x, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      (sourceWhole.W.toStack.toSchPseudofunctor.map (U.fromSpecResidueField x).op.toLoc).toFunctor.obj
        ((φS0.app (.mk (op U))).toFunctor.obj ⟨⟨𝟙 U⟩⟩)⟩
    have hpt : dmFiniteTypeProperStacks.pointOfScheme sourceWhole.W.toStack U φS0 x =
        (Quot.mk _ ⟨Spec (U.residueField x), ⟨U.residueField x, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          (sourceWhole.W.toStack.toSchPseudofunctor.map (U.fromSpecResidueField x).op.toLoc).toFunctor.obj
            ((φS0.app (.mk (op U))).toFunctor.obj ⟨⟨𝟙 U⟩⟩)⟩ :
          dmFiniteTypeProperStacks.points sourceWhole.W.toStack) := by
      rw [HodgeAtoms.Stack.dmFiniteTypeProperStacks_pointOfScheme, StackPoints.ofScheme_eq_ofObj,
        StackPoints.ofObj_eq_quot_mk]
    rw [hpt, h1]
    refine Quot.sound ⟨Spec (U.residueField x), ⟨U.residueField x, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      𝟙 _, 𝟙 _, ⟨?_⟩⟩
    exact (Cat.Hom.toNatIso (S.X.toSchPseudofunctor.mapId
        (.mk (op (Spec (U.residueField x)))))).app _ ≪≫
      (Cat.Hom.toNatIso ((ClosedSubstack.inclusionOver S sourceWhole.W).left.naturality
        (U.fromSpecResidueField x).op.toLoc)).app _ ≪≫
      (Cat.Hom.toNatIso (S.X.toSchPseudofunctor.mapId
        (.mk (op (Spec (U.residueField x)))))).symm.app _
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points sourceWhole.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology sourceWhole.W.toStack
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points S.X) :=
    dmFiniteTypeProperStacks.pointsTopology S.X
  show closure {dmFiniteTypeProperStacks.pointOfScheme sourceWhole.W.toStack U φS0 x} = Set.univ
  rw [hιSemb.isEmbedding.closure_eq_preimage_closure_image, Set.image_singleton,
    hιS_scheme, hpt_eq]
  have hx3 : closure {dmFiniteTypeProperStacks.pointOfScheme S.X U φ x} = Set.univ := hx.def
  rw [hx3, Set.preimage_univ]
private lemma modification_comp_of_counit {U : Scheme.{u}} {Y Z : StackInGroupoids.{u}}
    (t0 : StackInGroupoids.Hom (schemeStack U) Y) (Einv : StackInGroupoids.Hom Y Z)
    (snd : StackInGroupoids.Hom Z Y)
    (h : Pseudofunctor.StrongTrans.Modification (Einv.vcomp snd) (𝟙 Y.toSchPseudofunctor)) :
    Nonempty (Pseudofunctor.StrongTrans.Modification ((t0.vcomp Einv).vcomp snd) t0) :=
  ⟨(Pseudofunctor.StrongTrans.associator t0 Einv snd).hom.as.vcomp
    ((Pseudofunctor.StrongTrans.whiskerLeft t0 (⟨h⟩)).as.vcomp
      (Pseudofunctor.StrongTrans.rightUnitor t0).hom.as)⟩

private lemma modification_whisker_comp {T U : Scheme.{u}} {Y Z : StackInGroupoids.{u}}
    (a : T ⟶ U) (η : StackInGroupoids.Hom (schemeStack U) Y)
    (π : StackInGroupoids.Hom Y Z) (θ : StackInGroupoids.Hom (schemeStack U) Z)
    (h : Nonempty (Pseudofunctor.StrongTrans.Modification (η.vcomp π) θ)) :
    Nonempty (Pseudofunctor.StrongTrans.Modification
      ((schemeStackMap a).vcomp (η.vcomp π)) ((schemeStackMap a).vcomp θ)) :=
  ⟨(Pseudofunctor.StrongTrans.whiskerLeft (schemeStackMap a)
    (⟨Classical.choice h⟩)).as⟩

private lemma modification_assoc_whisker {T U : Scheme.{u}} {Y Z : StackInGroupoids.{u}}
    (a : T ⟶ U) (η : StackInGroupoids.Hom (schemeStack U) Y)
    (π : StackInGroupoids.Hom Y Z) (θ : StackInGroupoids.Hom (schemeStack U) Z)
    (h : Nonempty (Pseudofunctor.StrongTrans.Modification (η.vcomp π) θ)) :
    Nonempty (Pseudofunctor.StrongTrans.Modification
      (((schemeStackMap a).vcomp η).vcomp π) ((schemeStackMap a).vcomp θ)) :=
  ⟨(Pseudofunctor.StrongTrans.associator (schemeStackMap a) η π).hom.as.vcomp
    (Pseudofunctor.StrongTrans.whiskerLeft (schemeStackMap a)
      (⟨Classical.choice h⟩)).as⟩

private lemma modification_assoc_whisker_assoc {T U : Scheme.{u}}
    {Y Z W : StackInGroupoids.{u}}
    (a : T ⟶ U) (η : StackInGroupoids.Hom (schemeStack U) Y)
    (π₁ : StackInGroupoids.Hom Y Z) (π₂ : StackInGroupoids.Hom Z W)
    (θ : StackInGroupoids.Hom (schemeStack T) W)
    (h : Nonempty (Pseudofunctor.StrongTrans.Modification
      (((schemeStackMap a).vcomp (η.vcomp π₁)).vcomp π₂) θ)) :
    Nonempty (Pseudofunctor.StrongTrans.Modification
      (((schemeStackMap a).vcomp η).vcomp (π₁.vcomp π₂)) θ) :=
  ⟨(Pseudofunctor.StrongTrans.associator (schemeStackMap a) η (π₁.vcomp π₂)).hom.as.vcomp
    ((Pseudofunctor.StrongTrans.whiskerLeft (schemeStackMap a)
      (⟨(Pseudofunctor.StrongTrans.associator η π₁ π₂).inv.as⟩)).as.vcomp
    ((Pseudofunctor.StrongTrans.associator (schemeStackMap a) (η.vcomp π₁) π₂).inv.as.vcomp
      (Classical.choice h)))⟩

private lemma exists_common_chart_rest {B : Scheme.{u}} [B.IsSeparated]
    [CompactSpace B] [IsLocallyNoetherian B]
    (X : StackOver B) (W : IntegralClosedSubstack X) (S : StackOver B)
    (sourceWhole : IntegralClosedSubstack S)
    (ν : StackOver.Hom S (W.W.toStackOver X)) (birationalOpen : StackOver B)
    (birationalOpenMap : StackOver.Hom birationalOpen (W.W.toStackOver X))
    {U0 : Scheme.{u}} [AlgebraicGeometry.IsReduced U0] [IsLocallyNoetherian U0]
    (t0 : StackInGroupoids.Hom (schemeStack U0) birationalOpen.X)
    (tProd : (schemeStack U0).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} ν.left birationalOpenMap.left))
    (φS0 : StackInGroupoids.Hom (schemeStack U0) sourceWhole.W.toStack)
    (ht0et : IsRepresentableWith (HoldsViaSome @Etale) t0)
    (hφS0et : IsRepresentableWith (HoldsViaSome @Etale) φS0)
    (hm_snd : Nonempty (Pseudofunctor.StrongTrans.Modification
      (tProd.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ν.left birationalOpenMap.left)) t0))
    (hφS0mod : Nonempty (Pseudofunctor.StrongTrans.Modification
      (φS0.vcomp (ClosedSubstack.inclusionOver S sourceWhole.W).left)
      (tProd.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ν.left birationalOpenMap.left))))
    {u0 : U0}
    (ht0gen_u0 : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology birationalOpen.X)
      (dmFiniteTypeProperStacks.pointOfScheme birationalOpen.X U0 t0 u0) Set.univ)
    (hφS0gen_of : ∀ x : U0, @IsGenericPoint _
        (dmFiniteTypeProperStacks.pointsTopology S.X)
        (dmFiniteTypeProperStacks.pointOfScheme S.X U0
          (tProd.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ν.left
            birationalOpenMap.left)) x) Set.univ →
        @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology sourceWhole.W.toStack)
          (dmFiniteTypeProperStacks.pointOfScheme sourceWhole.W.toStack U0 φS0 x) Set.univ)
    (cW : yoneda.obj U0 ⟶ (selectedCoarseDenseAffineOpen X W).1.left.obj)
    (hcW : (((t0.vcomp birationalOpenMap.left).vcomp
      (selectedCoarseDenseAffineOpen X W).2.1.left)) = HodgeAtoms.Stack.ofPresheafHom cW)
    (cS : yoneda.obj U0 ⟶ (selectedCoarseDenseAffineOpen S sourceWhole).1.left.obj)
    (hcS : ((φS0.vcomp (selectedCoarseDenseAffineOpen S sourceWhole).2.1.left)) =
      HodgeAtoms.Stack.ofPresheafHom cS)
    (hjW : (@IsOpenImmersion).presheaf (selectedCoarseDenseAffineOpen X W).2.2.2.1)
    (hjS : (@IsOpenImmersion).presheaf (selectedCoarseDenseAffineOpen S sourceWhole).2.2.2.1)
    (hAWne : Nonempty (selectedCoarseDenseAffineOpen X W).2.2.1)
    (hASne : Nonempty (selectedCoarseDenseAffineOpen S sourceWhole).2.2.1)
    (hgen_coarseW : ∀ x : U0, @IsGenericPoint _
        (dmFiniteTypeProperStacks.pointsTopology birationalOpen.X)
        (dmFiniteTypeProperStacks.pointOfScheme birationalOpen.X U0 t0 x) Set.univ →
        IsGenericPoint (Points.map cW (schemePoint U0 x)) Set.univ)
    (hgen_coarseS : ∀ x : U0, @IsGenericPoint _
        (dmFiniteTypeProperStacks.pointsTopology sourceWhole.W.toStack)
        (dmFiniteTypeProperStacks.pointOfScheme sourceWhole.W.toStack U0 φS0 x) Set.univ →
        IsGenericPoint (Points.map cS (schemePoint U0 x)) Set.univ)
    (huW : Points.map cW (schemePoint U0 u0) ∈
      Set.range (Points.map (selectedCoarseDenseAffineOpen X W).2.2.2.1))
    (huS : Points.map cS (schemePoint U0 u0) ∈
      Set.range (Points.map (selectedCoarseDenseAffineOpen S sourceWhole).2.2.2.1))
    (hu0S : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology S.X)
      (dmFiniteTypeProperStacks.pointOfScheme S.X U0
        (tProd.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ν.left
          birationalOpenMap.left)) u0) Set.univ)
    (hφS0gen_u0 : @IsGenericPoint _
        (dmFiniteTypeProperStacks.pointsTopology sourceWhole.W.toStack)
        (dmFiniteTypeProperStacks.pointOfScheme sourceWhole.W.toStack U0 φS0 u0) Set.univ) :
    ∃ (T : Scheme.{u}) (a : T ⟶ U0)
      (i : T ⟶ (selectedCoarseDenseAffineOpen S sourceWhole).2.2.1)
      (g : T ⟶ (selectedCoarseDenseAffineOpen X W).2.2.1)
      (_hT : AlgebraicGeometry.IsIntegral T) (_hiDom : IsDominant i) (_hgDom : IsDominant g)
      (tOpen : StackInGroupoids.Hom (schemeStack T) birationalOpen.X)
      (tS : StackInGroupoids.Hom (schemeStack T) sourceWhole.W.toStack),
        IsRepresentableWith (HoldsViaSome @Etale) tOpen ∧
          IsRepresentableWith (HoldsViaSome @Etale) tS ∧
        Nonempty (Pseudofunctor.StrongTrans.Modification
            ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map a)).vcomp
              (tProd.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ν.left
                birationalOpenMap.left))) tOpen) ∧
        Nonempty (Pseudofunctor.StrongTrans.Modification
            (tS.vcomp (ClosedSubstack.inclusionOver S sourceWhole.W).left)
            ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map a)).vcomp
              (tProd.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ν.left
                birationalOpenMap.left)))) ∧
        Nonempty (Pseudofunctor.StrongTrans.Modification
            (tOpen.vcomp (birationalOpenMap.left.vcomp
              (selectedCoarseDenseAffineOpen X W).2.1.left))
            (HodgeAtoms.Stack.ofPresheafHom
              (yoneda.map g ≫ (selectedCoarseDenseAffineOpen X W).2.2.2.1))) ∧
        Nonempty (Pseudofunctor.StrongTrans.Modification
            (tS.vcomp (selectedCoarseDenseAffineOpen S sourceWhole).2.1.left)
            (HodgeAtoms.Stack.ofPresheafHom
              (yoneda.map i ≫ (selectedCoarseDenseAffineOpen S sourceWhole).2.2.2.1))) := by
  classical
  haveI : AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen X W).2.2.1 :=
    (selectedCoarseDenseAffineOpen_properties X W).2.2
  haveI : AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen S sourceWhole).2.2.1 :=
    (selectedCoarseDenseAffineOpen_properties S sourceWhole).2.2
  have hgen_of_specializes : ∀ {α : Type (u + 1)} [TopologicalSpace α] {ξ η : α},
      IsGenericPoint η Set.univ → ξ ⤳ η → IsGenericPoint ξ Set.univ := by
    intro α _ ξ η hη hspec
    show closure {ξ} = Set.univ
    apply Set.eq_univ_of_univ_subset
    calc Set.univ = closure {η} := hη.def.symm
      _ ⊆ closure (closure {ξ}) :=
        closure_mono (Set.singleton_subset_iff.mpr hspec.mem_closure)
      _ = closure {ξ} := closure_closure
  obtain ⟨P0, ι0, g0, i0, p0, hι0open, hp0, hredP0, hlocP0, hDWeq, hDSeq⟩ :=
    exists_commonOpen_coarseFactor cW (selectedCoarseDenseAffineOpen X W).2.2.2.1 hjW
      cS (selectedCoarseDenseAffineOpen S sourceWhole).2.2.2.1 hjS u0 huW huS
  haveI : AlgebraicGeometry.IsReduced P0 := hredP0
  haveI : IsLocallyNoetherian P0 := hlocP0
  haveI : IsOpenImmersion ι0 := hι0open
  obtain ⟨ΩU, η, hηΩU, hΩUint, hηgenΩU, hηspec⟩ := exists_integralOpen_generic_specializes U0 u0
  have hηrange : η ∈ Set.range ι0.base :=
    hηspec.mem_open (IsOpenImmersion.isOpen_range ι0) ⟨p0, hp0⟩
  obtain ⟨pη, hpη⟩ := hηrange
  obtain ⟨ΩP, η', hη'ΩP, hΩPint, hη'gen, hη'spec⟩ := exists_integralOpen_generic_specializes P0 pη
  haveI : AlgebraicGeometry.IsIntegral ΩP.toScheme := hΩPint
  have hη'specU : (ι0 η') ⤳ u0 := by
    have h1 : (ι0 η') ⤳ η := hpη ▸ hη'spec.map ι0.continuous
    exact h1.trans hηspec
  have ht0gen_η' : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology birationalOpen.X)
      (dmFiniteTypeProperStacks.pointOfScheme birationalOpen.X U0 t0 (ι0 η')) Set.univ := by
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points birationalOpen.X) :=
      dmFiniteTypeProperStacks.pointsTopology birationalOpen.X
    apply hgen_of_specializes ht0gen_u0
    rw [HodgeAtoms.Stack.dmFiniteTypeProperStacks_pointOfScheme,
      HodgeAtoms.Stack.dmFiniteTypeProperStacks_pointOfScheme]
    exact stackPoint_ofScheme_specializes t0 hη'specU
  have hφS0gen_η' : @IsGenericPoint _
      (dmFiniteTypeProperStacks.pointsTopology sourceWhole.W.toStack)
      (dmFiniteTypeProperStacks.pointOfScheme sourceWhole.W.toStack U0 φS0 (ι0 η')) Set.univ := by
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points S.X) :=
      dmFiniteTypeProperStacks.pointsTopology S.X
    apply hφS0gen_of
    apply hgen_of_specializes hu0S
    rw [HodgeAtoms.Stack.dmFiniteTypeProperStacks_pointOfScheme,
      HodgeAtoms.Stack.dmFiniteTypeProperStacks_pointOfScheme]
    exact stackPoint_ofScheme_specializes _ hη'specU
  -- Dominance of the two coarse maps from the integral chart.
  have hgDom : IsDominant (ΩP.ι ≫ g0) := by
    apply isDominant_coarse_comp ΩP.ι ι0 g0 _ hjW cW hDWeq
    rw [(genericPoint_spec ΩP.toScheme).eq hη'gen, Scheme.Opens.ι_apply]
    exact hgen_coarseW (ι0 η') ht0gen_η'
  have hiDom : IsDominant (ΩP.ι ≫ i0) := by
    apply isDominant_coarse_comp ΩP.ι ι0 i0 _ hjS cS hDSeq
    rw [(genericPoint_spec ΩP.toScheme).eq hη'gen, Scheme.Opens.ι_apply]
    exact hgen_coarseS (ι0 η') hφS0gen_η'
  -- The four modifications.
  have hm1 : Nonempty (Pseudofunctor.StrongTrans.Modification
      ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map (ΩP.ι ≫ ι0))).vcomp
        (tProd.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ν.left
          birationalOpenMap.left)))
      ((schemeStackMap (ΩP.ι ≫ ι0)).vcomp t0)) :=
    ⟨(Pseudofunctor.StrongTrans.whiskerLeft
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (ΩP.ι ≫ ι0)))
      (⟨Classical.choice hm_snd⟩)).as⟩
  have hm2 : Nonempty (Pseudofunctor.StrongTrans.Modification
      (((schemeStackMap (ΩP.ι ≫ ι0)).vcomp φS0).vcomp
        (ClosedSubstack.inclusionOver S sourceWhole.W).left)
      ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map (ΩP.ι ≫ ι0))).vcomp
        (tProd.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ν.left
          birationalOpenMap.left)))) :=
    modification_assoc_whisker (ΩP.ι ≫ ι0) φS0 _ _ hφS0mod
  have hpresheafW : yoneda.map (ΩP.ι ≫ ι0) ≫ cW =
      yoneda.map (ΩP.ι ≫ g0) ≫ (selectedCoarseDenseAffineOpen X W).2.2.2.1 := by
    rw [yoneda.map_comp, yoneda.map_comp, Category.assoc, hDWeq, ← Category.assoc]
  have hpresheafS : yoneda.map (ΩP.ι ≫ ι0) ≫ cS =
      yoneda.map (ΩP.ι ≫ i0) ≫ (selectedCoarseDenseAffineOpen S sourceWhole).2.2.2.1 := by
    rw [yoneda.map_comp, yoneda.map_comp, Category.assoc, hDSeq, ← Category.assoc]
  have hm3 : Nonempty (Pseudofunctor.StrongTrans.Modification
      (((schemeStackMap (ΩP.ι ≫ ι0)).vcomp t0).vcomp
        (birationalOpenMap.left.vcomp (selectedCoarseDenseAffineOpen X W).2.1.left))
      (HodgeAtoms.Stack.ofPresheafHom
        (yoneda.map (ΩP.ι ≫ g0) ≫ (selectedCoarseDenseAffineOpen X W).2.2.2.1))) := by
    obtain ⟨hm3'⟩ := modification_coarse_comp (ΩP.ι ≫ ι0) (t0.vcomp birationalOpenMap.left)
      (selectedCoarseDenseAffineOpen X W).2.1.left cW hcW (ΩP.ι ≫ g0) _ hpresheafW
    exact modification_assoc_whisker_assoc (ΩP.ι ≫ ι0) t0 _ _ _ ⟨hm3'⟩
  have hm4 : Nonempty (Pseudofunctor.StrongTrans.Modification
      (((schemeStackMap (ΩP.ι ≫ ι0)).vcomp φS0).vcomp
        (selectedCoarseDenseAffineOpen S sourceWhole).2.1.left)
      (HodgeAtoms.Stack.ofPresheafHom
        (yoneda.map (ΩP.ι ≫ i0) ≫ (selectedCoarseDenseAffineOpen S sourceWhole).2.2.2.1))) :=
    modification_coarse_comp (ΩP.ι ≫ ι0) φS0 (selectedCoarseDenseAffineOpen S sourceWhole).2.1.left
      cS hcS (ΩP.ι ≫ i0) _ hpresheafS
  haveI : IsOpenImmersion (ΩP.ι ≫ ι0) := by infer_instance
  have ha_et : IsRepresentableWith (HoldsViaSome @Etale) (schemeStackMap (ΩP.ι ≫ ι0)) :=
    schemeMap_isRepresentableWith _ (by infer_instance)
  have hEtOpen : IsRepresentableWith (HoldsViaSome @Etale)
      ((schemeStackMap (ΩP.ι ≫ ι0)).vcomp t0) :=
    HodgeAtoms.Stack.compositionRepresentableEtale _ t0 ha_et ht0et
  have hEtS : IsRepresentableWith (HoldsViaSome @Etale)
      ((schemeStackMap (ΩP.ι ≫ ι0)).vcomp φS0) :=
    HodgeAtoms.Stack.compositionRepresentableEtale _ φS0 ha_et hφS0et
  exact ⟨ΩP.toScheme, ΩP.ι ≫ ι0, ΩP.ι ≫ i0, ΩP.ι ≫ g0, hΩPint, hiDom, hgDom,
    (schemeStackMap (ΩP.ι ≫ ι0)).vcomp t0, (schemeStackMap (ΩP.ι ≫ ι0)).vcomp φS0,
    hEtOpen, hEtS, hm1, hm2, hm3, hm4⟩

/-- Common-chart step: an étale atlas of the birational open, transported along the
fibrewise equivalence `S ×_W V ⟶ V`, shrinks to an integral open with dominant maps to
both selected coarse affine opens. -/
private lemma exists_common_chart {B : Scheme.{u}} [B.IsSeparated]
    [CompactSpace B] [IsLocallyNoetherian B]
    (X : StackOver B) (W : IntegralClosedSubstack X)
    (S : StackOver B) (sourceWhole : IntegralClosedSubstack S)
    (source_is_whole : sourceWhole.W.objects.prop = ⊤)
    (ν : StackOver.Hom S (W.W.toStackOver X))
    (birationalOpen : StackOver B)
    (birationalOpenMap : StackOver.Hom birationalOpen (W.W.toStackOver X))
    (birationalOpenImmersion : dmStackOpenImmersion (W.W.toStackOver X) birationalOpen birationalOpenMap)
    (birationalDense :
      (letI : TopologicalSpace (dmFiniteTypeProperStacks.points birationalOpen.X) :=
        dmFiniteTypeProperStacks.pointsTopology birationalOpen.X
      letI : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
        dmFiniteTypeProperStacks.pointsTopology W.W.toStack
      ∃ f : dmFiniteTypeProperStacks.points birationalOpen.X →
          dmFiniteTypeProperStacks.points W.W.toStack,
        Continuous f ∧
          (∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) birationalOpen.X) (s : T),
            f (dmFiniteTypeProperStacks.pointOfScheme birationalOpen.X T t s) =
              dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T
                (t.vcomp birationalOpenMap.left) s) ∧
          DenseRange f))
    (birationalProjectionEquivalence : ∀ b : Scheme.{u}ᵒᵖ,
      ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ν.left birationalOpenMap.left).app ⟨b⟩).toFunctor.IsEquivalence) :
    ∃ (U T : Scheme.{u}) (a : T ⟶ U)
      (i : T ⟶ (selectedCoarseDenseAffineOpen S sourceWhole).2.2.1)
      (g : T ⟶ (selectedCoarseDenseAffineOpen X W).2.2.1)
      (_hT : AlgebraicGeometry.IsIntegral T) (_hiDom : IsDominant i) (_hgDom : IsDominant g)
      (tProd : (schemeStack U).toSchPseudofunctor.StrongTrans
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} ν.left birationalOpenMap.left))
      (_hEt : IsRepresentableWith (HoldsViaSome @Etale) tProd)
      (_hSurj : IsRepresentableWith (HoldsViaSome @Surjective) tProd)
      (tOpen : StackInGroupoids.Hom (schemeStack T) birationalOpen.X)
      (tS : StackInGroupoids.Hom (schemeStack T) sourceWhole.W.toStack),
        IsRepresentableWith (HoldsViaSome @Etale) tOpen ∧
          IsRepresentableWith (HoldsViaSome @Etale) tS ∧
        Nonempty (Pseudofunctor.StrongTrans.Modification
            ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map a)).vcomp
              (tProd.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ν.left birationalOpenMap.left))) tOpen) ∧
        Nonempty (Pseudofunctor.StrongTrans.Modification
            (tS.vcomp (ClosedSubstack.inclusionOver S sourceWhole.W).left)
            ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map a)).vcomp
              (tProd.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ν.left birationalOpenMap.left)))) ∧
        Nonempty (Pseudofunctor.StrongTrans.Modification
            (tOpen.vcomp (birationalOpenMap.left.vcomp
              (selectedCoarseDenseAffineOpen X W).2.1.left))
            (HodgeAtoms.Stack.ofPresheafHom
              (yoneda.map g ≫ (selectedCoarseDenseAffineOpen X W).2.2.2.1))) ∧
        Nonempty (Pseudofunctor.StrongTrans.Modification
            (tS.vcomp (selectedCoarseDenseAffineOpen S sourceWhole).2.1.left)
            (HodgeAtoms.Stack.ofPresheafHom
              (yoneda.map i ≫ (selectedCoarseDenseAffineOpen S sourceWhole).2.2.2.1))) := by
  classical
  haveI : AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen X W).2.2.1 :=
    (selectedCoarseDenseAffineOpen_properties X W).2.2
  haveI : AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen S sourceWhole).2.2.1 :=
    (selectedCoarseDenseAffineOpen_properties S sourceWhole).2.2
  have hImm : dmStackOpenImmersion (W.W.toStackOver X) birationalOpen birationalOpenMap :=
    birationalOpenImmersion
  obtain ⟨-, hDMV, -, -, -, -, hjrep⟩ := birationalOpenImmersion
  obtain ⟨U0, t0, ht0et, ht0surj⟩ := hDMV.exists_etale_atlas
  haveI : ∀ b : Scheme.{u}ᵒᵖ,
      (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ν.left
        birationalOpenMap.left).app ⟨b⟩).toFunctor.IsEquivalence) :=
    fun b => birationalProjectionEquivalence b
  let E := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence
    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ν.left birationalOpenMap.left)
  let Einv : StackInGroupoids.Hom birationalOpen.X
      (twoFibreProductStack ν.left birationalOpenMap.left) := E.inv
  let tProd : (schemeStack U0).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} ν.left birationalOpenMap.left) :=
    t0.vcomp Einv
  have hEinv : Einv.IsFiberwiseEquiv := by
    rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
    intro T
    haveI : ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ν.left
        birationalOpenMap.left).app (.mk (op T))).toFunctor.IsEquivalence :=
      birationalProjectionEquivalence (op T)
    rw [Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_inv_app]
    exact ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ν.left
      birationalOpenMap.left).app (.mk (op T))).toFunctor.asEquivalence.symm.isEquivalence_functor
  have htProdEt : IsRepresentableWith (HoldsViaSome @Etale) tProd := by
    have hrepEinv : IsRepresentableWith (HoldsViaSome @Etale) Einv :=
      IsRepresentableWith.of_fiberwiseEquiv Einv hEinv (HoldsViaSome @Etale)
        (fun S => ⟨⟨S, 𝟙 (yoneda.obj S), EtaleAtlas.of_isIso _⟩, by
          simpa using (inferInstance : AlgebraicGeometry.Etale (𝟙 S))⟩)
    exact HodgeAtoms.Stack.compositionRepresentableEtale t0 Einv ht0et hrepEinv
  have htProdSurj : IsRepresentableWith (HoldsViaSome @Surjective) tProd := by
    have hrepEinv : IsRepresentableWith (HoldsViaSome @Surjective) Einv :=
      IsRepresentableWith.of_fiberwiseEquiv Einv hEinv (HoldsViaSome @Surjective)
        (fun S => ⟨⟨S, 𝟙 (yoneda.obj S), EtaleAtlas.of_isIso _⟩, by
          simpa using (inferInstance : AlgebraicGeometry.Surjective (𝟙 S))⟩)
    exact HodgeAtoms.Stack.compositionRepresentableSurjective t0 Einv ht0et ht0surj hrepEinv

  obtain ⟨u0, hu0S, hu0V⟩ := exists_genericPoint_atlas_twoFiberProduct X W S sourceWhole
    source_is_whole ν birationalOpen birationalOpenMap hImm birationalDense
    birationalProjectionEquivalence tProd htProdEt htProdSurj
  obtain ⟨hredU0, hlocU0⟩ := atlas_isReduced_isLocallyNoetherian X W birationalOpen
    birationalOpenMap hImm t0 ht0et ht0surj
  haveI : AlgebraicGeometry.IsReduced U0 := hredU0
  haveI : IsLocallyNoetherian U0 := hlocU0
  have hpt_eq : ∀ {Y : StackInGroupoids.{u}} {η θ : StackInGroupoids.Hom (schemeStack U0) Y}
      (Γ : Pseudofunctor.StrongTrans.Modification η θ) (x : U0),
      dmFiniteTypeProperStacks.pointOfScheme Y U0 η x =
        dmFiniteTypeProperStacks.pointOfScheme Y U0 θ x := by
    intro Y η θ Γ x
    rw [HodgeAtoms.Stack.dmFiniteTypeProperStacks_pointOfScheme,
      HodgeAtoms.Stack.dmFiniteTypeProperStacks_pointOfScheme,
      StackPoints.ofScheme_eq_ofObj, StackPoints.ofScheme_eq_ofObj]
    exact stackPoints_ofObj_iso
      (asIso (((Γ.app (.mk (op U0))).toNatTrans.app ⟨⟨𝟙 U0⟩⟩))) x
  have hfstRep : representableOpenImmersion S.X.toSchPseudofunctor
      (twoFibreProductStack ν.left birationalOpenMap.left).toSchPseudofunctor
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ν.left birationalOpenMap.left) :=
    representableOpenImmersion_twoFiberProduct_fst ν.left birationalOpenMap.left hjrep
  have hfstEt : IsRepresentableWith (HoldsViaSome @Etale)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ν.left birationalOpenMap.left) :=
    isRepresentableWith_etale_of_representableOpenImmersion _ hfstRep
  have hpSet : IsRepresentableWith (HoldsViaSome @Etale)
      (tProd.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ν.left birationalOpenMap.left)) :=
    HodgeAtoms.Stack.compositionRepresentableEtale tProd _ htProdEt hfstEt
  obtain ⟨φS0, hφS0et, hφS0mod⟩ := exists_factorThroughWhole_etale S sourceWhole
    source_is_whole _ hpSet
  have hm_snd : Nonempty (Pseudofunctor.StrongTrans.Modification
      (tProd.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ν.left birationalOpenMap.left))
      t0) :=
    modification_comp_of_counit t0 Einv _ E.counit.hom.as
  have ht0gen_u0 : @IsGenericPoint _
      (dmFiniteTypeProperStacks.pointsTopology birationalOpen.X)
      (dmFiniteTypeProperStacks.pointOfScheme birationalOpen.X U0 t0 u0) Set.univ :=
    hpt_eq (Classical.choice hm_snd) u0 ▸ hu0V
  have hφS0gen_of : ∀ x : U0, @IsGenericPoint _
      (dmFiniteTypeProperStacks.pointsTopology S.X)
      (dmFiniteTypeProperStacks.pointOfScheme S.X U0
        (tProd.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ν.left
          birationalOpenMap.left)) x) Set.univ →
      @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology sourceWhole.W.toStack)
        (dmFiniteTypeProperStacks.pointOfScheme sourceWhole.W.toStack U0 φS0 x) Set.univ :=
    fun x hx => generic_pointOfScheme_of_inclusion S sourceWhole φS0 _ hφS0mod hx

  have hφS0gen_u0 : @IsGenericPoint _
      (dmFiniteTypeProperStacks.pointsTopology sourceWhole.W.toStack)
      (dmFiniteTypeProperStacks.pointOfScheme sourceWhole.W.toStack U0 φS0 u0) Set.univ :=
    hφS0gen_of u0 hu0S
  -- A point specializing to a generic point is generic.
  have hgen_of_specializes : ∀ {α : Type (u + 1)} [TopologicalSpace α] {ξ η : α},
      IsGenericPoint η Set.univ → ξ ⤳ η → IsGenericPoint ξ Set.univ := by
    intro α _ ξ η hη hspec
    show closure {ξ} = Set.univ
    apply Set.eq_univ_of_univ_subset
    calc Set.univ = closure {η} := hη.def.symm
      _ ⊆ closure (closure {ξ}) :=
        closure_mono (Set.singleton_subset_iff.mpr hspec.mem_closure)
      _ = closure {ξ} := closure_closure
  -- The birational open immersion sends the generic point of `V` to a generic point of `W`.
  obtain ⟨fV, hfVcont, hfVcompat, hfVdense⟩ := birationalDense
  obtain ⟨fJ, hfJcont, hfJcompat⟩ := points_map_continuous birationalOpenMap.left
  have hfJ_eq : fJ = fV := points_map_unique _ hfJcompat hfVcompat
  have hgenW_of : ∀ {x : U0}, @IsGenericPoint _
      (dmFiniteTypeProperStacks.pointsTopology birationalOpen.X)
      (dmFiniteTypeProperStacks.pointOfScheme birationalOpen.X U0 t0 x) Set.univ →
      @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack)
        (dmFiniteTypeProperStacks.pointOfScheme W.W.toStack U0
          (t0.vcomp birationalOpenMap.left) x) Set.univ := by
    intro x hx
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology W.W.toStack
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points (W.W.toStackOver X).X) :=
      dmFiniteTypeProperStacks.pointsTopology (W.W.toStackOver X).X
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points (W.W.toStackOver X).toOver.left) :=
      dmFiniteTypeProperStacks.pointsTopology (W.W.toStackOver X).toOver.left
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points birationalOpen.X) :=
      dmFiniteTypeProperStacks.pointsTopology birationalOpen.X
    rw [isGenericPoint_iff_specializes]
    intro y
    constructor
    · intro _
      exact Set.mem_univ _
    · intro _
      rw [specializes_iff_forall_open]
      intro U hUopen hyU
      have hne : (U ∩ Set.range fJ).Nonempty := by
        have hd : DenseRange fJ := hfJ_eq ▸ hfVdense
        exact hd.inter_open_nonempty U hUopen ⟨y, hyU⟩
      obtain ⟨w, hzU, z, rfl⟩ := hne
      have h1 : dmFiniteTypeProperStacks.pointOfScheme birationalOpen.X U0 t0 x ⤳ z :=
        hx.specializes (Set.mem_univ _)
      have h2 := h1.map hfJcont
      have h2mem : fJ (dmFiniteTypeProperStacks.pointOfScheme birationalOpen.X U0 t0 x) ∈ U :=
        h2.mem_open hUopen hzU
      have heq : dmFiniteTypeProperStacks.pointOfScheme W.W.toStack U0
          (t0.vcomp birationalOpenMap.left) x =
          fJ (dmFiniteTypeProperStacks.pointOfScheme birationalOpen.X U0 t0 x) :=
        (hfJcompat U0 t0 x).symm
      exact heq ▸ h2mem
  -- Coarse data for `W`.
  have hDMW := (selectedCoarseDenseAffineOpen X W).2.2.2.2.1
  have hSepW := (selectedCoarseDenseAffineOpen X W).2.2.2.2.2.1
  have hFTW := (selectedCoarseDenseAffineOpen X W).2.2.2.2.2.2.1
  have hCoarseW := (selectedCoarseDenseAffineOpen X W).2.2.2.2.2.2.2.1
  obtain ⟨hAWaff, hAWne, hAWint, hjW, hdjW⟩ :
      IsAffine (selectedCoarseDenseAffineOpen X W).2.2.1 ∧
        Nonempty (selectedCoarseDenseAffineOpen X W).2.2.1 ∧
        AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen X W).2.2.1 ∧
        (@IsOpenImmersion).presheaf (selectedCoarseDenseAffineOpen X W).2.2.2.1 ∧
        DenseRange (Points.map (selectedCoarseDenseAffineOpen X W).2.2.2.1) :=
    ⟨(selectedCoarseDenseAffineOpen X W).2.2.2.2.2.2.2.2.1.1,
      (selectedCoarseDenseAffineOpen X W).2.2.2.2.2.2.2.2.1.2.1,
      (selectedCoarseDenseAffineOpen X W).2.2.2.2.2.2.2.2.1.2.2,
      (selectedCoarseDenseAffineOpen X W).2.2.2.2.2.2.2.2.2.1,
      (selectedCoarseDenseAffineOpen X W).2.2.2.2.2.2.2.2.2.2⟩
  obtain ⟨cW, hcW⟩ := Pseudofunctor.exists_eq_ofPresheafMap
    (((t0.vcomp birationalOpenMap.left).vcomp (selectedCoarseDenseAffineOpen X W).2.1.left))
  have hgen_coarseW : ∀ x : U0, @IsGenericPoint _
      (dmFiniteTypeProperStacks.pointsTopology birationalOpen.X)
      (dmFiniteTypeProperStacks.pointOfScheme birationalOpen.X U0 t0 x) Set.univ →
      IsGenericPoint (Points.map cW (schemePoint U0 x)) Set.univ :=
    fun x hx => generic_pointsMap_coarse hDMW hSepW hFTW hCoarseW
      (t0.vcomp birationalOpenMap.left) cW hcW (hgenW_of hx)
  have huW : Points.map cW (schemePoint U0 u0) ∈
      Set.range (Points.map (selectedCoarseDenseAffineOpen X W).2.2.2.1) := by
    obtain ⟨aW0⟩ := hAWne
    exact ((hgen_coarseW u0 ht0gen_u0).specializes (Set.mem_univ _)).mem_open
      (presheafOpen_range_isOpen _ hjW) ⟨schemePoint _ aW0, rfl⟩
  -- Coarse data for `sourceWhole`.
  have hDMS := (selectedCoarseDenseAffineOpen S sourceWhole).2.2.2.2.1
  have hSepS := (selectedCoarseDenseAffineOpen S sourceWhole).2.2.2.2.2.1
  have hFTS := (selectedCoarseDenseAffineOpen S sourceWhole).2.2.2.2.2.2.1
  have hCoarseS := (selectedCoarseDenseAffineOpen S sourceWhole).2.2.2.2.2.2.2.1
  obtain ⟨hASaff, hASne, hASint, hjS, hdjS⟩ :
      IsAffine (selectedCoarseDenseAffineOpen S sourceWhole).2.2.1 ∧
        Nonempty (selectedCoarseDenseAffineOpen S sourceWhole).2.2.1 ∧
        AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen S sourceWhole).2.2.1 ∧
        (@IsOpenImmersion).presheaf (selectedCoarseDenseAffineOpen S sourceWhole).2.2.2.1 ∧
        DenseRange (Points.map (selectedCoarseDenseAffineOpen S sourceWhole).2.2.2.1) :=
    ⟨(selectedCoarseDenseAffineOpen S sourceWhole).2.2.2.2.2.2.2.2.1.1,
      (selectedCoarseDenseAffineOpen S sourceWhole).2.2.2.2.2.2.2.2.1.2.1,
      (selectedCoarseDenseAffineOpen S sourceWhole).2.2.2.2.2.2.2.2.1.2.2,
      (selectedCoarseDenseAffineOpen S sourceWhole).2.2.2.2.2.2.2.2.2.1,
      (selectedCoarseDenseAffineOpen S sourceWhole).2.2.2.2.2.2.2.2.2.2⟩
  obtain ⟨cS, hcS⟩ := Pseudofunctor.exists_eq_ofPresheafMap
    ((φS0.vcomp (selectedCoarseDenseAffineOpen S sourceWhole).2.1.left))
  have hgen_coarseS : ∀ x : U0, @IsGenericPoint _
      (dmFiniteTypeProperStacks.pointsTopology sourceWhole.W.toStack)
      (dmFiniteTypeProperStacks.pointOfScheme sourceWhole.W.toStack U0 φS0 x) Set.univ →
      IsGenericPoint (Points.map cS (schemePoint U0 x)) Set.univ :=
    fun x hx => generic_pointsMap_coarse hDMS hSepS hFTS hCoarseS φS0 cS hcS hx
  have huS : Points.map cS (schemePoint U0 u0) ∈
      Set.range (Points.map (selectedCoarseDenseAffineOpen S sourceWhole).2.2.2.1) := by
    obtain ⟨aS0⟩ := hASne
    exact ((hgen_coarseS u0 hφS0gen_u0).specializes (Set.mem_univ _)).mem_open
      (presheafOpen_range_isOpen _ hjS) ⟨schemePoint _ aS0, rfl⟩
  -- The common coarse open in `U0`, and its integral component chart.
  obtain ⟨T, a, i, g, hT, hiDom, hgDom, tOpen, tS, hEtOpen, hEtS, hm1, hm2, hm3, hm4⟩ :=
    exists_common_chart_rest X W S sourceWhole ν birationalOpen birationalOpenMap t0 tProd φS0
      ht0et hφS0et
      hm_snd hφS0mod ht0gen_u0 hφS0gen_of cW hcW cS hcS hjW hjS hAWne hASne
      hgen_coarseW hgen_coarseS huW huS hu0S hφS0gen_u0
  exact ⟨U0, T, a, i, g, hT, hiDom, hgDom, tProd, htProdEt, htProdSurj, tOpen, tS, hEtOpen,
  hEtS, hm1, hm2, hm3, hm4⟩


private lemma exists_fieldIso_aux1 {B : Scheme.{u}} [B.IsSeparated]
    [CompactSpace B] [IsLocallyNoetherian B]
    (X : StackOver B) (W : IntegralClosedSubstack X)
    (S : StackOver B) (sourceWhole : IntegralClosedSubstack S)
    (source_is_whole : sourceWhole.W.objects.prop = ⊤)
    (ν : StackOver.Hom S (W.W.toStackOver X))
    (birationalOpen : StackOver B)
    (birationalOpenMap : StackOver.Hom birationalOpen (W.W.toStackOver X))
    (birationalOpenImmersion : dmStackOpenImmersion (W.W.toStackOver X) birationalOpen birationalOpenMap)
    (birationalDense :
      (letI : TopologicalSpace (dmFiniteTypeProperStacks.points birationalOpen.X) :=
        dmFiniteTypeProperStacks.pointsTopology birationalOpen.X
      letI : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
        dmFiniteTypeProperStacks.pointsTopology W.W.toStack
      ∃ f : dmFiniteTypeProperStacks.points birationalOpen.X →
          dmFiniteTypeProperStacks.points W.W.toStack,
        Continuous f ∧
          (∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) birationalOpen.X) (s : T),
            f (dmFiniteTypeProperStacks.pointOfScheme birationalOpen.X T t s) =
              dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T
                (t.vcomp birationalOpenMap.left) s) ∧
          DenseRange f))
    (birationalProjectionEquivalence : ∀ b : Scheme.{u}ᵒᵖ,
      ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ν.left birationalOpenMap.left).app ⟨b⟩).toFunctor.IsEquivalence)
    [AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen X W).2.2.1]
    [AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen S sourceWhole).2.2.1]
    (U T : Scheme.{u}) (a : T ⟶ U)
    (i : T ⟶ (selectedCoarseDenseAffineOpen S sourceWhole).2.2.1)
    (g : T ⟶ (selectedCoarseDenseAffineOpen X W).2.2.1)
    (_hT : AlgebraicGeometry.IsIntegral T) (_hiDom : IsDominant i) (_hgDom : IsDominant g)
    (tProd : (schemeStack U).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} ν.left birationalOpenMap.left))
    (_hEt : IsRepresentableWith (HoldsViaSome @Etale) tProd)
    (_hSurj : IsRepresentableWith (HoldsViaSome @Surjective) tProd)
    (tOpen : StackInGroupoids.Hom (schemeStack T) birationalOpen.X)
    (tS : StackInGroupoids.Hom (schemeStack T) sourceWhole.W.toStack)
    (_hEtOpen : IsRepresentableWith (HoldsViaSome @Etale) tOpen)
    (_hEtS : IsRepresentableWith (HoldsViaSome @Etale) tS)
    (_hm1 : Nonempty (Pseudofunctor.StrongTrans.Modification
        ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map a)).vcomp
          (tProd.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ν.left birationalOpenMap.left))) tOpen))
    (_hm2 : Nonempty (Pseudofunctor.StrongTrans.Modification
        (tS.vcomp (ClosedSubstack.inclusionOver S sourceWhole.W).left)
        ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map a)).vcomp
          (tProd.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ν.left birationalOpenMap.left)))))
    (_hm3 : Nonempty (Pseudofunctor.StrongTrans.Modification
        (tOpen.vcomp (birationalOpenMap.left.vcomp
          (selectedCoarseDenseAffineOpen X W).2.1.left))
        (HodgeAtoms.Stack.ofPresheafHom
          (yoneda.map g ≫ (selectedCoarseDenseAffineOpen X W).2.2.2.1))))
    (_hm4 : Nonempty (Pseudofunctor.StrongTrans.Modification
        (tS.vcomp (selectedCoarseDenseAffineOpen S sourceWhole).2.1.left)
        (HodgeAtoms.Stack.ofPresheafHom
          (yoneda.map i ≫ (selectedCoarseDenseAffineOpen S sourceWhole).2.2.2.1))))
    [∀ a : LocallyDiscrete Scheme.{u}ᵒᵖ,
      (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ν.left birationalOpenMap.left).app a).toFunctor.IsEquivalence)]
 :
    ∃ (ηT : T)
      (xV0 : birationalOpen.X.toSchPseudofunctor.obj (.mk (op T)))
      (xS0 : sourceWhole.W.toStack.toSchPseudofunctor.obj (.mk (op T)))
      (xFP0 : (twoFibreProductStack ν.left birationalOpenMap.left).toSchPseudofunctor.obj (.mk (op T)))
      (cFP : StackInGroupoids.Hom (schemeStack T) (twoFibreProductStack ν.left birationalOpenMap.left))
      (ξV : StackPoints birationalOpen.X)
      (ξW : StackPoints W.W.toStack)
      (ξSW : StackPoints sourceWhole.W.toStack)
      (ξFP : StackPoints (twoFibreProductStack ν.left birationalOpenMap.left))
      (ξX : StackPoints X.X)
      (ξS : StackPoints S.X)
      (fJ : StackPoints birationalOpen.X → StackPoints W.W.toStack)
      (hfJcompat : ∀ (T' : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T') birationalOpen.X) (s : T'),
            fJ (dmFiniteTypeProperStacks.pointOfScheme birationalOpen.X T' t s) =
              dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T' (t.vcomp birationalOpenMap.left) s)
      (hfJobj : ∀ (T' : Scheme.{u}) (x : birationalOpen.X.toSchPseudofunctor.obj (.mk (op T'))) (t : T'),
            fJ (StackPoints.ofObj x t) =
              StackPoints.ofObj ((birationalOpenMap.left.app (.mk (op T'))).toFunctor.obj x) t)
      (fFst : StackPoints (twoFibreProductStack ν.left birationalOpenMap.left) → StackPoints S.X)
      (hfFstcompat : ∀ (T' : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T') (twoFibreProductStack ν.left birationalOpenMap.left)) (s : T'),
            fFst (dmFiniteTypeProperStacks.pointOfScheme (twoFibreProductStack ν.left birationalOpenMap.left) T' t s) =
              dmFiniteTypeProperStacks.pointOfScheme S.X T' (t.vcomp (show StackInGroupoids.Hom (twoFibreProductStack ν.left birationalOpenMap.left) S.X from TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ν.left birationalOpenMap.left)) s)
      (hfFstobj : ∀ (T' : Scheme.{u}) (x : (twoFibreProductStack ν.left birationalOpenMap.left).toSchPseudofunctor.obj (.mk (op T'))) (t : T'),
            fFst (StackPoints.ofObj x t) =
              StackPoints.ofObj (((show StackInGroupoids.Hom (twoFibreProductStack ν.left birationalOpenMap.left) S.X from TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ν.left birationalOpenMap.left).app (.mk (op T'))).toFunctor.obj x) t)
      (fSnd : StackPoints (twoFibreProductStack ν.left birationalOpenMap.left) → StackPoints birationalOpen.X)
      (hfSndcompat : ∀ (T' : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T') (twoFibreProductStack ν.left birationalOpenMap.left)) (s : T'),
            fSnd (dmFiniteTypeProperStacks.pointOfScheme (twoFibreProductStack ν.left birationalOpenMap.left) T' t s) =
              dmFiniteTypeProperStacks.pointOfScheme birationalOpen.X T' (t.vcomp (show StackInGroupoids.Hom (twoFibreProductStack ν.left birationalOpenMap.left) birationalOpen.X from TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ν.left birationalOpenMap.left)) s)
      (hfSndobj : ∀ (T' : Scheme.{u}) (x : (twoFibreProductStack ν.left birationalOpenMap.left).toSchPseudofunctor.obj (.mk (op T'))) (t : T'),
            fSnd (StackPoints.ofObj x t) =
              StackPoints.ofObj (((show StackInGroupoids.Hom (twoFibreProductStack ν.left birationalOpenMap.left) birationalOpen.X from TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ν.left birationalOpenMap.left).app (.mk (op T'))).toFunctor.obj x) t)
      (fInv : StackPoints birationalOpen.X → StackPoints (twoFibreProductStack ν.left birationalOpenMap.left))
      (hfInvcompat : ∀ (T' : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T') birationalOpen.X) (s : T'),
            fInv (dmFiniteTypeProperStacks.pointOfScheme birationalOpen.X T' t s) =
              dmFiniteTypeProperStacks.pointOfScheme (twoFibreProductStack ν.left birationalOpenMap.left) T' (t.vcomp (show StackInGroupoids.Hom birationalOpen.X (twoFibreProductStack ν.left birationalOpenMap.left) from (Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ν.left birationalOpenMap.left)).inv)) s)
      (hfInvobj : ∀ (T' : Scheme.{u}) (x : birationalOpen.X.toSchPseudofunctor.obj (.mk (op T'))) (t : T'),
            fInv (StackPoints.ofObj x t) =
              StackPoints.ofObj (((show StackInGroupoids.Hom birationalOpen.X (twoFibreProductStack ν.left birationalOpenMap.left) from (Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ν.left birationalOpenMap.left)).inv).app (.mk (op T'))).toFunctor.obj x) t)
      (fIW : StackPoints W.W.toStack → StackPoints X.X)
      (hfIWcompat : ∀ (T' : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T') W.W.toStack) (s : T'),
            fIW (dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T' t s) =
              dmFiniteTypeProperStacks.pointOfScheme X.X T'
                (t.vcomp (ClosedSubstack.inclusionOver X W.W).left) s)
      (hfIWobj : ∀ (T' : Scheme.{u}) (x : W.W.toStack.toSchPseudofunctor.obj (.mk (op T'))) (t : T'),
            fIW (StackPoints.ofObj x t) =
              StackPoints.ofObj (((ClosedSubstack.inclusionOver X W.W).left.app (.mk (op T'))).toFunctor.obj x) t)
      (fIS : StackPoints sourceWhole.W.toStack → StackPoints S.X)
      (hfIScompat : ∀ (T' : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T') sourceWhole.W.toStack) (s : T'),
            fIS (dmFiniteTypeProperStacks.pointOfScheme sourceWhole.W.toStack T' t s) =
              dmFiniteTypeProperStacks.pointOfScheme S.X T'
                (t.vcomp (ClosedSubstack.inclusionOver S sourceWhole.W).left) s)
      (hfISobj : ∀ (T' : Scheme.{u}) (x : sourceWhole.W.toStack.toSchPseudofunctor.obj (.mk (op T'))) (t : T'),
            fIS (StackPoints.ofObj x t) =
              StackPoints.ofObj (((ClosedSubstack.inclusionOver S sourceWhole.W).left.app (.mk (op T'))).toFunctor.obj x) t),
        representableOpenImmersion W.W.toStack.toSchPseudofunctor
                    birationalOpen.X.toSchPseudofunctor birationalOpenMap.left ∧
        representableOpenImmersion S.X.toSchPseudofunctor
                    (twoFibreProductStack ν.left birationalOpenMap.left).toSchPseudofunctor
                    (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ν.left birationalOpenMap.left) ∧
        fJ ξV = ξW ∧
        fSnd ξFP = ξV ∧
        fFst ξFP = ξS ∧
        fInv ξV = ξFP ∧
        fIW = W.W.pointsMap ∧
        fIS = sourceWhole.W.pointsMap ∧
        ηT = genericPoint T ∧
        xV0 = (tOpen.app (.mk (op T))).toFunctor.obj (show (schemeStack T).toSchPseudofunctor.obj (.mk (op T)) from ⟨⟨𝟙 T⟩⟩) ∧
        xS0 = (tS.app (.mk (op T))).toFunctor.obj (show (schemeStack T).toSchPseudofunctor.obj (.mk (op T)) from ⟨⟨𝟙 T⟩⟩) ∧
        xFP0 = (cFP.app (.mk (op T))).toFunctor.obj (show (schemeStack T).toSchPseudofunctor.obj (.mk (op T)) from ⟨⟨𝟙 T⟩⟩) ∧
        cFP = (HodgeAtoms.Stack.ofPresheafHom (yoneda.map a)).vcomp tProd ∧
        ξV = StackPoints.ofObj xV0 ηT ∧
        ξW = StackPoints.ofObj ((birationalOpenMap.left.app (.mk (op T))).toFunctor.obj xV0) ηT ∧
        ξSW = StackPoints.ofObj xS0 ηT ∧
        ξFP = StackPoints.ofObj xFP0 ηT ∧
        ξX = fIW ξW ∧
        ξS = fIS ξSW := by
  classical
  haveI : AlgebraicGeometry.IsIntegral T := _hT
  haveI : IsDominant i := _hiDom
  haveI : IsDominant g := _hgDom
  let ηT : T := genericPoint T
  let xV0 : birationalOpen.X.toSchPseudofunctor.obj (.mk (op T)) :=
    (tOpen.app (.mk (op T))).toFunctor.obj ⟨⟨𝟙 T⟩⟩
  let xS0 : sourceWhole.W.toStack.toSchPseudofunctor.obj (.mk (op T)) :=
    (tS.app (.mk (op T))).toFunctor.obj ⟨⟨𝟙 T⟩⟩
  let xFP0 : (twoFibreProductStack ν.left birationalOpenMap.left).toSchPseudofunctor.obj
      (.mk (op T)) :=
    (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map a)).vcomp tProd).app
      (.mk (op T))).toFunctor.obj ⟨⟨𝟙 T⟩⟩
  let ξV : StackPoints birationalOpen.X := StackPoints.ofObj xV0 ηT
  let ξW : StackPoints W.W.toStack :=
    StackPoints.ofObj ((birationalOpenMap.left.app (.mk (op T))).toFunctor.obj xV0) ηT
  let ξSW : StackPoints sourceWhole.W.toStack := StackPoints.ofObj xS0 ηT
  let cFP : StackInGroupoids.Hom (schemeStack T)
      (twoFibreProductStack ν.left birationalOpenMap.left) :=
    (HodgeAtoms.Stack.ofPresheafHom (yoneda.map a)).vcomp tProd
  let ξFP : StackPoints (twoFibreProductStack ν.left birationalOpenMap.left) :=
    StackPoints.ofObj xFP0 ηT
  obtain ⟨fJ, hfJcompat, hfJobj⟩ := exists_stackPointsMap_ofObj birationalOpenMap.left
  obtain ⟨fFst, hfFstcompat, hfFstobj⟩ := exists_stackPointsMap_ofObj
    (show StackInGroupoids.Hom (twoFibreProductStack ν.left birationalOpenMap.left) S.X from
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ν.left birationalOpenMap.left)
  obtain ⟨fSnd, hfSndcompat, hfSndobj⟩ := exists_stackPointsMap_ofObj
    (show StackInGroupoids.Hom (twoFibreProductStack ν.left birationalOpenMap.left)
      birationalOpen.X from
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ν.left birationalOpenMap.left)
  let eqv := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence
    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ν.left birationalOpenMap.left)
  obtain ⟨fInv, hfInvcompat, hfInvobj⟩ := exists_stackPointsMap_ofObj
    (show StackInGroupoids.Hom birationalOpen.X
      (twoFibreProductStack ν.left birationalOpenMap.left) from eqv.inv)
  obtain ⟨fIW, hfIWcompat, hfIWobj⟩ := exists_stackPointsMap_ofObj
    (ClosedSubstack.inclusionOver X W.W).left
  obtain ⟨fIS, hfIScompat, hfISobj⟩ := exists_stackPointsMap_ofObj
    (ClosedSubstack.inclusionOver S sourceWhole.W).left
  let ξX : StackPoints X.X := fIW ξW
  let ξS : StackPoints S.X := fIS ξSW
  have hjrep : representableOpenImmersion W.W.toStack.toSchPseudofunctor
      birationalOpen.X.toSchPseudofunctor birationalOpenMap.left :=
    birationalOpenImmersion.2.2.2.2.2.2
  have hfstrep : representableOpenImmersion S.X.toSchPseudofunctor
      (twoFibreProductStack ν.left birationalOpenMap.left).toSchPseudofunctor
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ν.left birationalOpenMap.left) :=
    representableOpenImmersion_twoFiberProduct_fst ν.left birationalOpenMap.left hjrep
  have hfJξV : fJ ξV = ξW := hfJobj T xV0 ηT
  have hfSndξFP : fSnd ξFP = ξV := by
    have hiso := asIso (((Classical.choice _hm1).app
      (.mk (op T))).toNatTrans.app (show (schemeStack T).toSchPseudofunctor.obj
        (.mk (op T)) from ⟨⟨𝟙 T⟩⟩))
    show fSnd (StackPoints.ofObj xFP0 ηT) = StackPoints.ofObj xV0 ηT
    rw [hfSndobj]
    exact stackPoints_ofObj_iso hiso ηT
  have hfFstξFP : fFst ξFP = ξS := by
    have hiso := asIso (((Classical.choice _hm2).app
      (.mk (op T))).toNatTrans.app (show (schemeStack T).toSchPseudofunctor.obj
        (.mk (op T)) from ⟨⟨𝟙 T⟩⟩))
    show fFst (StackPoints.ofObj xFP0 ηT) =
      fIS (StackPoints.ofObj xS0 ηT)
    rw [hfFstobj]
    exact (stackPoints_ofObj_iso hiso.symm ηT).trans (hfISobj T xS0 ηT).symm
  have hfInvξV : fInv ξV = ξFP := by
    have hcou := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eqv.unit
      (.mk (op T)))).app xFP0
    have hiso := asIso (((Classical.choice _hm1).app
      (.mk (op T))).toNatTrans.app (show (schemeStack T).toSchPseudofunctor.obj
        (.mk (op T)) from ⟨⟨𝟙 T⟩⟩))
    show fInv (StackPoints.ofObj xV0 ηT) = StackPoints.ofObj xFP0 ηT
    rw [hfInvobj]
    exact stackPoints_ofObj_iso
      ((eqv.inv.app (.mk (op T))).toFunctor.mapIso hiso.symm ≪≫ hcou.symm) ηT
  have hcomp : ∀ {Y' : StackInGroupoids.{u}} (V' : ClosedSubstack Y')
      (ι : StackInGroupoids.Hom V'.toStack Y')
      (hι : ∀ (T' : Scheme.{u}) (x : V'.toStack.toSchPseudofunctor.obj (.mk (op T'))),
        (ι.app (.mk (op T'))).toFunctor.obj x = x.1)
      (T' : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T') V'.toStack) (s : T'),
      V'.pointsMap (StackPoints.ofObj
          ((t.app (.mk (op T'))).toFunctor.obj ⟨⟨𝟙 T'⟩⟩) s) =
        StackPoints.ofObj ((ι.app (.mk (op T'))).toFunctor.obj
          ((t.app (.mk (op T'))).toFunctor.obj ⟨⟨𝟙 T'⟩⟩)) s := by
    intro Y' V' ι hι T' t s
    rw [StackPoints.ofObj_eq_quot_mk, StackPoints.ofObj_eq_quot_mk, hι]
    rfl
  have hfIW_eq : fIW = W.W.pointsMap := by
    apply points_map_unique _ hfIWcompat
    intro T' t s
    show W.W.pointsMap (StackPoints.ofScheme t s) =
      StackPoints.ofScheme (t.vcomp (ClosedSubstack.inclusionOver X W.W).left) s
    rw [StackPoints.ofScheme_eq_ofObj (X := W.W.toStack) t s,
      StackPoints.ofScheme_eq_ofObj (t.vcomp (ClosedSubstack.inclusionOver X W.W).left) s]
    exact hcomp W.W (ClosedSubstack.inclusionOver X W.W).left (fun T' x => rfl) T' t s
  have hfIS_eq : fIS = sourceWhole.W.pointsMap := by
    apply points_map_unique _ hfIScompat
    intro T' t s
    show sourceWhole.W.pointsMap (StackPoints.ofScheme t s) =
      StackPoints.ofScheme
        (t.vcomp (ClosedSubstack.inclusionOver S sourceWhole.W).left) s
    rw [StackPoints.ofScheme_eq_ofObj (X := sourceWhole.W.toStack) t s,
      StackPoints.ofScheme_eq_ofObj
        (t.vcomp (ClosedSubstack.inclusionOver S sourceWhole.W).left) s]
    exact hcomp sourceWhole.W (ClosedSubstack.inclusionOver S sourceWhole.W).left (fun T' x => rfl) T' t s
  exact ⟨ηT, xV0, xS0, xFP0, cFP, ξV, ξW, ξSW, ξFP, ξX, ξS, fJ, hfJcompat, hfJobj, fFst, hfFstcompat, hfFstobj, fSnd, hfSndcompat, hfSndobj, fInv, hfInvcompat, hfInvobj, fIW, hfIWcompat, hfIWobj, fIS, hfIScompat, hfISobj, hjrep, hfstrep, hfJξV, hfSndξFP, hfFstξFP, hfInvξV, hfIW_eq, hfIS_eq, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Generic point of a chart over a selected coarse affine open (trimmed header so the
`isGenericPoint_coarse_chart` application fits the default heartbeat budget). -/
private lemma isGenericPoint_chart {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B]
    [IsLocallyNoetherian B]
    (Z : StackOver B) (Wc : IntegralClosedSubstack Z)
    (T : Scheme.{u}) (g : T ⟶ (selectedCoarseDenseAffineOpen Z Wc).2.2.1)
    [AlgebraicGeometry.IsIntegral T] [IsDominant g]
    (tchart : StackInGroupoids.Hom (schemeStack T) Wc.W.toStack)
    (hm : Nonempty (Pseudofunctor.StrongTrans.Modification
        (tchart.vcomp (selectedCoarseDenseAffineOpen Z Wc).2.1.left)
        (HodgeAtoms.Stack.ofPresheafHom
          (yoneda.map g ≫ (selectedCoarseDenseAffineOpen Z Wc).2.2.2.1)))) :
    @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology Wc.W.toStack)
      (StackPoints.ofObj ((tchart.app (.mk (op T))).toFunctor.obj
        (show (schemeStack T).toSchPseudofunctor.obj (.mk (op T)) from ⟨⟨𝟙 T⟩⟩))
        (genericPoint T)) Set.univ := by
  classical
  haveI : AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen Z Wc).2.2.1 :=
    (selectedCoarseDenseAffineOpen_properties Z Wc).2.2
  exact isGenericPoint_coarse_chart (Y := Wc.W.toStackOver Z) (tchart := tchart) (g := g)
    (selectedCoarseDenseAffineOpen Z Wc).2.2.2.2.1
    (selectedCoarseDenseAffineOpen Z Wc).2.2.2.2.2.1
    (selectedCoarseDenseAffineOpen Z Wc).2.2.2.2.2.2.1
    (selectedCoarseDenseAffineOpen Z Wc).2.2.2.2.2.2.2.1
    (selectedCoarseDenseAffineOpen Z Wc).2.2.2.2.2.2.2.2.2.1
    (selectedCoarseDenseAffineOpen Z Wc).2.2.2.2.2.2.2.2.2.2 hm

private lemma exists_fieldIso_aux2c {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B]
    [IsLocallyNoetherian B]
    (X : StackOver B) (W : IntegralClosedSubstack X)
    (birationalOpen : StackOver B)
    (birationalOpenMap : StackOver.Hom birationalOpen (W.W.toStackOver X))
    (T : Scheme.{u}) (g : T ⟶ (selectedCoarseDenseAffineOpen X W).2.2.1)
    (tOpen : StackInGroupoids.Hom (schemeStack T) birationalOpen.X)
    (_hT : AlgebraicGeometry.IsIntegral T) (_hgDom : IsDominant g)
    (_hm3 : Nonempty (Pseudofunctor.StrongTrans.Modification
        (tOpen.vcomp (birationalOpenMap.left.vcomp (selectedCoarseDenseAffineOpen X W).2.1.left))
        (HodgeAtoms.Stack.ofPresheafHom
          (yoneda.map g ≫ (selectedCoarseDenseAffineOpen X W).2.2.2.1))))
    (ηT : T) (xV0 : birationalOpen.X.toSchPseudofunctor.obj (.mk (op T)))
    (ξW : StackPoints W.W.toStack) (ξX : StackPoints X.X)
    (fIW : StackPoints W.W.toStack → StackPoints X.X)
    (hfIWcompat : ∀ (T' : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T') W.W.toStack) (s : T'),
      fIW (dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T' t s) =
        dmFiniteTypeProperStacks.pointOfScheme X.X T'
          (t.vcomp (ClosedSubstack.inclusionOver X W.W).left) s)
    (hfIWobj : ∀ (T' : Scheme.{u}) (x : W.W.toStack.toSchPseudofunctor.obj (.mk (op T'))) (t : T'),
      fIW (StackPoints.ofObj x t) =
        StackPoints.ofObj (((ClosedSubstack.inclusionOver X W.W).left.app (.mk (op T'))).toFunctor.obj x) t)
    (hfIW_eq : fIW = W.W.pointsMap)
    (hηT : ηT = genericPoint T)
    (hxV0 : xV0 = (tOpen.app (.mk (op T))).toFunctor.obj (show (schemeStack T).toSchPseudofunctor.obj (.mk (op T)) from ⟨⟨𝟙 T⟩⟩))
    (hξW : ξW = StackPoints.ofObj ((birationalOpenMap.left.app (.mk (op T))).toFunctor.obj xV0) ηT)
    (hξX : ξX = fIW ξW) :
    ∃ (U : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack U) W.W.toStack),
      IsRepresentableWith (HoldsViaSome @Etale) t ∧
      IsRepresentableWith (HoldsViaSome @Surjective) t ∧
      closure {ξX} = Set.range (StackPoints.ofScheme
        (t.vcomp (ClosedSubstack.inclusionOver X W.W).left)) := by
  classical
  haveI : AlgebraicGeometry.IsIntegral T := _hT
  haveI : IsDominant g := _hgDom
  subst hηT
  subst hxV0
  subst hξW
  subst hξX
  let ηT : T := genericPoint T
  let xV0 : birationalOpen.X.toSchPseudofunctor.obj (.mk (op T)) :=
    (tOpen.app (.mk (op T))).toFunctor.obj ⟨⟨𝟙 T⟩⟩
  let ξW : StackPoints W.W.toStack :=
    StackPoints.ofObj ((birationalOpenMap.left.app (.mk (op T))).toFunctor.obj xV0) ηT
  let ξX : StackPoints X.X := fIW ξW
  have hm : Nonempty (Pseudofunctor.StrongTrans.Modification
      ((tOpen.vcomp birationalOpenMap.left).vcomp
        (selectedCoarseDenseAffineOpen X W).2.1.left)
      (HodgeAtoms.Stack.ofPresheafHom
        (yoneda.map g ≫ (selectedCoarseDenseAffineOpen X W).2.2.2.1))) :=
    ⟨(Pseudofunctor.StrongTrans.associator tOpen birationalOpenMap.left
      (selectedCoarseDenseAffineOpen X W).2.1.left).hom.as.vcomp
      (Classical.choice _hm3)⟩
  have hξWgen : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack)
      ξW Set.univ :=
    isGenericPoint_chart X W T g (tOpen.vcomp birationalOpenMap.left) hm
  have hξW : ∃ (U : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack U) W.W.toStack),
      IsRepresentableWith (HoldsViaSome @Etale) t ∧
      IsRepresentableWith (HoldsViaSome @Surjective) t ∧
      closure {ξX} = Set.range (StackPoints.ofScheme
        (t.vcomp (ClosedSubstack.inclusionOver X W.W).left)) := by
    obtain ⟨Uover, pOver, -, -, hpEt, hpSurj⟩ :=
      exists_affine_etale_atlas (W.W.toStackOver X)
        (selectedCoarseDenseAffineOpen X W).2.2.2.2.1
        (selectedCoarseDenseAffineOpen X W).2.2.2.2.2.2.1
    let tW : StackInGroupoids.Hom (schemeStack Uover.left) W.W.toStack := pOver.left
    have hsurj : Function.Surjective (StackPoints.ofScheme tW) := by
      have hSm : IsRepresentableWith (HoldsViaSome @Smooth) tW :=
        ⟨hpEt.1, hpEt.2.1, fun T t => by
          obtain ⟨R, π, hπ⟩ := hpEt.2.2 T t
          haveI := hπ
          exact ⟨R, π, @AlgebraicGeometry.Etale.instSmooth _ _ _ hπ⟩⟩
      exact smoothAtlas_pointOfScheme_surjective _
        ⟨Uover.left, tW, hSm, hpSurj⟩
    refine ⟨Uover.left, tW, hpEt, hpSurj, ?_⟩
    have hcomp : ∀ s, StackPoints.ofScheme
        (tW.vcomp (ClosedSubstack.inclusionOver X W.W).left) s =
        fIW (StackPoints.ofScheme tW s) := fun s =>
      (StackPoints.ofScheme_eq_ofObj _ s).trans (hfIWobj _ _ s).symm
    have hrange : Set.range (StackPoints.ofScheme
        (tW.vcomp (ClosedSubstack.inclusionOver X W.W).left)) =
        Set.range fIW := by
      have hfun : StackPoints.ofScheme
          (tW.vcomp (ClosedSubstack.inclusionOver X W.W).left) =
          fIW ∘ StackPoints.ofScheme tW := funext hcomp
      rw [hfun]
      exact (Set.range_comp fIW (StackPoints.ofScheme tW)).trans
        ((congrArg (fIW '' ·) hsurj.range_eq).trans Set.image_univ)
    rw [hrange, hfIW_eq]
    have hξX : ξX = W.W.pointsMap ξW := by rw [← hfIW_eq]
    apply Set.Subset.antisymm
    · exact closure_minimal (Set.singleton_subset_iff.mpr ⟨ξW, hξX.symm⟩)
        W.W.pointsMap_isClosed_range
    · intro y hy
      obtain ⟨η, rfl⟩ := hy
      letI : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
        dmFiniteTypeProperStacks.pointsTopology W.W.toStack
      letI : TopologicalSpace (dmFiniteTypeProperStacks.points X.X) :=
        dmFiniteTypeProperStacks.pointsTopology X.X
      have hcont : Continuous W.W.pointsMap := by
        obtain ⟨fc, hfccont, hfccompat⟩ :=
          points_map_continuous (ClosedSubstack.inclusionOver X W.W).left
        have hfc : fc = fIW := points_map_unique _ hfccompat hfIWcompat
        rw [← hfIW_eq, ← hfc]
        exact hfccont
      have hηclos : η ∈ closure ({ξW} : Set _) :=
        hξWgen.def.symm ▸ Set.mem_univ η
      have hmem := image_closure_subset_closure_image hcont
        (s := ({ξW} : Set _)) ⟨η, hηclos, rfl⟩
      have hmem2 : W.W.pointsMap η ∈ closure ({W.W.pointsMap ξW} : Set _) :=
        Set.image_singleton ▸ hmem
      rw [← hξX] at hmem2
      exact hmem2
  exact hξW

private lemma exists_fieldIso_aux2d {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B]
    [IsLocallyNoetherian B]
    (S : StackOver B) (sourceWhole : IntegralClosedSubstack S)
    (T : Scheme.{u}) (i : T ⟶ (selectedCoarseDenseAffineOpen S sourceWhole).2.2.1)
    (tS : StackInGroupoids.Hom (schemeStack T) sourceWhole.W.toStack)
    (_hT : AlgebraicGeometry.IsIntegral T) (_hiDom : IsDominant i)
    (_hm4 : Nonempty (Pseudofunctor.StrongTrans.Modification
        (tS.vcomp (selectedCoarseDenseAffineOpen S sourceWhole).2.1.left)
        (HodgeAtoms.Stack.ofPresheafHom
          (yoneda.map i ≫ (selectedCoarseDenseAffineOpen S sourceWhole).2.2.2.1))))
    (ηT : T) (xS0 : sourceWhole.W.toStack.toSchPseudofunctor.obj (.mk (op T)))
    (ξSW : StackPoints sourceWhole.W.toStack) (ξS : StackPoints S.X)
    (fIS : StackPoints sourceWhole.W.toStack → StackPoints S.X)
    (hfIScompat : ∀ (T' : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T') sourceWhole.W.toStack) (s : T'),
      fIS (dmFiniteTypeProperStacks.pointOfScheme sourceWhole.W.toStack T' t s) =
        dmFiniteTypeProperStacks.pointOfScheme S.X T'
          (t.vcomp (ClosedSubstack.inclusionOver S sourceWhole.W).left) s)
    (hfISobj : ∀ (T' : Scheme.{u}) (x : sourceWhole.W.toStack.toSchPseudofunctor.obj (.mk (op T'))) (t : T'),
      fIS (StackPoints.ofObj x t) =
        StackPoints.ofObj (((ClosedSubstack.inclusionOver S sourceWhole.W).left.app (.mk (op T'))).toFunctor.obj x) t)
    (hfIS_eq : fIS = sourceWhole.W.pointsMap)
    (hηT : ηT = genericPoint T)
    (hxS0 : xS0 = (tS.app (.mk (op T))).toFunctor.obj (show (schemeStack T).toSchPseudofunctor.obj (.mk (op T)) from ⟨⟨𝟙 T⟩⟩))
    (hξSW : ξSW = StackPoints.ofObj xS0 ηT)
    (hξS : ξS = fIS ξSW) :
    ∃ (U : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack U) sourceWhole.W.toStack),
      IsRepresentableWith (HoldsViaSome @Etale) t ∧
      IsRepresentableWith (HoldsViaSome @Surjective) t ∧
      closure {ξS} = Set.range (StackPoints.ofScheme
        (t.vcomp (ClosedSubstack.inclusionOver S sourceWhole.W).left)) := by
  classical
  haveI : AlgebraicGeometry.IsIntegral T := _hT
  haveI : IsDominant i := _hiDom
  subst hηT
  subst hxS0
  subst hξSW
  subst hξS
  let ηT : T := genericPoint T
  let xS0 : sourceWhole.W.toStack.toSchPseudofunctor.obj (.mk (op T)) :=
    (tS.app (.mk (op T))).toFunctor.obj ⟨⟨𝟙 T⟩⟩
  let ξSW : StackPoints sourceWhole.W.toStack := StackPoints.ofObj xS0 ηT
  let ξS : StackPoints S.X := fIS ξSW
  have hξSWgen : @IsGenericPoint _
      (dmFiniteTypeProperStacks.pointsTopology sourceWhole.W.toStack) ξSW Set.univ :=
    isGenericPoint_chart S sourceWhole T i tS _hm4
  have hξS : ∃ (U : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack U) sourceWhole.W.toStack),
      IsRepresentableWith (HoldsViaSome @Etale) t ∧
      IsRepresentableWith (HoldsViaSome @Surjective) t ∧
      closure {ξS} = Set.range (StackPoints.ofScheme
        (t.vcomp (ClosedSubstack.inclusionOver S sourceWhole.W).left)) := by
    obtain ⟨Uover, pOver, -, -, hpEt, hpSurj⟩ :=
      exists_affine_etale_atlas (sourceWhole.W.toStackOver S)
        (selectedCoarseDenseAffineOpen S sourceWhole).2.2.2.2.1
        (selectedCoarseDenseAffineOpen S sourceWhole).2.2.2.2.2.2.1
    let tW : StackInGroupoids.Hom (schemeStack Uover.left) sourceWhole.W.toStack :=
      pOver.left
    have hsurj : Function.Surjective (StackPoints.ofScheme tW) := by
      have hSm : IsRepresentableWith (HoldsViaSome @Smooth) tW :=
        ⟨hpEt.1, hpEt.2.1, fun T t => by
          obtain ⟨R, π, hπ⟩ := hpEt.2.2 T t
          haveI := hπ
          exact ⟨R, π, @AlgebraicGeometry.Etale.instSmooth _ _ _ hπ⟩⟩
      exact smoothAtlas_pointOfScheme_surjective _
        ⟨Uover.left, tW, hSm, hpSurj⟩
    refine ⟨Uover.left, tW, hpEt, hpSurj, ?_⟩
    have hcomp : ∀ s, StackPoints.ofScheme
        (tW.vcomp (ClosedSubstack.inclusionOver S sourceWhole.W).left) s =
        fIS (StackPoints.ofScheme tW s) := fun s =>
      (StackPoints.ofScheme_eq_ofObj _ s).trans (hfISobj _ _ s).symm
    have hrange : Set.range (StackPoints.ofScheme
        (tW.vcomp (ClosedSubstack.inclusionOver S sourceWhole.W).left)) =
        Set.range fIS := by
      have hfun : StackPoints.ofScheme
          (tW.vcomp (ClosedSubstack.inclusionOver S sourceWhole.W).left) =
          fIS ∘ StackPoints.ofScheme tW := funext hcomp
      rw [hfun]
      exact (Set.range_comp fIS (StackPoints.ofScheme tW)).trans
        ((congrArg (fIS '' ·) hsurj.range_eq).trans Set.image_univ)
    rw [hrange, hfIS_eq]
    have hξS : ξS = sourceWhole.W.pointsMap ξSW := by rw [← hfIS_eq]
    apply Set.Subset.antisymm
    · exact closure_minimal (Set.singleton_subset_iff.mpr ⟨ξSW, hξS.symm⟩)
        sourceWhole.W.pointsMap_isClosed_range
    · intro y hy
      obtain ⟨η, rfl⟩ := hy
      letI : TopologicalSpace (dmFiniteTypeProperStacks.points sourceWhole.W.toStack) :=
        dmFiniteTypeProperStacks.pointsTopology sourceWhole.W.toStack
      letI : TopologicalSpace (dmFiniteTypeProperStacks.points S.X) :=
        dmFiniteTypeProperStacks.pointsTopology S.X
      have hcont : Continuous sourceWhole.W.pointsMap := by
        obtain ⟨fc, hfccont, hfccompat⟩ :=
          points_map_continuous (ClosedSubstack.inclusionOver S sourceWhole.W).left
        have hfc : fc = fIS := points_map_unique _ hfccompat hfIScompat
        rw [← hfIS_eq, ← hfc]
        exact hfccont
      have hηclos : η ∈ closure ({ξSW} : Set _) :=
        hξSWgen.def.symm ▸ Set.mem_univ η
      have hmem := image_closure_subset_closure_image hcont
        (s := ({ξSW} : Set _)) ⟨η, hηclos, rfl⟩
      have hmem2 : sourceWhole.W.pointsMap η ∈ closure ({sourceWhole.W.pointsMap ξSW} : Set _) :=
        Set.image_singleton ▸ hmem
      rw [← hξS] at hmem2
      exact hmem2
  exact hξS

private lemma exists_fieldIso_aux3 {B : Scheme.{u}} [B.IsSeparated]
    [CompactSpace B] [IsLocallyNoetherian B]
    (X : StackOver B) (W : IntegralClosedSubstack X)
    (S : StackOver B) (sourceWhole : IntegralClosedSubstack S)
    (source_is_whole : sourceWhole.W.objects.prop = ⊤)
    (ν : StackOver.Hom S (W.W.toStackOver X))
    (birationalOpen : StackOver B)
    (birationalOpenMap : StackOver.Hom birationalOpen (W.W.toStackOver X))
    (birationalOpenImmersion : dmStackOpenImmersion (W.W.toStackOver X) birationalOpen birationalOpenMap)
    (birationalDense :
      (letI : TopologicalSpace (dmFiniteTypeProperStacks.points birationalOpen.X) :=
        dmFiniteTypeProperStacks.pointsTopology birationalOpen.X
      letI : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
        dmFiniteTypeProperStacks.pointsTopology W.W.toStack
      ∃ f : dmFiniteTypeProperStacks.points birationalOpen.X →
          dmFiniteTypeProperStacks.points W.W.toStack,
        Continuous f ∧
          (∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) birationalOpen.X) (s : T),
            f (dmFiniteTypeProperStacks.pointOfScheme birationalOpen.X T t s) =
              dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T
                (t.vcomp birationalOpenMap.left) s) ∧
          DenseRange f))
    (birationalProjectionEquivalence : ∀ b : Scheme.{u}ᵒᵖ,
      ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ν.left birationalOpenMap.left).app ⟨b⟩).toFunctor.IsEquivalence)
    [AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen X W).2.2.1]
    [AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen S sourceWhole).2.2.1]
    (U T : Scheme.{u}) (a : T ⟶ U)
    (i : T ⟶ (selectedCoarseDenseAffineOpen S sourceWhole).2.2.1)
    (g : T ⟶ (selectedCoarseDenseAffineOpen X W).2.2.1)
    (_hT : AlgebraicGeometry.IsIntegral T) (_hiDom : IsDominant i) (_hgDom : IsDominant g)
    (tProd : (schemeStack U).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} ν.left birationalOpenMap.left))
    (_hEt : IsRepresentableWith (HoldsViaSome @Etale) tProd)
    (_hSurj : IsRepresentableWith (HoldsViaSome @Surjective) tProd)
    (tOpen : StackInGroupoids.Hom (schemeStack T) birationalOpen.X)
    (tS : StackInGroupoids.Hom (schemeStack T) sourceWhole.W.toStack)
    (_hEtOpen : IsRepresentableWith (HoldsViaSome @Etale) tOpen)
    (_hEtS : IsRepresentableWith (HoldsViaSome @Etale) tS)
    (_hm1 : Nonempty (Pseudofunctor.StrongTrans.Modification
        ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map a)).vcomp
          (tProd.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ν.left birationalOpenMap.left))) tOpen))
    (_hm2 : Nonempty (Pseudofunctor.StrongTrans.Modification
        (tS.vcomp (ClosedSubstack.inclusionOver S sourceWhole.W).left)
        ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map a)).vcomp
          (tProd.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ν.left birationalOpenMap.left)))))
    (_hm3 : Nonempty (Pseudofunctor.StrongTrans.Modification
        (tOpen.vcomp (birationalOpenMap.left.vcomp
          (selectedCoarseDenseAffineOpen X W).2.1.left))
        (HodgeAtoms.Stack.ofPresheafHom
          (yoneda.map g ≫ (selectedCoarseDenseAffineOpen X W).2.2.2.1))))
    (_hm4 : Nonempty (Pseudofunctor.StrongTrans.Modification
        (tS.vcomp (selectedCoarseDenseAffineOpen S sourceWhole).2.1.left)
        (HodgeAtoms.Stack.ofPresheafHom
          (yoneda.map i ≫ (selectedCoarseDenseAffineOpen S sourceWhole).2.2.2.1))))
    [∀ a : LocallyDiscrete Scheme.{u}ᵒᵖ,
      (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ν.left birationalOpenMap.left).app a).toFunctor.IsEquivalence)]
    (ηT : T) (xV0 : birationalOpen.X.toSchPseudofunctor.obj (.mk (op T)))
    (xS0 : sourceWhole.W.toStack.toSchPseudofunctor.obj (.mk (op T)))
    (xFP0 : (twoFibreProductStack ν.left birationalOpenMap.left).toSchPseudofunctor.obj (.mk (op T)))
    (cFP : StackInGroupoids.Hom (schemeStack T) (twoFibreProductStack ν.left birationalOpenMap.left))
    (ξV : StackPoints birationalOpen.X) (ξW : StackPoints W.W.toStack)
    (ξSW : StackPoints sourceWhole.W.toStack)
    (ξFP : StackPoints (twoFibreProductStack ν.left birationalOpenMap.left))
    (ξX : StackPoints X.X) (ξS : StackPoints S.X)
    (fJ : StackPoints birationalOpen.X → StackPoints W.W.toStack)
    (hfJcompat : ∀ (T' : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T') birationalOpen.X) (s : T'),
      fJ (dmFiniteTypeProperStacks.pointOfScheme birationalOpen.X T' t s) =
        dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T' (t.vcomp birationalOpenMap.left) s)
    (hfJobj : ∀ (T' : Scheme.{u}) (x : birationalOpen.X.toSchPseudofunctor.obj (.mk (op T'))) (t : T'),
      fJ (StackPoints.ofObj x t) =
        StackPoints.ofObj ((birationalOpenMap.left.app (.mk (op T'))).toFunctor.obj x) t)
    (fFst : StackPoints (twoFibreProductStack ν.left birationalOpenMap.left) → StackPoints S.X)
    (hfFstcompat : ∀ (T' : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T') (twoFibreProductStack ν.left birationalOpenMap.left)) (s : T'),
      fFst (dmFiniteTypeProperStacks.pointOfScheme (twoFibreProductStack ν.left birationalOpenMap.left) T' t s) =
        dmFiniteTypeProperStacks.pointOfScheme S.X T' (t.vcomp (show StackInGroupoids.Hom (twoFibreProductStack ν.left birationalOpenMap.left) S.X from TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ν.left birationalOpenMap.left)) s)
    (hfFstobj : ∀ (T' : Scheme.{u}) (x : (twoFibreProductStack ν.left birationalOpenMap.left).toSchPseudofunctor.obj (.mk (op T'))) (t : T'),
      fFst (StackPoints.ofObj x t) =
        StackPoints.ofObj (((show StackInGroupoids.Hom (twoFibreProductStack ν.left birationalOpenMap.left) S.X from TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ν.left birationalOpenMap.left).app (.mk (op T'))).toFunctor.obj x) t)
    (fSnd : StackPoints (twoFibreProductStack ν.left birationalOpenMap.left) → StackPoints birationalOpen.X)
    (hfSndcompat : ∀ (T' : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T') (twoFibreProductStack ν.left birationalOpenMap.left)) (s : T'),
      fSnd (dmFiniteTypeProperStacks.pointOfScheme (twoFibreProductStack ν.left birationalOpenMap.left) T' t s) =
        dmFiniteTypeProperStacks.pointOfScheme birationalOpen.X T' (t.vcomp (show StackInGroupoids.Hom (twoFibreProductStack ν.left birationalOpenMap.left) birationalOpen.X from TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ν.left birationalOpenMap.left)) s)
    (hfSndobj : ∀ (T' : Scheme.{u}) (x : (twoFibreProductStack ν.left birationalOpenMap.left).toSchPseudofunctor.obj (.mk (op T'))) (t : T'),
      fSnd (StackPoints.ofObj x t) =
        StackPoints.ofObj (((show StackInGroupoids.Hom (twoFibreProductStack ν.left birationalOpenMap.left) birationalOpen.X from TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ν.left birationalOpenMap.left).app (.mk (op T'))).toFunctor.obj x) t)
    (fInv : StackPoints birationalOpen.X → StackPoints (twoFibreProductStack ν.left birationalOpenMap.left))
    (hfInvcompat : ∀ (T' : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T') birationalOpen.X) (s : T'),
      fInv (dmFiniteTypeProperStacks.pointOfScheme birationalOpen.X T' t s) =
        dmFiniteTypeProperStacks.pointOfScheme (twoFibreProductStack ν.left birationalOpenMap.left) T' (t.vcomp (show StackInGroupoids.Hom birationalOpen.X (twoFibreProductStack ν.left birationalOpenMap.left) from (Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ν.left birationalOpenMap.left)).inv)) s)
    (hfInvobj : ∀ (T' : Scheme.{u}) (x : birationalOpen.X.toSchPseudofunctor.obj (.mk (op T'))) (t : T'),
      fInv (StackPoints.ofObj x t) =
        StackPoints.ofObj (((show StackInGroupoids.Hom birationalOpen.X (twoFibreProductStack ν.left birationalOpenMap.left) from (Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ν.left birationalOpenMap.left)).inv).app (.mk (op T'))).toFunctor.obj x) t)
    (fIW : StackPoints W.W.toStack → StackPoints X.X)
    (hfIWcompat : ∀ (T' : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T') W.W.toStack) (s : T'),
      fIW (dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T' t s) =
        dmFiniteTypeProperStacks.pointOfScheme X.X T'
          (t.vcomp (ClosedSubstack.inclusionOver X W.W).left) s)
    (hfIWobj : ∀ (T' : Scheme.{u}) (x : W.W.toStack.toSchPseudofunctor.obj (.mk (op T'))) (t : T'),
      fIW (StackPoints.ofObj x t) =
        StackPoints.ofObj (((ClosedSubstack.inclusionOver X W.W).left.app (.mk (op T'))).toFunctor.obj x) t)
    (fIS : StackPoints sourceWhole.W.toStack → StackPoints S.X)
    (hfIScompat : ∀ (T' : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T') sourceWhole.W.toStack) (s : T'),
      fIS (dmFiniteTypeProperStacks.pointOfScheme sourceWhole.W.toStack T' t s) =
        dmFiniteTypeProperStacks.pointOfScheme S.X T'
          (t.vcomp (ClosedSubstack.inclusionOver S sourceWhole.W).left) s)
    (hfISobj : ∀ (T' : Scheme.{u}) (x : sourceWhole.W.toStack.toSchPseudofunctor.obj (.mk (op T'))) (t : T'),
      fIS (StackPoints.ofObj x t) =
        StackPoints.ofObj (((ClosedSubstack.inclusionOver S sourceWhole.W).left.app (.mk (op T'))).toFunctor.obj x) t)
    (hjrep : representableOpenImmersion W.W.toStack.toSchPseudofunctor
      birationalOpen.X.toSchPseudofunctor birationalOpenMap.left)
    (hfstrep : representableOpenImmersion S.X.toSchPseudofunctor
      (twoFibreProductStack ν.left birationalOpenMap.left).toSchPseudofunctor
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ν.left birationalOpenMap.left))
    (hfJξV : fJ ξV = ξW) (hfSndξFP : fSnd ξFP = ξV)
    (hfFstξFP : fFst ξFP = ξS) (hfInvξV : fInv ξV = ξFP)
    (hfIW_eq : fIW = W.W.pointsMap) (hfIS_eq : fIS = sourceWhole.W.pointsMap)
    (hηT : ηT = genericPoint T)
    (hxV0 : xV0 = (tOpen.app (.mk (op T))).toFunctor.obj (show (schemeStack T).toSchPseudofunctor.obj (.mk (op T)) from ⟨⟨𝟙 T⟩⟩))
    (hxS0 : xS0 = (tS.app (.mk (op T))).toFunctor.obj (show (schemeStack T).toSchPseudofunctor.obj (.mk (op T)) from ⟨⟨𝟙 T⟩⟩))
    (hxFP0 : xFP0 = (cFP.app (.mk (op T))).toFunctor.obj (show (schemeStack T).toSchPseudofunctor.obj (.mk (op T)) from ⟨⟨𝟙 T⟩⟩))
    (hcFP : cFP = (HodgeAtoms.Stack.ofPresheafHom (yoneda.map a)).vcomp tProd)
    (hξV : ξV = StackPoints.ofObj xV0 ηT)
    (hξW : ξW = StackPoints.ofObj ((birationalOpenMap.left.app (.mk (op T))).toFunctor.obj xV0) ηT)
    (hξSW : ξSW = StackPoints.ofObj xS0 ηT)
    (hξFP : ξFP = StackPoints.ofObj xFP0 ηT)
    (hξX : ξX = fIW ξW) (hξS : ξS = fIS ξSW)
 :
    (∀ (T' : Scheme.{u})
      (y : W.W.toStack.toSchPseudofunctor.obj (.mk (op T'))),
      (∀ t : T', StackPoints.ofObj y t = ξW) →
      ∃ x : birationalOpen.X.toSchPseudofunctor.obj (.mk (op T')),
        Nonempty ((birationalOpenMap.left.app (.mk (op T'))).toFunctor.obj x ≅ y)) ∧ (∀ (T' : Scheme.{u}) (y : S.X.toSchPseudofunctor.obj (.mk (op T'))),
      (∀ t : T', StackPoints.ofObj y t = ξS) →
      ∃ x : (twoFibreProductStack ν.left birationalOpenMap.left).toSchPseudofunctor.obj (.mk (op T')),
        Nonempty (((show StackInGroupoids.Hom (twoFibreProductStack ν.left birationalOpenMap.left) S.X from TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ν.left birationalOpenMap.left).app (.mk (op T'))).toFunctor.obj x ≅ y)) ∧
      (Function.Injective fJ) ∧ (Function.Injective fFst) ∧
      (Function.Injective fIW) ∧ (Function.Injective fIS) ∧
      (∀ (T' : Scheme.{u}) (x : W.W.toStack.toSchPseudofunctor.obj (.mk (op T'))),
      (∀ t : T', StackPoints.ofObj
        (((ClosedSubstack.inclusionOver X W.W).left.app (.mk (op T'))).toFunctor.obj x) t =
          ξX) ↔
        ∀ t : T', StackPoints.ofObj x t = ξW) ∧ (∀ (T' : Scheme.{u})
      (x : sourceWhole.W.toStack.toSchPseudofunctor.obj (.mk (op T'))),
      (∀ t : T', StackPoints.ofObj
        (((ClosedSubstack.inclusionOver S sourceWhole.W).left.app
          (.mk (op T'))).toFunctor.obj x) t = ξS) ↔
        ∀ t : T', StackPoints.ofObj x t = ξSW) := by
  classical
  haveI : AlgebraicGeometry.IsIntegral T := _hT
  haveI : IsDominant i := _hiDom
  haveI : IsDominant g := _hgDom
  subst hηT
  subst hxV0
  subst hxS0
  subst hxFP0
  subst hcFP
  subst hξV
  subst hξW
  subst hξSW
  subst hξFP
  subst hξX
  subst hξS
  let ηT : T := genericPoint T
  let xV0 : birationalOpen.X.toSchPseudofunctor.obj (.mk (op T)) :=
    (tOpen.app (.mk (op T))).toFunctor.obj ⟨⟨𝟙 T⟩⟩
  let xS0 : sourceWhole.W.toStack.toSchPseudofunctor.obj (.mk (op T)) :=
    (tS.app (.mk (op T))).toFunctor.obj ⟨⟨𝟙 T⟩⟩
  let xFP0 : (twoFibreProductStack ν.left birationalOpenMap.left).toSchPseudofunctor.obj
      (.mk (op T)) :=
    (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map a)).vcomp tProd).app
      (.mk (op T))).toFunctor.obj ⟨⟨𝟙 T⟩⟩
  let ξV : StackPoints birationalOpen.X := StackPoints.ofObj xV0 ηT
  let ξW : StackPoints W.W.toStack :=
    StackPoints.ofObj ((birationalOpenMap.left.app (.mk (op T))).toFunctor.obj xV0) ηT
  let ξSW : StackPoints sourceWhole.W.toStack := StackPoints.ofObj xS0 ηT
  let cFP : StackInGroupoids.Hom (schemeStack T)
      (twoFibreProductStack ν.left birationalOpenMap.left) :=
    (HodgeAtoms.Stack.ofPresheafHom (yoneda.map a)).vcomp tProd
  let ξFP : StackPoints (twoFibreProductStack ν.left birationalOpenMap.left) :=
    StackPoints.ofObj xFP0 ηT
  let ξX : StackPoints X.X := fIW ξW
  let ξS : StackPoints S.X := fIS ξSW
  have hfIW_inj : Function.Injective fIW := by
    rw [hfIW_eq]
    exact W.W.pointsMap_injective
  have hfIS_inj : Function.Injective fIS := by
    rw [hfIS_eq]
    exact sourceWhole.W.pointsMap_injective
  have hpt : ∀ {Y' : StackInGroupoids.{u}} (T' : Scheme.{u})
      (y : Y'.toSchPseudofunctor.obj (.mk (op T'))) (t : T'),
      dmFiniteTypeProperStacks.pointOfScheme Y' T'
          ((StackInGroupoids.yonedaEquiv T' Y').inverse.obj y) t =
        StackPoints.ofObj y t := by
    intro Y' T' y t
    exact (StackPoints.ofScheme_eq_ofObj
      ((StackInGroupoids.yonedaEquiv T' Y').inverse.obj y) t).trans
      (stackPoints_ofObj_iso
        ((StackInGroupoids.yonedaEquiv T' Y').counitIso.app y) t)
  have hfactJ : ∀ (T' : Scheme.{u})
      (y : W.W.toStack.toSchPseudofunctor.obj (.mk (op T'))),
      (∀ t : T', StackPoints.ofObj y t = ξW) →
      ∃ x : birationalOpen.X.toSchPseudofunctor.obj (.mk (op T')),
        Nonempty ((birationalOpenMap.left.app (.mk (op T'))).toFunctor.obj x ≅ y) :=
    fun T' y hy => exists_obj_factor_openImmersion birationalOpenMap.left hjrep fJ
      hfJcompat y (fun t => ⟨ξV, (hfJξV.trans (hy t).symm).trans (hpt T' y t).symm⟩)
  have hfactFst : ∀ (T' : Scheme.{u}) (y : S.X.toSchPseudofunctor.obj (.mk (op T'))),
      (∀ t : T', StackPoints.ofObj y t = ξS) →
      ∃ x : (twoFibreProductStack ν.left birationalOpenMap.left).toSchPseudofunctor.obj
          (.mk (op T')),
        Nonempty (((show StackInGroupoids.Hom
            (twoFibreProductStack ν.left birationalOpenMap.left) S.X from
            TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ν.left
              birationalOpenMap.left).app (.mk (op T'))).toFunctor.obj x ≅ y) :=
    fun T' y hy => exists_obj_factor_openImmersion _ hfstrep fFst hfFstcompat y
      (fun t => ⟨ξFP, (hfFstξFP.trans (hy t).symm).trans (hpt T' y t).symm⟩)
  have hfJinj : Function.Injective fJ :=
    stackPointsMap_injective_openImmersion _ hjrep hfJobj
  have hfFstinj : Function.Injective fFst :=
    stackPointsMap_injective_openImmersion _ hfstrep hfFstobj
  have hξW' : ∀ (T' : Scheme.{u}) (x : W.W.toStack.toSchPseudofunctor.obj (.mk (op T'))),
      (∀ t : T', StackPoints.ofObj
        (((ClosedSubstack.inclusionOver X W.W).left.app (.mk (op T'))).toFunctor.obj x) t =
          ξX) ↔
        ∀ t : T', StackPoints.ofObj x t = ξW := fun T' x =>
    ⟨fun h t => hfIW_inj ((hfIWobj T' x t).trans (h t)), fun h t =>
      (hfIWobj T' x t).symm.trans (congrArg fIW (h t))⟩
  have hξS' : ∀ (T' : Scheme.{u})
      (x : sourceWhole.W.toStack.toSchPseudofunctor.obj (.mk (op T'))),
      (∀ t : T', StackPoints.ofObj
        (((ClosedSubstack.inclusionOver S sourceWhole.W).left.app
          (.mk (op T'))).toFunctor.obj x) t = ξS) ↔
        ∀ t : T', StackPoints.ofObj x t = ξSW := fun T' x =>
    ⟨fun h t => hfIS_inj ((hfISobj T' x t).trans (h t)), fun h t =>
      (hfISobj T' x t).symm.trans (congrArg fIS (h t))⟩
  exact ⟨hfactJ, hfactFst, hfJinj, hfFstinj, hfIW_inj, hfIS_inj, hξW', hξS'⟩

private lemma exists_fieldIso_aux4 {B : Scheme.{u}} [B.IsSeparated]
    [CompactSpace B] [IsLocallyNoetherian B]
    (X : StackOver B) (W : IntegralClosedSubstack X)
    (S : StackOver B) (sourceWhole : IntegralClosedSubstack S)
    (source_is_whole : sourceWhole.W.objects.prop = ⊤)
    (ν : StackOver.Hom S (W.W.toStackOver X))
    (birationalOpen : StackOver B)
    (birationalOpenMap : StackOver.Hom birationalOpen (W.W.toStackOver X))
    (birationalOpenImmersion : dmStackOpenImmersion (W.W.toStackOver X) birationalOpen birationalOpenMap)
    (birationalDense :
      (letI : TopologicalSpace (dmFiniteTypeProperStacks.points birationalOpen.X) :=
        dmFiniteTypeProperStacks.pointsTopology birationalOpen.X
      letI : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
        dmFiniteTypeProperStacks.pointsTopology W.W.toStack
      ∃ f : dmFiniteTypeProperStacks.points birationalOpen.X →
          dmFiniteTypeProperStacks.points W.W.toStack,
        Continuous f ∧
          (∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) birationalOpen.X) (s : T),
            f (dmFiniteTypeProperStacks.pointOfScheme birationalOpen.X T t s) =
              dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T
                (t.vcomp birationalOpenMap.left) s) ∧
          DenseRange f))
    (birationalProjectionEquivalence : ∀ b : Scheme.{u}ᵒᵖ,
      ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ν.left birationalOpenMap.left).app ⟨b⟩).toFunctor.IsEquivalence)
    [AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen X W).2.2.1]
    [AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen S sourceWhole).2.2.1]
    (U T : Scheme.{u}) (a : T ⟶ U)
    (i : T ⟶ (selectedCoarseDenseAffineOpen S sourceWhole).2.2.1)
    (g : T ⟶ (selectedCoarseDenseAffineOpen X W).2.2.1)
    (_hT : AlgebraicGeometry.IsIntegral T) (_hiDom : IsDominant i) (_hgDom : IsDominant g)
    (tProd : (schemeStack U).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} ν.left birationalOpenMap.left))
    (_hEt : IsRepresentableWith (HoldsViaSome @Etale) tProd)
    (_hSurj : IsRepresentableWith (HoldsViaSome @Surjective) tProd)
    (tOpen : StackInGroupoids.Hom (schemeStack T) birationalOpen.X)
    (tS : StackInGroupoids.Hom (schemeStack T) sourceWhole.W.toStack)
    (_hEtOpen : IsRepresentableWith (HoldsViaSome @Etale) tOpen)
    (_hEtS : IsRepresentableWith (HoldsViaSome @Etale) tS)
    (_hm1 : Nonempty (Pseudofunctor.StrongTrans.Modification
        ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map a)).vcomp
          (tProd.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ν.left birationalOpenMap.left))) tOpen))
    (_hm2 : Nonempty (Pseudofunctor.StrongTrans.Modification
        (tS.vcomp (ClosedSubstack.inclusionOver S sourceWhole.W).left)
        ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map a)).vcomp
          (tProd.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ν.left birationalOpenMap.left)))))
    (_hm3 : Nonempty (Pseudofunctor.StrongTrans.Modification
        (tOpen.vcomp (birationalOpenMap.left.vcomp
          (selectedCoarseDenseAffineOpen X W).2.1.left))
        (HodgeAtoms.Stack.ofPresheafHom
          (yoneda.map g ≫ (selectedCoarseDenseAffineOpen X W).2.2.2.1))))
    (_hm4 : Nonempty (Pseudofunctor.StrongTrans.Modification
        (tS.vcomp (selectedCoarseDenseAffineOpen S sourceWhole).2.1.left)
        (HodgeAtoms.Stack.ofPresheafHom
          (yoneda.map i ≫ (selectedCoarseDenseAffineOpen S sourceWhole).2.2.2.1))))
    [∀ a : LocallyDiscrete Scheme.{u}ᵒᵖ,
      (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ν.left birationalOpenMap.left).app a).toFunctor.IsEquivalence)]
    (ηT : T) (xV0 : birationalOpen.X.toSchPseudofunctor.obj (.mk (op T)))
    (xS0 : sourceWhole.W.toStack.toSchPseudofunctor.obj (.mk (op T)))
    (xFP0 : (twoFibreProductStack ν.left birationalOpenMap.left).toSchPseudofunctor.obj (.mk (op T)))
    (cFP : StackInGroupoids.Hom (schemeStack T) (twoFibreProductStack ν.left birationalOpenMap.left))
    (ξV : StackPoints birationalOpen.X) (ξW : StackPoints W.W.toStack)
    (ξSW : StackPoints sourceWhole.W.toStack)
    (ξFP : StackPoints (twoFibreProductStack ν.left birationalOpenMap.left))
    (ξX : StackPoints X.X) (ξS : StackPoints S.X)
    (fJ : StackPoints birationalOpen.X → StackPoints W.W.toStack)
    (hfJcompat : ∀ (T' : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T') birationalOpen.X) (s : T'),
      fJ (dmFiniteTypeProperStacks.pointOfScheme birationalOpen.X T' t s) =
        dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T' (t.vcomp birationalOpenMap.left) s)
    (hfJobj : ∀ (T' : Scheme.{u}) (x : birationalOpen.X.toSchPseudofunctor.obj (.mk (op T'))) (t : T'),
      fJ (StackPoints.ofObj x t) =
        StackPoints.ofObj ((birationalOpenMap.left.app (.mk (op T'))).toFunctor.obj x) t)
    (fFst : StackPoints (twoFibreProductStack ν.left birationalOpenMap.left) → StackPoints S.X)
    (hfFstcompat : ∀ (T' : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T') (twoFibreProductStack ν.left birationalOpenMap.left)) (s : T'),
      fFst (dmFiniteTypeProperStacks.pointOfScheme (twoFibreProductStack ν.left birationalOpenMap.left) T' t s) =
        dmFiniteTypeProperStacks.pointOfScheme S.X T' (t.vcomp (show StackInGroupoids.Hom (twoFibreProductStack ν.left birationalOpenMap.left) S.X from TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ν.left birationalOpenMap.left)) s)
    (hfFstobj : ∀ (T' : Scheme.{u}) (x : (twoFibreProductStack ν.left birationalOpenMap.left).toSchPseudofunctor.obj (.mk (op T'))) (t : T'),
      fFst (StackPoints.ofObj x t) =
        StackPoints.ofObj (((show StackInGroupoids.Hom (twoFibreProductStack ν.left birationalOpenMap.left) S.X from TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ν.left birationalOpenMap.left).app (.mk (op T'))).toFunctor.obj x) t)
    (fSnd : StackPoints (twoFibreProductStack ν.left birationalOpenMap.left) → StackPoints birationalOpen.X)
    (hfSndcompat : ∀ (T' : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T') (twoFibreProductStack ν.left birationalOpenMap.left)) (s : T'),
      fSnd (dmFiniteTypeProperStacks.pointOfScheme (twoFibreProductStack ν.left birationalOpenMap.left) T' t s) =
        dmFiniteTypeProperStacks.pointOfScheme birationalOpen.X T' (t.vcomp (show StackInGroupoids.Hom (twoFibreProductStack ν.left birationalOpenMap.left) birationalOpen.X from TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ν.left birationalOpenMap.left)) s)
    (hfSndobj : ∀ (T' : Scheme.{u}) (x : (twoFibreProductStack ν.left birationalOpenMap.left).toSchPseudofunctor.obj (.mk (op T'))) (t : T'),
      fSnd (StackPoints.ofObj x t) =
        StackPoints.ofObj (((show StackInGroupoids.Hom (twoFibreProductStack ν.left birationalOpenMap.left) birationalOpen.X from TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ν.left birationalOpenMap.left).app (.mk (op T'))).toFunctor.obj x) t)
    (fInv : StackPoints birationalOpen.X → StackPoints (twoFibreProductStack ν.left birationalOpenMap.left))
    (hfInvcompat : ∀ (T' : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T') birationalOpen.X) (s : T'),
      fInv (dmFiniteTypeProperStacks.pointOfScheme birationalOpen.X T' t s) =
        dmFiniteTypeProperStacks.pointOfScheme (twoFibreProductStack ν.left birationalOpenMap.left) T' (t.vcomp (show StackInGroupoids.Hom birationalOpen.X (twoFibreProductStack ν.left birationalOpenMap.left) from (Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ν.left birationalOpenMap.left)).inv)) s)
    (hfInvobj : ∀ (T' : Scheme.{u}) (x : birationalOpen.X.toSchPseudofunctor.obj (.mk (op T'))) (t : T'),
      fInv (StackPoints.ofObj x t) =
        StackPoints.ofObj (((show StackInGroupoids.Hom birationalOpen.X (twoFibreProductStack ν.left birationalOpenMap.left) from (Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ν.left birationalOpenMap.left)).inv).app (.mk (op T'))).toFunctor.obj x) t)
    (fIW : StackPoints W.W.toStack → StackPoints X.X)
    (hfIWcompat : ∀ (T' : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T') W.W.toStack) (s : T'),
      fIW (dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T' t s) =
        dmFiniteTypeProperStacks.pointOfScheme X.X T'
          (t.vcomp (ClosedSubstack.inclusionOver X W.W).left) s)
    (hfIWobj : ∀ (T' : Scheme.{u}) (x : W.W.toStack.toSchPseudofunctor.obj (.mk (op T'))) (t : T'),
      fIW (StackPoints.ofObj x t) =
        StackPoints.ofObj (((ClosedSubstack.inclusionOver X W.W).left.app (.mk (op T'))).toFunctor.obj x) t)
    (fIS : StackPoints sourceWhole.W.toStack → StackPoints S.X)
    (hfIScompat : ∀ (T' : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T') sourceWhole.W.toStack) (s : T'),
      fIS (dmFiniteTypeProperStacks.pointOfScheme sourceWhole.W.toStack T' t s) =
        dmFiniteTypeProperStacks.pointOfScheme S.X T'
          (t.vcomp (ClosedSubstack.inclusionOver S sourceWhole.W).left) s)
    (hfISobj : ∀ (T' : Scheme.{u}) (x : sourceWhole.W.toStack.toSchPseudofunctor.obj (.mk (op T'))) (t : T'),
      fIS (StackPoints.ofObj x t) =
        StackPoints.ofObj (((ClosedSubstack.inclusionOver S sourceWhole.W).left.app (.mk (op T'))).toFunctor.obj x) t)
    (hjrep : representableOpenImmersion W.W.toStack.toSchPseudofunctor
      birationalOpen.X.toSchPseudofunctor birationalOpenMap.left)
    (hfstrep : representableOpenImmersion S.X.toSchPseudofunctor
      (twoFibreProductStack ν.left birationalOpenMap.left).toSchPseudofunctor
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ν.left birationalOpenMap.left))
    (hfJξV : fJ ξV = ξW) (hfSndξFP : fSnd ξFP = ξV)
    (hfFstξFP : fFst ξFP = ξS) (hfInvξV : fInv ξV = ξFP)
    (hfIW_eq : fIW = W.W.pointsMap) (hfIS_eq : fIS = sourceWhole.W.pointsMap)
    (hηT : ηT = genericPoint T)
    (hxV0 : xV0 = (tOpen.app (.mk (op T))).toFunctor.obj (show (schemeStack T).toSchPseudofunctor.obj (.mk (op T)) from ⟨⟨𝟙 T⟩⟩))
    (hxS0 : xS0 = (tS.app (.mk (op T))).toFunctor.obj (show (schemeStack T).toSchPseudofunctor.obj (.mk (op T)) from ⟨⟨𝟙 T⟩⟩))
    (hxFP0 : xFP0 = (cFP.app (.mk (op T))).toFunctor.obj (show (schemeStack T).toSchPseudofunctor.obj (.mk (op T)) from ⟨⟨𝟙 T⟩⟩))
    (hcFP : cFP = (HodgeAtoms.Stack.ofPresheafHom (yoneda.map a)).vcomp tProd)
    (hξV : ξV = StackPoints.ofObj xV0 ηT)
    (hξW : ξW = StackPoints.ofObj ((birationalOpenMap.left.app (.mk (op T))).toFunctor.obj xV0) ηT)
    (hξSW : ξSW = StackPoints.ofObj xS0 ηT)
    (hξFP : ξFP = StackPoints.ofObj xFP0 ηT)
    (hξX : ξX = fIW ξW) (hξS : ξS = fIS ξSW)
    (hfactJ : ∀ (T' : Scheme.{u})
      (y : W.W.toStack.toSchPseudofunctor.obj (.mk (op T'))),
      (∀ t : T', StackPoints.ofObj y t = ξW) →
      ∃ x : birationalOpen.X.toSchPseudofunctor.obj (.mk (op T')),
        Nonempty ((birationalOpenMap.left.app (.mk (op T'))).toFunctor.obj x ≅ y))
    (hfactFst : ∀ (T' : Scheme.{u}) (y : S.X.toSchPseudofunctor.obj (.mk (op T'))),
      (∀ t : T', StackPoints.ofObj y t = ξS) →
      ∃ x : (twoFibreProductStack ν.left birationalOpenMap.left).toSchPseudofunctor.obj (.mk (op T')),
        Nonempty (((show StackInGroupoids.Hom (twoFibreProductStack ν.left birationalOpenMap.left) S.X from TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ν.left birationalOpenMap.left).app (.mk (op T'))).toFunctor.obj x ≅ y))
    (hfJinj : Function.Injective fJ) (hfFstinj : Function.Injective fFst)
    (hξW' : ∀ (T' : Scheme.{u}) (x : W.W.toStack.toSchPseudofunctor.obj (.mk (op T'))),
      (∀ t : T', StackPoints.ofObj
        (((ClosedSubstack.inclusionOver X W.W).left.app (.mk (op T'))).toFunctor.obj x) t =
          ξX) ↔
        ∀ t : T', StackPoints.ofObj x t = ξW)
    (hξS' : ∀ (T' : Scheme.{u})
      (x : sourceWhole.W.toStack.toSchPseudofunctor.obj (.mk (op T'))),
      (∀ t : T', StackPoints.ofObj
        (((ClosedSubstack.inclusionOver S sourceWhole.W).left.app
          (.mk (op T'))).toFunctor.obj x) t = ξS) ↔
        ∀ t : T', StackPoints.ofObj x t = ξSW)
    (hfIW_inj : Function.Injective fIW)
 :
    ∃ (θXS : functionField X.X ξX ≃+* functionField S.X ξS)
      (hxκ : ∀ t : Spec T.functionField, StackPoints.ofObj (((ClosedSubstack.inclusionOver X W.W).left.app (.mk (op (Spec T.functionField)))).toFunctor.obj ((birationalOpenMap.left.app (.mk (op (Spec T.functionField)))).toFunctor.obj ((tOpen.app (.mk (op (Spec T.functionField)))).toFunctor.obj (show (schemeStack T).toSchPseudofunctor.obj (.mk (op (Spec T.functionField))) from ⟨⟨T.fromSpecStalk (genericPoint T)⟩⟩)))) t = ξX) (hxSκ : ∀ t : Spec T.functionField, StackPoints.ofObj (((ClosedSubstack.inclusionOver S sourceWhole.W).left.app (.mk (op (Spec T.functionField)))).toFunctor.obj ((tS.app (.mk (op (Spec T.functionField)))).toFunctor.obj (show (schemeStack T).toSchPseudofunctor.obj (.mk (op (Spec T.functionField))) from ⟨⟨T.fromSpecStalk (genericPoint T)⟩⟩))) t = ξS),
      (∀ s : functionField X.X ξX,
      (θXS s).1 ⟨⟨Spec T.functionField, (((ClosedSubstack.inclusionOver S sourceWhole.W).left.app (.mk (op (Spec T.functionField)))).toFunctor.obj ((tS.app (.mk (op (Spec T.functionField)))).toFunctor.obj (show (schemeStack T).toSchPseudofunctor.obj (.mk (op (Spec T.functionField))) from ⟨⟨T.fromSpecStalk (genericPoint T)⟩⟩)))⟩, inferInstance, hxSκ⟩ =
        s.1 ⟨⟨Spec T.functionField, (((ClosedSubstack.inclusionOver X W.W).left.app (.mk (op (Spec T.functionField)))).toFunctor.obj ((birationalOpenMap.left.app (.mk (op (Spec T.functionField)))).toFunctor.obj ((tOpen.app (.mk (op (Spec T.functionField)))).toFunctor.obj (show (schemeStack T).toSchPseudofunctor.obj (.mk (op (Spec T.functionField))) from ⟨⟨T.fromSpecStalk (genericPoint T)⟩⟩))))⟩, inferInstance, hxκ⟩) := by
  classical
  haveI : AlgebraicGeometry.IsIntegral T := _hT
  haveI : IsDominant i := _hiDom
  haveI : IsDominant g := _hgDom
  subst hηT
  subst hxV0
  subst hxS0
  subst hxFP0
  subst hcFP
  subst hξV
  subst hξW
  subst hξSW
  subst hξFP
  subst hξX
  subst hξS
  let ηT : T := genericPoint T
  let xV0 : birationalOpen.X.toSchPseudofunctor.obj (.mk (op T)) :=
    (tOpen.app (.mk (op T))).toFunctor.obj ⟨⟨𝟙 T⟩⟩
  let xS0 : sourceWhole.W.toStack.toSchPseudofunctor.obj (.mk (op T)) :=
    (tS.app (.mk (op T))).toFunctor.obj ⟨⟨𝟙 T⟩⟩
  let xFP0 : (twoFibreProductStack ν.left birationalOpenMap.left).toSchPseudofunctor.obj
      (.mk (op T)) :=
    (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map a)).vcomp tProd).app
      (.mk (op T))).toFunctor.obj ⟨⟨𝟙 T⟩⟩
  let ξV : StackPoints birationalOpen.X := StackPoints.ofObj xV0 ηT
  let ξW : StackPoints W.W.toStack :=
    StackPoints.ofObj ((birationalOpenMap.left.app (.mk (op T))).toFunctor.obj xV0) ηT
  let ξSW : StackPoints sourceWhole.W.toStack := StackPoints.ofObj xS0 ηT
  let cFP : StackInGroupoids.Hom (schemeStack T)
      (twoFibreProductStack ν.left birationalOpenMap.left) :=
    (HodgeAtoms.Stack.ofPresheafHom (yoneda.map a)).vcomp tProd
  let ξFP : StackPoints (twoFibreProductStack ν.left birationalOpenMap.left) :=
    StackPoints.ofObj xFP0 ηT
  let ξX : StackPoints X.X := fIW ξW
  let ξS : StackPoints S.X := fIS ξSW
  let eqv := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence
    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ν.left birationalOpenMap.left)
  let secJ : ∀ (T' : Scheme.{u})
      (y : W.W.toStack.toSchPseudofunctor.obj (.mk (op T'))),
      AlgebraicGeometry.IsReduced T' → (∀ t : T', StackPoints.ofObj y t = ξW) →
      birationalOpen.X.toSchPseudofunctor.obj (.mk (op T')) :=
    fun T' y _ hy => Classical.choose (hfactJ T' y hy)
  let secFst : ∀ (T' : Scheme.{u}) (y : S.X.toSchPseudofunctor.obj (.mk (op T'))),
      AlgebraicGeometry.IsReduced T' → (∀ t : T', StackPoints.ofObj y t = ξS) →
      (twoFibreProductStack ν.left birationalOpenMap.left).toSchPseudofunctor.obj
        (.mk (op T')) :=
    fun T' y _ hy => Classical.choose (hfactFst T' y hy)
  let secW : ∀ (T' : Scheme.{u}) (y : X.X.toSchPseudofunctor.obj (.mk (op T'))),
      AlgebraicGeometry.IsReduced T' → (∀ t : T', StackPoints.ofObj y t = ξX) →
      W.W.toStack.toSchPseudofunctor.obj (.mk (op T')) := fun T' y hred hy =>
    ⟨y, by
      haveI := hred
      exact ClosedSubstack.mem_of_isReduced_of_points W.W y (fun s => ⟨ξW, by
        rw [← hfIW_eq]
        exact (hy s).symm⟩)⟩
  let secS : ∀ (T' : Scheme.{u}) (y : S.X.toSchPseudofunctor.obj (.mk (op T'))),
      AlgebraicGeometry.IsReduced T' → (∀ t : T', StackPoints.ofObj y t = ξS) →
      sourceWhole.W.toStack.toSchPseudofunctor.obj (.mk (op T')) := fun T' y hred hy =>
    ⟨y, by
      haveI := hred
      exact ClosedSubstack.mem_of_isReduced_of_points sourceWhole.W y (fun s => ⟨ξSW, by
        rw [← hfIS_eq]
        exact (hy s).symm⟩)⟩
  let secInv : ∀ (T' : Scheme.{u})
      (y : birationalOpen.X.toSchPseudofunctor.obj (.mk (op T'))),
      AlgebraicGeometry.IsReduced T' → (∀ t : T', StackPoints.ofObj y t = ξV) →
      (twoFibreProductStack ν.left birationalOpenMap.left).toSchPseudofunctor.obj
        (.mk (op T')) :=
    fun T' y _ _ => (eqv.inv.app (.mk (op T'))).toFunctor.obj y
  let θclosed := functionFieldEquiv_of_section
    (ClosedSubstack.inclusionOver X W.W).left ξW ξX secW hξW'
    (fun T' y _ _ => ⟨Iso.refl _⟩)
    (fun g y _ _ _ => ⟨Iso.refl _⟩)
    (fun {T'} {a b} {y} α β => ⟨(W.W.objects.prop (.mk (op T'))).fullyFaithfulι.preimageIso
      (Classical.choice α ≪≫ (Classical.choice β).symm)⟩)
    (fun T' x _ _ => ⟨Iso.refl _⟩)
  have hξJ' : ∀ (T' : Scheme.{u})
      (x : birationalOpen.X.toSchPseudofunctor.obj (.mk (op T'))),
      (∀ t : T', StackPoints.ofObj
        ((birationalOpenMap.left.app (.mk (op T'))).toFunctor.obj x) t = ξW) ↔
        ∀ t : T', StackPoints.ofObj x t = ξV := fun T' x =>
    ⟨fun h t => hfJinj (((hfJobj T' x t).trans (h t)).trans hfJξV.symm), fun h t =>
      ((hfJobj T' x t).symm.trans (congrArg fJ (h t))).trans hfJξV⟩
  have hsec_pullJ : ∀ {T' T'' : Scheme.{u}} (g : T'' ⟶ T')
      (y : W.W.toStack.toSchPseudofunctor.obj (.mk (op T'))) (hred : AlgebraicGeometry.IsReduced T')
      (hred' : AlgebraicGeometry.IsReduced T'') (hy : ∀ t : T', StackPoints.ofObj y t = ξW),
      Nonempty ((birationalOpen.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
          (secJ T' y hred hy) ≅
        secJ T'' ((W.W.toStack.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj y) hred'
          (fun t => (stackPoints_ofObj_map g y t).trans (hy (g t)))) := by
    intro T' T'' g y hred hred' hy
    exact nonempty_iso_of_openImmersion_lifts birationalOpenMap.left hjrep
      ((Cat.Hom.toNatIso (birationalOpenMap.left.naturality g.op.toLoc)).app
        (secJ T' y hred hy) ≪≫
        ((W.W.toStack.toSchPseudofunctor.map g.op.toLoc).toFunctor.mapIso
          (Classical.choice (Classical.choose_spec (hfactJ T' y hy)))))
      (Classical.choice (Classical.choose_spec (hfactJ T'' _
        (fun t => (stackPoints_ofObj_map g y t).trans (hy (g t))))))
  have hsecφJ : ∀ (T' : Scheme.{u})
      (x : birationalOpen.X.toSchPseudofunctor.obj (.mk (op T')))
      (hred : AlgebraicGeometry.IsReduced T') (hx : ∀ t : T', StackPoints.ofObj x t = ξV),
      Nonempty (secJ T' ((birationalOpenMap.left.app (.mk (op T'))).toFunctor.obj x) hred
        ((hξJ' T' x).mpr hx) ≅ x) :=
    fun T' x hred hx => nonempty_iso_of_openImmersion_lifts _ hjrep
      (Classical.choice (Classical.choose_spec (hfactJ T' _ ((hξJ' T' x).mpr hx))))
      (Iso.refl _)
  let θopenJ := functionFieldEquiv_of_section birationalOpenMap.left ξV ξW secJ hξJ'
    (fun T' y hred hy => Classical.choose_spec (hfactJ T' y hy)) hsec_pullJ
    (fun {T'} {a b} {y} α β => nonempty_iso_of_openImmersion_lifts _ hjrep
      (Classical.choice α) (Classical.choice β)) hsecφJ
  have hξEqv : ∀ (T' : Scheme.{u})
      (z : (twoFibreProductStack ν.left birationalOpenMap.left).toSchPseudofunctor.obj
        (.mk (op T'))),
      (∀ t : T', StackPoints.ofObj
        (((show StackInGroupoids.Hom
            (twoFibreProductStack ν.left birationalOpenMap.left) birationalOpen.X from
            TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ν.left
              birationalOpenMap.left).app (.mk (op T'))).toFunctor.obj z) t = ξV) ↔
        ∀ t : T', StackPoints.ofObj z t = ξFP := fun T' z =>
    ⟨fun h t => by
      have e1 : StackPoints.ofObj ((eqv.inv.app (.mk (op T'))).toFunctor.obj
          (((show StackInGroupoids.Hom
              (twoFibreProductStack ν.left birationalOpenMap.left) birationalOpen.X from
              TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ν.left
                birationalOpenMap.left).app (.mk (op T'))).toFunctor.obj z)) t =
          StackPoints.ofObj z t :=
        (stackPoints_ofObj_iso
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eqv.unit
            (.mk (op T')))).app z) t).symm
      have e2 : fInv (StackPoints.ofObj
          (((show StackInGroupoids.Hom
              (twoFibreProductStack ν.left birationalOpenMap.left) birationalOpen.X from
              TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ν.left
                birationalOpenMap.left).app (.mk (op T'))).toFunctor.obj z) t) =
          fInv ξV := congrArg fInv (h t)
      rw [hfInvobj, hfInvξV] at e2
      exact e1.symm.trans e2, fun h t => by
      rw [← hfSndobj]; exact (congrArg fSnd (h t)).trans hfSndξFP⟩
  let θequiv := functionFieldEquiv_of_section
    (show StackInGroupoids.Hom (twoFibreProductStack ν.left birationalOpenMap.left)
      birationalOpen.X from
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ν.left birationalOpenMap.left)
    ξFP ξV secInv hξEqv
    (fun T' y _ _ => ⟨(Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eqv.counit
      (.mk (op T')))).app y⟩)
    (fun g y _ _ _ => ⟨((Cat.Hom.toNatIso (eqv.inv.naturality g.op.toLoc)).app y).symm⟩)
    (fun {T'} {a b} {y} α β => ⟨(Cat.Hom.toNatIso
        (Pseudofunctor.StrongTrans.isoApp eqv.unit (.mk (op T')))).app a ≪≫
      (eqv.inv.app (.mk (op T'))).toFunctor.mapIso
        (Classical.choice α ≪≫ (Classical.choice β).symm) ≪≫
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eqv.unit
        (.mk (op T')))).app b).symm⟩)
    (fun T' x _ _ => ⟨((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eqv.unit
      (.mk (op T')))).app x).symm⟩)
  have hξFst' : ∀ (T' : Scheme.{u})
      (z : (twoFibreProductStack ν.left birationalOpenMap.left).toSchPseudofunctor.obj
        (.mk (op T'))),
      (∀ t : T', StackPoints.ofObj
        (((show StackInGroupoids.Hom
            (twoFibreProductStack ν.left birationalOpenMap.left) S.X from
            TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ν.left
              birationalOpenMap.left).app (.mk (op T'))).toFunctor.obj z) t = ξS) ↔
        ∀ t : T', StackPoints.ofObj z t = ξFP := fun T' z =>
    ⟨fun h t => hfFstinj (((hfFstobj T' z t).trans (h t)).trans hfFstξFP.symm),
      fun h t => ((hfFstobj T' z t).symm.trans (congrArg fFst (h t))).trans hfFstξFP⟩
  have hsec_pullFst : ∀ {T' T'' : Scheme.{u}} (g : T'' ⟶ T')
      (y : S.X.toSchPseudofunctor.obj (.mk (op T'))) (hred : AlgebraicGeometry.IsReduced T')
      (hred' : AlgebraicGeometry.IsReduced T'') (hy : ∀ t : T', StackPoints.ofObj y t = ξS),
      Nonempty (((twoFibreProductStack ν.left birationalOpenMap.left).toSchPseudofunctor.map
            g.op.toLoc).toFunctor.obj (secFst T' y hred hy) ≅
        secFst T'' ((S.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj y) hred'
          (fun t => (stackPoints_ofObj_map g y t).trans (hy (g t)))) := by
    intro T' T'' g y hred hred' hy
    exact nonempty_iso_of_openImmersion_lifts _ hfstrep
      ((Cat.Hom.toNatIso
        ((show StackInGroupoids.Hom (twoFibreProductStack ν.left birationalOpenMap.left)
          S.X from TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ν.left
            birationalOpenMap.left).naturality g.op.toLoc)).app
        (secFst T' y hred hy) ≪≫
        ((S.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.mapIso
          (Classical.choice (Classical.choose_spec (hfactFst T' y hy)))))
      (Classical.choice (Classical.choose_spec (hfactFst T'' _
        (fun t => (stackPoints_ofObj_map g y t).trans (hy (g t))))))
  have hsecφFst : ∀ (T' : Scheme.{u})
      (z : (twoFibreProductStack ν.left birationalOpenMap.left).toSchPseudofunctor.obj
        (.mk (op T')))
      (hred : AlgebraicGeometry.IsReduced T') (hz : ∀ t : T', StackPoints.ofObj z t = ξFP),
      Nonempty (secFst T'
        (((show StackInGroupoids.Hom
            (twoFibreProductStack ν.left birationalOpenMap.left) S.X from
            TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ν.left
              birationalOpenMap.left).app (.mk (op T'))).toFunctor.obj z) hred
        ((hξFst' T' z).mpr hz) ≅ z) :=
    fun T' z hred hz => nonempty_iso_of_openImmersion_lifts _ hfstrep
      (Classical.choice (Classical.choose_spec (hfactFst T' _ ((hξFst' T' z).mpr hz))))
      (Iso.refl _)
  let θopenFst := functionFieldEquiv_of_section
    (show StackInGroupoids.Hom (twoFibreProductStack ν.left birationalOpenMap.left) S.X from
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ν.left birationalOpenMap.left)
    ξFP ξS secFst hξFst'
    (fun T' y hred hy => Classical.choose_spec (hfactFst T' y hy)) hsec_pullFst
    (fun {T'} {a b} {y} α β => nonempty_iso_of_openImmersion_lifts _ hfstrep
      (Classical.choice α) (Classical.choice β)) hsecφFst
  let θXS := θclosed.trans (θopenJ.trans (θequiv.trans θopenFst.symm))
  let xVκ : birationalOpen.X.toSchPseudofunctor.obj (.mk (op (Spec T.functionField))) :=
    (tOpen.app (.mk (op (Spec T.functionField)))).toFunctor.obj ⟨⟨T.fromSpecStalk ηT⟩⟩
  let xWκ : W.W.toStack.toSchPseudofunctor.obj (.mk (op (Spec T.functionField))) :=
    (birationalOpenMap.left.app (.mk (op (Spec T.functionField)))).toFunctor.obj xVκ
  let xSκ : sourceWhole.W.toStack.toSchPseudofunctor.obj (.mk (op (Spec T.functionField))) :=
    (tS.app (.mk (op (Spec T.functionField)))).toFunctor.obj ⟨⟨T.fromSpecStalk ηT⟩⟩
  let xFPκ : (twoFibreProductStack ν.left birationalOpenMap.left).toSchPseudofunctor.obj
      (.mk (op (Spec T.functionField))) :=
    (tProd.app (.mk (op (Spec T.functionField)))).toFunctor.obj
      ⟨⟨T.fromSpecStalk ηT ≫ a⟩⟩
  have hxκ : ∀ t : Spec T.functionField,
      StackPoints.ofObj (((ClosedSubstack.inclusionOver X W.W).left.app
        (.mk (op (Spec T.functionField)))).toFunctor.obj xWκ) t = ξX := fun t =>
    (denseOpenChartGenericPointRepresents
      ((tOpen.vcomp birationalOpenMap.left).vcomp
        (ClosedSubstack.inclusionOver X W.W).left) t).trans (by
      rw [StackPoints.ofScheme_eq_ofObj]
      exact (hfIWobj T _ ηT).symm)
  have hxSκ : ∀ t : Spec T.functionField,
      StackPoints.ofObj (((ClosedSubstack.inclusionOver S sourceWhole.W).left.app
        (.mk (op (Spec T.functionField)))).toFunctor.obj xSκ) t = ξS := fun t =>
    (denseOpenChartGenericPointRepresents
      (tS.vcomp (ClosedSubstack.inclusionOver S sourceWhole.W).left) t).trans (by
      rw [StackPoints.ofScheme_eq_ofObj]
      exact (hfISobj T _ ηT).symm)
  have hxVκ : ∀ t : Spec T.functionField, StackPoints.ofObj xVκ t = ξV := fun t =>
    (denseOpenChartGenericPointRepresents tOpen t).trans (by
      rw [StackPoints.ofScheme_eq_ofObj])
  have hxFPκ : ∀ t : Spec T.functionField, StackPoints.ofObj xFPκ t = ξFP := fun t =>
    (denseOpenChartGenericPointRepresents cFP t).trans (by
      rw [StackPoints.ofScheme_eq_ofObj]
      rfl)
  have hisoFstκ : secFst (Spec T.functionField)
        (((ClosedSubstack.inclusionOver S sourceWhole.W).left.app
          (.mk (op (Spec T.functionField)))).toFunctor.obj xSκ) inferInstance hxSκ ≅
      xFPκ :=
    Classical.choice (nonempty_iso_of_openImmersion_lifts _ hfstrep
      (Classical.choice (Classical.choose_spec (hfactFst _ _ hxSκ)))
      ((asIso (((Classical.choice _hm2).app
        (.mk (op (Spec T.functionField)))).toNatTrans.app
        ⟨⟨T.fromSpecStalk ηT⟩⟩)).symm))
  have hisoSndκ := asIso (((Classical.choice _hm1).app
      (.mk (op (Spec T.functionField)))).toNatTrans.app ⟨⟨T.fromSpecStalk ηT⟩⟩)
  have hθvalc : ∀ s : functionField X.X ξX,
      (θXS s).1 ⟨⟨Spec T.functionField,
        (((ClosedSubstack.inclusionOver S sourceWhole.W).left.app
          (.mk (op (Spec T.functionField)))).toFunctor.obj xSκ)⟩, inferInstance, hxSκ⟩ =
        s.1 ⟨⟨Spec T.functionField,
          (((ClosedSubstack.inclusionOver X W.W).left.app
            (.mk (op (Spec T.functionField)))).toFunctor.obj xWκ)⟩, inferInstance, hxκ⟩ := by
    intro s
    have hsecpts : ∀ t : Spec T.functionField,
        StackPoints.ofObj (secFst (Spec T.functionField)
          (((ClosedSubstack.inclusionOver S sourceWhole.W).left.app
            (.mk (op (Spec T.functionField)))).toFunctor.obj xSκ) inferInstance hxSκ) t =
          ξFP :=
      (hξFst' _ _).mp (fun t => (stackPoints_ofObj_iso
        (Classical.choice (Classical.choose_spec (hfactFst _ _ hxSκ))) t).trans (hxSκ t))
    have hsndpts : ∀ t : Spec T.functionField,
        StackPoints.ofObj (((show StackInGroupoids.Hom
            (twoFibreProductStack ν.left birationalOpenMap.left) birationalOpen.X from
            TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ν.left
              birationalOpenMap.left).app (.mk (op (Spec T.functionField)))).toFunctor.obj
            xFPκ) t = ξV :=
      fun t => (stackPoints_ofObj_iso hisoSndκ t).trans (hxVκ t)
    have step1 : (θequiv (θopenJ (θclosed s))).1
          ⟨⟨Spec T.functionField, secFst (Spec T.functionField)
            (((ClosedSubstack.inclusionOver S sourceWhole.W).left.app
              (.mk (op (Spec T.functionField)))).toFunctor.obj xSκ)
            inferInstance hxSκ⟩, inferInstance, hsecpts⟩ =
        (θequiv (θopenJ (θclosed s))).1
          ⟨⟨Spec T.functionField, xFPκ⟩, inferInstance, hxFPκ⟩ := by
      have h := (mem_functionField_iff _ _ _).mp
        (θequiv (θopenJ (θclosed s))).2
        ⟨⟨Spec T.functionField, xFPκ⟩, inferInstance, hxFPκ⟩
        ⟨⟨Spec T.functionField, secFst (Spec T.functionField)
          (((ClosedSubstack.inclusionOver S sourceWhole.W).left.app
            (.mk (op (Spec T.functionField)))).toFunctor.obj xSκ)
          inferInstance hxSκ⟩, inferInstance, hsecpts⟩
        (𝟙 (Spec T.functionField))
        ⟨hisoFstκ ≪≫ ((Cat.Hom.toNatIso
          ((twoFibreProductStack ν.left birationalOpenMap.left).toSchPseudofunctor.mapId
            _)).app _).symm⟩
      rw [h]
      exact CategoryTheory.id_apply _
    have step2 : (θopenJ (θclosed s)).1
          ⟨⟨Spec T.functionField,
            (((show StackInGroupoids.Hom
                (twoFibreProductStack ν.left birationalOpenMap.left) birationalOpen.X from
                TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ν.left
                  birationalOpenMap.left).app
              (.mk (op (Spec T.functionField)))).toFunctor.obj xFPκ)⟩,
            inferInstance, hsndpts⟩ =
        (θopenJ (θclosed s)).1
          ⟨⟨Spec T.functionField, xVκ⟩, inferInstance, hxVκ⟩ := by
      have h := (mem_functionField_iff _ _ _).mp
        (θopenJ (θclosed s)).2
        ⟨⟨Spec T.functionField, xVκ⟩, inferInstance, hxVκ⟩
        ⟨⟨Spec T.functionField,
            (((show StackInGroupoids.Hom
                (twoFibreProductStack ν.left birationalOpenMap.left) birationalOpen.X from
                TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ν.left
                  birationalOpenMap.left).app
              (.mk (op (Spec T.functionField)))).toFunctor.obj xFPκ)⟩,
            inferInstance, hsndpts⟩
        (𝟙 (Spec T.functionField))
        ⟨hisoSndκ ≪≫ ((Cat.Hom.toNatIso
          (birationalOpen.X.toSchPseudofunctor.mapId _)).app _).symm⟩
      rw [h]
      exact CategoryTheory.id_apply _
    calc (θXS s).1 ⟨⟨Spec T.functionField,
          (((ClosedSubstack.inclusionOver S sourceWhole.W).left.app
            (.mk (op (Spec T.functionField)))).toFunctor.obj xSκ)⟩, inferInstance, hxSκ⟩
        = (θequiv (θopenJ (θclosed s))).1
            ⟨⟨Spec T.functionField, secFst (Spec T.functionField)
              (((ClosedSubstack.inclusionOver S sourceWhole.W).left.app
                (.mk (op (Spec T.functionField)))).toFunctor.obj xSκ)
              inferInstance hxSκ⟩, inferInstance, hsecpts⟩ := rfl
      _ = (θequiv (θopenJ (θclosed s))).1
            ⟨⟨Spec T.functionField, xFPκ⟩, inferInstance, hxFPκ⟩ := step1
      _ = (θopenJ (θclosed s)).1
            ⟨⟨Spec T.functionField,
              (((show StackInGroupoids.Hom
                  (twoFibreProductStack ν.left birationalOpenMap.left) birationalOpen.X from
                  TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ν.left
                    birationalOpenMap.left).app
                (.mk (op (Spec T.functionField)))).toFunctor.obj xFPκ)⟩,
              inferInstance, hsndpts⟩ := rfl
      _ = (θopenJ (θclosed s)).1
            ⟨⟨Spec T.functionField, xVκ⟩, inferInstance, hxVκ⟩ := step2
      _ = (θclosed s).1
            ⟨⟨Spec T.functionField, xWκ⟩, inferInstance, fun t =>
              hfIW_inj ((hfIWobj _ xWκ t).trans (hxκ t))⟩ := rfl
      _ = s.1 ⟨⟨Spec T.functionField,
            (((ClosedSubstack.inclusionOver X W.W).left.app
              (.mk (op (Spec T.functionField)))).toFunctor.obj xWκ)⟩,
            inferInstance, hxκ⟩ := rfl
  exact ⟨θXS, hxκ, hxSκ, hθvalc⟩

private lemma exists_fieldIso_aux5 {B : Scheme.{u}} [B.IsSeparated]
    [CompactSpace B] [IsLocallyNoetherian B]
    (X : StackOver B) (W : IntegralClosedSubstack X)
    (S : StackOver B) (sourceWhole : IntegralClosedSubstack S)
    (source_is_whole : sourceWhole.W.objects.prop = ⊤)
    (ν : StackOver.Hom S (W.W.toStackOver X))
    (birationalOpen : StackOver B)
    (birationalOpenMap : StackOver.Hom birationalOpen (W.W.toStackOver X))
    (birationalOpenImmersion : dmStackOpenImmersion (W.W.toStackOver X) birationalOpen birationalOpenMap)
    (birationalDense :
      (letI : TopologicalSpace (dmFiniteTypeProperStacks.points birationalOpen.X) :=
        dmFiniteTypeProperStacks.pointsTopology birationalOpen.X
      letI : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
        dmFiniteTypeProperStacks.pointsTopology W.W.toStack
      ∃ f : dmFiniteTypeProperStacks.points birationalOpen.X →
          dmFiniteTypeProperStacks.points W.W.toStack,
        Continuous f ∧
          (∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) birationalOpen.X) (s : T),
            f (dmFiniteTypeProperStacks.pointOfScheme birationalOpen.X T t s) =
              dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T
                (t.vcomp birationalOpenMap.left) s) ∧
          DenseRange f))
    (birationalProjectionEquivalence : ∀ b : Scheme.{u}ᵒᵖ,
      ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ν.left birationalOpenMap.left).app ⟨b⟩).toFunctor.IsEquivalence)
    [AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen X W).2.2.1]
    [AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen S sourceWhole).2.2.1]
    (U T : Scheme.{u}) (a : T ⟶ U)
    (i : T ⟶ (selectedCoarseDenseAffineOpen S sourceWhole).2.2.1)
    (g : T ⟶ (selectedCoarseDenseAffineOpen X W).2.2.1)
    (_hT : AlgebraicGeometry.IsIntegral T) (_hiDom : IsDominant i) (_hgDom : IsDominant g)
    (tProd : (schemeStack U).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} ν.left birationalOpenMap.left))
    (_hEt : IsRepresentableWith (HoldsViaSome @Etale) tProd)
    (_hSurj : IsRepresentableWith (HoldsViaSome @Surjective) tProd)
    (tOpen : StackInGroupoids.Hom (schemeStack T) birationalOpen.X)
    (tS : StackInGroupoids.Hom (schemeStack T) sourceWhole.W.toStack)
    (_hEtOpen : IsRepresentableWith (HoldsViaSome @Etale) tOpen)
    (_hEtS : IsRepresentableWith (HoldsViaSome @Etale) tS)
    (_hm1 : Nonempty (Pseudofunctor.StrongTrans.Modification
        ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map a)).vcomp
          (tProd.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ν.left birationalOpenMap.left))) tOpen))
    (_hm2 : Nonempty (Pseudofunctor.StrongTrans.Modification
        (tS.vcomp (ClosedSubstack.inclusionOver S sourceWhole.W).left)
        ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map a)).vcomp
          (tProd.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ν.left birationalOpenMap.left)))))
    (_hm3 : Nonempty (Pseudofunctor.StrongTrans.Modification
        (tOpen.vcomp (birationalOpenMap.left.vcomp
          (selectedCoarseDenseAffineOpen X W).2.1.left))
        (HodgeAtoms.Stack.ofPresheafHom
          (yoneda.map g ≫ (selectedCoarseDenseAffineOpen X W).2.2.2.1))))
    (_hm4 : Nonempty (Pseudofunctor.StrongTrans.Modification
        (tS.vcomp (selectedCoarseDenseAffineOpen S sourceWhole).2.1.left)
        (HodgeAtoms.Stack.ofPresheafHom
          (yoneda.map i ≫ (selectedCoarseDenseAffineOpen S sourceWhole).2.2.2.1))))
    [∀ a : LocallyDiscrete Scheme.{u}ᵒᵖ,
      (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ν.left birationalOpenMap.left).app a).toFunctor.IsEquivalence)]
    (ηT : T) (xV0 : birationalOpen.X.toSchPseudofunctor.obj (.mk (op T)))
    (xS0 : sourceWhole.W.toStack.toSchPseudofunctor.obj (.mk (op T)))
    (xFP0 : (twoFibreProductStack ν.left birationalOpenMap.left).toSchPseudofunctor.obj (.mk (op T)))
    (cFP : StackInGroupoids.Hom (schemeStack T) (twoFibreProductStack ν.left birationalOpenMap.left))
    (ξV : StackPoints birationalOpen.X) (ξW : StackPoints W.W.toStack)
    (ξSW : StackPoints sourceWhole.W.toStack)
    (ξFP : StackPoints (twoFibreProductStack ν.left birationalOpenMap.left))
    (ξX : StackPoints X.X) (ξS : StackPoints S.X)
    (fJ : StackPoints birationalOpen.X → StackPoints W.W.toStack)
    (hfJcompat : ∀ (T' : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T') birationalOpen.X) (s : T'),
      fJ (dmFiniteTypeProperStacks.pointOfScheme birationalOpen.X T' t s) =
        dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T' (t.vcomp birationalOpenMap.left) s)
    (hfJobj : ∀ (T' : Scheme.{u}) (x : birationalOpen.X.toSchPseudofunctor.obj (.mk (op T'))) (t : T'),
      fJ (StackPoints.ofObj x t) =
        StackPoints.ofObj ((birationalOpenMap.left.app (.mk (op T'))).toFunctor.obj x) t)
    (fFst : StackPoints (twoFibreProductStack ν.left birationalOpenMap.left) → StackPoints S.X)
    (hfFstcompat : ∀ (T' : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T') (twoFibreProductStack ν.left birationalOpenMap.left)) (s : T'),
      fFst (dmFiniteTypeProperStacks.pointOfScheme (twoFibreProductStack ν.left birationalOpenMap.left) T' t s) =
        dmFiniteTypeProperStacks.pointOfScheme S.X T' (t.vcomp (show StackInGroupoids.Hom (twoFibreProductStack ν.left birationalOpenMap.left) S.X from TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ν.left birationalOpenMap.left)) s)
    (hfFstobj : ∀ (T' : Scheme.{u}) (x : (twoFibreProductStack ν.left birationalOpenMap.left).toSchPseudofunctor.obj (.mk (op T'))) (t : T'),
      fFst (StackPoints.ofObj x t) =
        StackPoints.ofObj (((show StackInGroupoids.Hom (twoFibreProductStack ν.left birationalOpenMap.left) S.X from TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ν.left birationalOpenMap.left).app (.mk (op T'))).toFunctor.obj x) t)
    (fSnd : StackPoints (twoFibreProductStack ν.left birationalOpenMap.left) → StackPoints birationalOpen.X)
    (hfSndcompat : ∀ (T' : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T') (twoFibreProductStack ν.left birationalOpenMap.left)) (s : T'),
      fSnd (dmFiniteTypeProperStacks.pointOfScheme (twoFibreProductStack ν.left birationalOpenMap.left) T' t s) =
        dmFiniteTypeProperStacks.pointOfScheme birationalOpen.X T' (t.vcomp (show StackInGroupoids.Hom (twoFibreProductStack ν.left birationalOpenMap.left) birationalOpen.X from TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ν.left birationalOpenMap.left)) s)
    (hfSndobj : ∀ (T' : Scheme.{u}) (x : (twoFibreProductStack ν.left birationalOpenMap.left).toSchPseudofunctor.obj (.mk (op T'))) (t : T'),
      fSnd (StackPoints.ofObj x t) =
        StackPoints.ofObj (((show StackInGroupoids.Hom (twoFibreProductStack ν.left birationalOpenMap.left) birationalOpen.X from TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ν.left birationalOpenMap.left).app (.mk (op T'))).toFunctor.obj x) t)
    (fInv : StackPoints birationalOpen.X → StackPoints (twoFibreProductStack ν.left birationalOpenMap.left))
    (hfInvcompat : ∀ (T' : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T') birationalOpen.X) (s : T'),
      fInv (dmFiniteTypeProperStacks.pointOfScheme birationalOpen.X T' t s) =
        dmFiniteTypeProperStacks.pointOfScheme (twoFibreProductStack ν.left birationalOpenMap.left) T' (t.vcomp (show StackInGroupoids.Hom birationalOpen.X (twoFibreProductStack ν.left birationalOpenMap.left) from (Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ν.left birationalOpenMap.left)).inv)) s)
    (hfInvobj : ∀ (T' : Scheme.{u}) (x : birationalOpen.X.toSchPseudofunctor.obj (.mk (op T'))) (t : T'),
      fInv (StackPoints.ofObj x t) =
        StackPoints.ofObj (((show StackInGroupoids.Hom birationalOpen.X (twoFibreProductStack ν.left birationalOpenMap.left) from (Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ν.left birationalOpenMap.left)).inv).app (.mk (op T'))).toFunctor.obj x) t)
    (fIW : StackPoints W.W.toStack → StackPoints X.X)
    (hfIWcompat : ∀ (T' : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T') W.W.toStack) (s : T'),
      fIW (dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T' t s) =
        dmFiniteTypeProperStacks.pointOfScheme X.X T'
          (t.vcomp (ClosedSubstack.inclusionOver X W.W).left) s)
    (hfIWobj : ∀ (T' : Scheme.{u}) (x : W.W.toStack.toSchPseudofunctor.obj (.mk (op T'))) (t : T'),
      fIW (StackPoints.ofObj x t) =
        StackPoints.ofObj (((ClosedSubstack.inclusionOver X W.W).left.app (.mk (op T'))).toFunctor.obj x) t)
    (fIS : StackPoints sourceWhole.W.toStack → StackPoints S.X)
    (hfIScompat : ∀ (T' : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T') sourceWhole.W.toStack) (s : T'),
      fIS (dmFiniteTypeProperStacks.pointOfScheme sourceWhole.W.toStack T' t s) =
        dmFiniteTypeProperStacks.pointOfScheme S.X T'
          (t.vcomp (ClosedSubstack.inclusionOver S sourceWhole.W).left) s)
    (hfISobj : ∀ (T' : Scheme.{u}) (x : sourceWhole.W.toStack.toSchPseudofunctor.obj (.mk (op T'))) (t : T'),
      fIS (StackPoints.ofObj x t) =
        StackPoints.ofObj (((ClosedSubstack.inclusionOver S sourceWhole.W).left.app (.mk (op T'))).toFunctor.obj x) t)
    (hjrep : representableOpenImmersion W.W.toStack.toSchPseudofunctor
      birationalOpen.X.toSchPseudofunctor birationalOpenMap.left)
    (hfstrep : representableOpenImmersion S.X.toSchPseudofunctor
      (twoFibreProductStack ν.left birationalOpenMap.left).toSchPseudofunctor
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ν.left birationalOpenMap.left))
    (hfJξV : fJ ξV = ξW) (hfSndξFP : fSnd ξFP = ξV)
    (hfFstξFP : fFst ξFP = ξS) (hfInvξV : fInv ξV = ξFP)
    (hfIW_eq : fIW = W.W.pointsMap) (hfIS_eq : fIS = sourceWhole.W.pointsMap)
    (hηT : ηT = genericPoint T)
    (hxV0 : xV0 = (tOpen.app (.mk (op T))).toFunctor.obj (show (schemeStack T).toSchPseudofunctor.obj (.mk (op T)) from ⟨⟨𝟙 T⟩⟩))
    (hxS0 : xS0 = (tS.app (.mk (op T))).toFunctor.obj (show (schemeStack T).toSchPseudofunctor.obj (.mk (op T)) from ⟨⟨𝟙 T⟩⟩))
    (hxFP0 : xFP0 = (cFP.app (.mk (op T))).toFunctor.obj (show (schemeStack T).toSchPseudofunctor.obj (.mk (op T)) from ⟨⟨𝟙 T⟩⟩))
    (hcFP : cFP = (HodgeAtoms.Stack.ofPresheafHom (yoneda.map a)).vcomp tProd)
    (hξV : ξV = StackPoints.ofObj xV0 ηT)
    (hξW : ξW = StackPoints.ofObj ((birationalOpenMap.left.app (.mk (op T))).toFunctor.obj xV0) ηT)
    (hξSW : ξSW = StackPoints.ofObj xS0 ηT)
    (hξFP : ξFP = StackPoints.ofObj xFP0 ηT)
    (hξX : ξX = fIW ξW) (hξS : ξS = fIS ξSW)
    (θXS : functionField X.X ξX ≃+* functionField S.X ξS)
    (hxκ : ∀ t : Spec T.functionField, StackPoints.ofObj (((ClosedSubstack.inclusionOver X W.W).left.app (.mk (op (Spec T.functionField)))).toFunctor.obj ((birationalOpenMap.left.app (.mk (op (Spec T.functionField)))).toFunctor.obj ((tOpen.app (.mk (op (Spec T.functionField)))).toFunctor.obj (show (schemeStack T).toSchPseudofunctor.obj (.mk (op (Spec T.functionField))) from ⟨⟨T.fromSpecStalk (genericPoint T)⟩⟩)))) t = ξX) (hxSκ : ∀ t : Spec T.functionField, StackPoints.ofObj (((ClosedSubstack.inclusionOver S sourceWhole.W).left.app (.mk (op (Spec T.functionField)))).toFunctor.obj ((tS.app (.mk (op (Spec T.functionField)))).toFunctor.obj (show (schemeStack T).toSchPseudofunctor.obj (.mk (op (Spec T.functionField))) from ⟨⟨T.fromSpecStalk (genericPoint T)⟩⟩))) t = ξS)
    (hθvalc : ∀ s : functionField X.X ξX,
      (θXS s).1 ⟨⟨Spec T.functionField, (((ClosedSubstack.inclusionOver S sourceWhole.W).left.app (.mk (op (Spec T.functionField)))).toFunctor.obj ((tS.app (.mk (op (Spec T.functionField)))).toFunctor.obj (show (schemeStack T).toSchPseudofunctor.obj (.mk (op (Spec T.functionField))) from ⟨⟨T.fromSpecStalk (genericPoint T)⟩⟩)))⟩, inferInstance, hxSκ⟩ =
        s.1 ⟨⟨Spec T.functionField, (((ClosedSubstack.inclusionOver X W.W).left.app (.mk (op (Spec T.functionField)))).toFunctor.obj ((birationalOpenMap.left.app (.mk (op (Spec T.functionField)))).toFunctor.obj ((tOpen.app (.mk (op (Spec T.functionField)))).toFunctor.obj (show (schemeStack T).toSchPseudofunctor.obj (.mk (op (Spec T.functionField))) from ⟨⟨T.fromSpecStalk (genericPoint T)⟩⟩))))⟩, inferInstance, hxκ⟩)
    (hatlasW : ∃ (U : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack U) W.W.toStack),
      IsRepresentableWith (HoldsViaSome @Etale) t ∧
      IsRepresentableWith (HoldsViaSome @Surjective) t ∧
      closure {ξX} = Set.range (StackPoints.ofScheme
        (t.vcomp (ClosedSubstack.inclusionOver X W.W).left)))
    (hatlasS : ∃ (U : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack U) sourceWhole.W.toStack),
      IsRepresentableWith (HoldsViaSome @Etale) t ∧
      IsRepresentableWith (HoldsViaSome @Surjective) t ∧
      closure {ξS} = Set.range (StackPoints.ofScheme
        (t.vcomp (ClosedSubstack.inclusionOver S sourceWhole.W).left)))
 :
    ∃ fieldIso : substackFunctionField X W ≃+* substackFunctionField S sourceWhole,
      ∀ x : (selectedCoarseDenseAffineOpen X W).2.2.1.functionField,
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap i) (fieldIso x) =
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap g) x := by
  classical
  haveI : AlgebraicGeometry.IsIntegral T := _hT
  haveI : IsDominant i := _hiDom
  haveI : IsDominant g := _hgDom
  subst hηT
  subst hxV0
  subst hxS0
  subst hxFP0
  subst hcFP
  subst hξV
  subst hξW
  subst hξSW
  subst hξFP
  subst hξX
  subst hξS
  let ηT : T := genericPoint T
  let xV0 : birationalOpen.X.toSchPseudofunctor.obj (.mk (op T)) :=
    (tOpen.app (.mk (op T))).toFunctor.obj ⟨⟨𝟙 T⟩⟩
  let xS0 : sourceWhole.W.toStack.toSchPseudofunctor.obj (.mk (op T)) :=
    (tS.app (.mk (op T))).toFunctor.obj ⟨⟨𝟙 T⟩⟩
  let xFP0 : (twoFibreProductStack ν.left birationalOpenMap.left).toSchPseudofunctor.obj
      (.mk (op T)) :=
    (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map a)).vcomp tProd).app
      (.mk (op T))).toFunctor.obj ⟨⟨𝟙 T⟩⟩
  let ξV : StackPoints birationalOpen.X := StackPoints.ofObj xV0 ηT
  let ξW : StackPoints W.W.toStack :=
    StackPoints.ofObj ((birationalOpenMap.left.app (.mk (op T))).toFunctor.obj xV0) ηT
  let ξSW : StackPoints sourceWhole.W.toStack := StackPoints.ofObj xS0 ηT
  let cFP : StackInGroupoids.Hom (schemeStack T)
      (twoFibreProductStack ν.left birationalOpenMap.left) :=
    (HodgeAtoms.Stack.ofPresheafHom (yoneda.map a)).vcomp tProd
  let ξFP : StackPoints (twoFibreProductStack ν.left birationalOpenMap.left) :=
    StackPoints.ofObj xFP0 ηT
  let ξX : StackPoints X.X := fIW ξW
  let ξS : StackPoints S.X := fIS ξSW
  obtain ⟨aW, haW, -⟩ := coarseGenericFunctionField X W ξX hatlasW
  obtain ⟨aS, haS, -⟩ := coarseGenericFunctionField S sourceWhole ξS hatlasS
  let xVκ : birationalOpen.X.toSchPseudofunctor.obj (.mk (op (Spec T.functionField))) :=
    (tOpen.app (.mk (op (Spec T.functionField)))).toFunctor.obj ⟨⟨T.fromSpecStalk ηT⟩⟩
  let xWκ : W.W.toStack.toSchPseudofunctor.obj (.mk (op (Spec T.functionField))) :=
    (birationalOpenMap.left.app (.mk (op (Spec T.functionField)))).toFunctor.obj xVκ
  let xSκ : sourceWhole.W.toStack.toSchPseudofunctor.obj (.mk (op (Spec T.functionField))) :=
    (tS.app (.mk (op (Spec T.functionField)))).toFunctor.obj ⟨⟨T.fromSpecStalk ηT⟩⟩
  let xFPκ : (twoFibreProductStack ν.left birationalOpenMap.left).toSchPseudofunctor.obj
      (.mk (op (Spec T.functionField))) :=
    (tProd.app (.mk (op (Spec T.functionField)))).toFunctor.obj
      ⟨⟨T.fromSpecStalk ηT ≫ a⟩⟩
  have hxκ : ∀ t : Spec T.functionField,
      StackPoints.ofObj (((ClosedSubstack.inclusionOver X W.W).left.app
        (.mk (op (Spec T.functionField)))).toFunctor.obj xWκ) t = ξX := fun t =>
    (denseOpenChartGenericPointRepresents
      ((tOpen.vcomp birationalOpenMap.left).vcomp
        (ClosedSubstack.inclusionOver X W.W).left) t).trans (by
      rw [StackPoints.ofScheme_eq_ofObj]
      exact (hfIWobj T _ ηT).symm)
  have hxSκ : ∀ t : Spec T.functionField,
      StackPoints.ofObj (((ClosedSubstack.inclusionOver S sourceWhole.W).left.app
        (.mk (op (Spec T.functionField)))).toFunctor.obj xSκ) t = ξS := fun t =>
    (denseOpenChartGenericPointRepresents
      (tS.vcomp (ClosedSubstack.inclusionOver S sourceWhole.W).left) t).trans (by
      rw [StackPoints.ofScheme_eq_ofObj]
      exact (hfISobj T _ ηT).symm)
  have hgκ : (selectedCoarseDenseAffineOpen X W).2.2.2.1.app
        (op (Spec T.functionField))
        (Spec.map (AlgebraicGeometry.Scheme.Hom.functionFieldMap g) ≫
          (selectedCoarseDenseAffineOpen X W).2.2.1.fromSpecStalk
            (genericPoint (selectedCoarseDenseAffineOpen X W).2.2.1)) =
      pt (selectedCoarseDenseAffineOpen X W).1.left.obj
        (((selectedCoarseDenseAffineOpen X W).2.1.left.app
          (.mk (op (Spec T.functionField)))).toFunctor.obj xWκ) := by
    have hiso := asIso (((Classical.choice _hm3).app
      (.mk (op (Spec T.functionField)))).toNatTrans.app ⟨⟨T.fromSpecStalk ηT⟩⟩)
    have h := hom_eq ((selectedCoarseDenseAffineOpen X W).1.left.obj) hiso.hom
    rw [AlgebraicGeometry.Scheme.Hom.SpecMap_functionFieldMap_fromSpecStalk]
    exact h.symm
  have hgκS : (selectedCoarseDenseAffineOpen S sourceWhole).2.2.2.1.app
        (op (Spec T.functionField))
        (Spec.map (AlgebraicGeometry.Scheme.Hom.functionFieldMap i) ≫
          (selectedCoarseDenseAffineOpen S sourceWhole).2.2.1.fromSpecStalk
            (genericPoint (selectedCoarseDenseAffineOpen S sourceWhole).2.2.1)) =
      pt (selectedCoarseDenseAffineOpen S sourceWhole).1.left.obj
        (((selectedCoarseDenseAffineOpen S sourceWhole).2.1.left.app
          (.mk (op (Spec T.functionField)))).toFunctor.obj xSκ) := by
    have hiso := asIso (((Classical.choice _hm4).app
      (.mk (op (Spec T.functionField)))).toNatTrans.app ⟨⟨T.fromSpecStalk ηT⟩⟩)
    have h := hom_eq ((selectedCoarseDenseAffineOpen S sourceWhole).1.left.obj) hiso.hom
    rw [AlgebraicGeometry.Scheme.Hom.SpecMap_functionFieldMap_fromSpecStalk]
    exact h.symm
  have hΓ : ∀ {A : Scheme.{u}} [AlgebraicGeometry.IsIntegral A] {g' : T ⟶ A} [IsDominant g']
      (y : A.functionField),
      (Scheme.ΓSpecIso T.functionField).hom
        ((Spec.map (AlgebraicGeometry.Scheme.Hom.functionFieldMap g')).appTop
          ((Scheme.ΓSpecIso A.functionField).inv y)) =
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap g') y := by
    intro A _ g' _ y
    rw [AlgebraicGeometry.Spec.map_appTop]
    simp only [CategoryTheory.comp_apply]
    rw [Iso.inv_hom_id_apply, Iso.inv_hom_id_apply]
  refine ⟨aW.trans (θXS.trans aS.symm), fun x => ?_⟩
  have hφx : aS ((aW.trans (θXS.trans aS.symm)) x) = θXS (aW x) :=
    RingEquiv.apply_symm_apply aS (θXS (aW x))
  have hW1 := haW (Spec T.functionField) xWκ inferInstance hxκ
    (Spec.map (AlgebraicGeometry.Scheme.Hom.functionFieldMap g)) hgκ x
  have hS2 := haS (Spec T.functionField) xSκ inferInstance hxSκ
    (Spec.map (AlgebraicGeometry.Scheme.Hom.functionFieldMap i)) hgκS
    ((aW.trans (θXS.trans aS.symm)) x)
  have hθval : (aS ((aW.trans (θXS.trans aS.symm)) x)).1
        ⟨⟨Spec T.functionField,
          (((ClosedSubstack.inclusionOver S sourceWhole.W).left.app
            (.mk (op (Spec T.functionField)))).toFunctor.obj xSκ)⟩, inferInstance, hxSκ⟩ =
      (aW x).1 ⟨⟨Spec T.functionField,
        (((ClosedSubstack.inclusionOver X W.W).left.app
          (.mk (op (Spec T.functionField)))).toFunctor.obj xWκ)⟩, inferInstance, hxκ⟩ := by
    rw [hφx]
    exact hθvalc (aW x)
  calc (AlgebraicGeometry.Scheme.Hom.functionFieldMap i)
        ((aW.trans (θXS.trans aS.symm)) x)
      = (Scheme.ΓSpecIso T.functionField).hom
          ((aS ((aW.trans (θXS.trans aS.symm)) x)).1
            ⟨⟨Spec T.functionField,
              (((ClosedSubstack.inclusionOver S sourceWhole.W).left.app
                (.mk (op (Spec T.functionField)))).toFunctor.obj xSκ)⟩,
              inferInstance, hxSκ⟩) := by
        rw [hS2]
        exact (hΓ _).symm
    _ = (Scheme.ΓSpecIso T.functionField).hom
          ((aW x).1 ⟨⟨Spec T.functionField,
            (((ClosedSubstack.inclusionOver X W.W).left.app
              (.mk (op (Spec T.functionField)))).toFunctor.obj xWκ)⟩,
            inferInstance, hxκ⟩) := by rw [hθval]
    _ = (AlgebraicGeometry.Scheme.Hom.functionFieldMap g) x := by
        rw [hW1]
        exact hΓ x


/-- Field step for a common chart: the two dominant pullbacks to the chart's function
field come from a single isomorphism of the coarse function fields. -/
private lemma exists_fieldIso_of_common_chart {B : Scheme.{u}} [B.IsSeparated]
    [CompactSpace B] [IsLocallyNoetherian B]
    (X : StackOver B) (W : IntegralClosedSubstack X)
    (S : StackOver B) (sourceWhole : IntegralClosedSubstack S)
    (source_is_whole : sourceWhole.W.objects.prop = ⊤)
    (ν : StackOver.Hom S (W.W.toStackOver X))
    (birationalOpen : StackOver B)
    (birationalOpenMap : StackOver.Hom birationalOpen (W.W.toStackOver X))
    (birationalOpenImmersion : dmStackOpenImmersion (W.W.toStackOver X) birationalOpen birationalOpenMap)
    (birationalDense :
      (letI : TopologicalSpace (dmFiniteTypeProperStacks.points birationalOpen.X) :=
        dmFiniteTypeProperStacks.pointsTopology birationalOpen.X
      letI : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
        dmFiniteTypeProperStacks.pointsTopology W.W.toStack
      ∃ f : dmFiniteTypeProperStacks.points birationalOpen.X →
          dmFiniteTypeProperStacks.points W.W.toStack,
        Continuous f ∧
          (∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) birationalOpen.X) (s : T),
            f (dmFiniteTypeProperStacks.pointOfScheme birationalOpen.X T t s) =
              dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T
                (t.vcomp birationalOpenMap.left) s) ∧
          DenseRange f))
    (birationalProjectionEquivalence : ∀ b : Scheme.{u}ᵒᵖ,
      ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ν.left birationalOpenMap.left).app ⟨b⟩).toFunctor.IsEquivalence)
    [AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen X W).2.2.1]
    [AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen S sourceWhole).2.2.1]
    (U T : Scheme.{u}) (a : T ⟶ U)
    (i : T ⟶ (selectedCoarseDenseAffineOpen S sourceWhole).2.2.1)
    (g : T ⟶ (selectedCoarseDenseAffineOpen X W).2.2.1)
    (_hT : AlgebraicGeometry.IsIntegral T) (_hiDom : IsDominant i) (_hgDom : IsDominant g)
    (tProd : (schemeStack U).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} ν.left birationalOpenMap.left))
    (_hEt : IsRepresentableWith (HoldsViaSome @Etale) tProd)
    (_hSurj : IsRepresentableWith (HoldsViaSome @Surjective) tProd)
    (tOpen : StackInGroupoids.Hom (schemeStack T) birationalOpen.X)
    (tS : StackInGroupoids.Hom (schemeStack T) sourceWhole.W.toStack)
    (_hEtOpen : IsRepresentableWith (HoldsViaSome @Etale) tOpen)
    (_hEtS : IsRepresentableWith (HoldsViaSome @Etale) tS)
    (_hm1 : Nonempty (Pseudofunctor.StrongTrans.Modification
        ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map a)).vcomp
          (tProd.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ν.left birationalOpenMap.left))) tOpen))
    (_hm2 : Nonempty (Pseudofunctor.StrongTrans.Modification
        (tS.vcomp (ClosedSubstack.inclusionOver S sourceWhole.W).left)
        ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map a)).vcomp
          (tProd.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ν.left birationalOpenMap.left)))))
    (_hm3 : Nonempty (Pseudofunctor.StrongTrans.Modification
        (tOpen.vcomp (birationalOpenMap.left.vcomp
          (selectedCoarseDenseAffineOpen X W).2.1.left))
        (HodgeAtoms.Stack.ofPresheafHom
          (yoneda.map g ≫ (selectedCoarseDenseAffineOpen X W).2.2.2.1))))
    (_hm4 : Nonempty (Pseudofunctor.StrongTrans.Modification
        (tS.vcomp (selectedCoarseDenseAffineOpen S sourceWhole).2.1.left)
        (HodgeAtoms.Stack.ofPresheafHom
          (yoneda.map i ≫ (selectedCoarseDenseAffineOpen S sourceWhole).2.2.2.1)))) :
    ∃ fieldIso : substackFunctionField X W ≃+* substackFunctionField S sourceWhole,
      ∀ x : (selectedCoarseDenseAffineOpen X W).2.2.1.functionField,
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap i) (fieldIso x) =
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap g) x := by
  classical
  haveI : ∀ a : LocallyDiscrete Scheme.{u}ᵒᵖ,
      (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ν.left
        birationalOpenMap.left).app a).toFunctor.IsEquivalence) :=
    fun ⟨b⟩ => birationalProjectionEquivalence b
  obtain ⟨ηT, xV0, xS0, xFP0, cFP, ξV, ξW, ξSW, ξFP, ξX, ξS,
    fJ, hfJcompat, hfJobj, fFst, hfFstcompat, hfFstobj, fSnd, hfSndcompat, hfSndobj,
    fInv, hfInvcompat, hfInvobj, fIW, hfIWcompat, hfIWobj, fIS, hfIScompat, hfISobj,
    hjrep, hfstrep, hfJξV, hfSndξFP, hfFstξFP, hfInvξV, hfIW_eq, hfIS_eq,
    hηT, hxV0, hxS0, hxFP0, hcFP, hξV, hξW, hξSW, hξFP, hξX, hξS⟩ :=
    exists_fieldIso_aux1 X W S sourceWhole source_is_whole ν birationalOpen birationalOpenMap birationalOpenImmersion birationalDense birationalProjectionEquivalence U T a i g _hT _hiDom _hgDom tProd _hEt _hSurj tOpen tS _hEtOpen _hEtS _hm1 _hm2 _hm3 _hm4
  have hatlasW :=
    exists_fieldIso_aux2c X W birationalOpen birationalOpenMap T g tOpen _hT _hgDom _hm3
      ηT xV0 ξW ξX fIW hfIWcompat hfIWobj hfIW_eq hηT hxV0 hξW hξX
  have hatlasS :=
    exists_fieldIso_aux2d S sourceWhole T i tS _hT _hiDom _hm4
      ηT xS0 ξSW ξS fIS hfIScompat hfISobj hfIS_eq hηT hxS0 hξSW hξS
  obtain ⟨hfactJ, hfactFst, hfJinj, hfFstinj, hfIW_inj, hfIS_inj, hξW', hξS'⟩ :=
    exists_fieldIso_aux3 X W S sourceWhole source_is_whole ν birationalOpen birationalOpenMap birationalOpenImmersion birationalDense birationalProjectionEquivalence U T a i g _hT _hiDom _hgDom tProd _hEt _hSurj tOpen tS _hEtOpen _hEtS _hm1 _hm2 _hm3 _hm4 ηT xV0 xS0 xFP0 cFP ξV ξW ξSW ξFP ξX ξS fJ hfJcompat hfJobj fFst hfFstcompat hfFstobj fSnd hfSndcompat hfSndobj fInv hfInvcompat hfInvobj fIW hfIWcompat hfIWobj fIS hfIScompat hfISobj hjrep hfstrep hfJξV hfSndξFP hfFstξFP hfInvξV hfIW_eq hfIS_eq hηT hxV0 hxS0 hxFP0 hcFP hξV hξW hξSW hξFP hξX hξS
  obtain ⟨θXS, hxκ, hxSκ, hθvalc⟩ :=
    exists_fieldIso_aux4 X W S sourceWhole source_is_whole ν birationalOpen birationalOpenMap birationalOpenImmersion birationalDense birationalProjectionEquivalence U T a i g _hT _hiDom _hgDom tProd _hEt _hSurj tOpen tS _hEtOpen _hEtS _hm1 _hm2 _hm3 _hm4 ηT xV0 xS0 xFP0 cFP ξV ξW ξSW ξFP ξX ξS fJ hfJcompat hfJobj fFst hfFstcompat hfFstobj fSnd hfSndcompat hfSndobj fInv hfInvcompat hfInvobj fIW hfIWcompat hfIWobj fIS hfIScompat hfISobj hjrep hfstrep hfJξV hfSndξFP hfFstξFP hfInvξV hfIW_eq hfIS_eq hηT hxV0 hxS0 hxFP0 hcFP hξV hξW hξSW hξFP hξX hξS hfactJ hfactFst hfJinj hfFstinj hξW' hξS' hfIW_inj
  exact exists_fieldIso_aux5 X W S sourceWhole source_is_whole ν birationalOpen birationalOpenMap birationalOpenImmersion birationalDense birationalProjectionEquivalence U T a i g _hT _hiDom _hgDom tProd _hEt _hSurj tOpen tS _hEtOpen _hEtS _hm1 _hm2 _hm3 _hm4 ηT xV0 xS0 xFP0 cFP ξV ξW ξSW ξFP ξX ξS fJ hfJcompat hfJobj fFst hfFstcompat hfFstobj fSnd hfSndcompat hfSndobj fInv hfInvcompat hfInvobj fIW hfIWcompat hfIWobj fIS hfIScompat hfISobj hjrep hfstrep hfJξV hfSndξFP hfFstξFP hfInvξV hfIW_eq hfIS_eq hηT hxV0 hxS0 hxFP0 hcFP hξV hξW hξSW hξFP hξX hξS θXS hxκ hxSκ hθvalc hatlasW hatlasS

/-- Step of `normalization_from_coarse_affine_birational`: given a dense open substack
`j : V ⟶ W` over which the second projection `S ×_W V ⟶ V` is an equivalence on every fibre,
there is a ring isomorphism `κ(W) ≃+* κ(S)` that is pullback along that projection. -/
@[blueprint "def.stack_layer.users.chow_quotient.normalization_from_coarse_affine_birational_field"]
theorem normalization_from_coarse_affine_birational_field {B : Scheme.{u}} [B.IsSeparated]
    [CompactSpace B] [IsLocallyNoetherian B]
    (X : StackOver B) (W : IntegralClosedSubstack X)
    (S : StackOver B) (sourceWhole : IntegralClosedSubstack S)
    (source_is_whole : sourceWhole.W.objects.prop = ⊤)
    (ν : StackOver.Hom S (W.W.toStackOver X))
    (birationalOpen : StackOver B)
    (birationalOpenMap : StackOver.Hom birationalOpen (W.W.toStackOver X))
    (birationalOpenImmersion : dmStackOpenImmersion (W.W.toStackOver X) birationalOpen birationalOpenMap)
    (birationalDense :
      (letI : TopologicalSpace (dmFiniteTypeProperStacks.points birationalOpen.X) :=
        dmFiniteTypeProperStacks.pointsTopology birationalOpen.X
      letI : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
        dmFiniteTypeProperStacks.pointsTopology W.W.toStack
      ∃ f : dmFiniteTypeProperStacks.points birationalOpen.X →
          dmFiniteTypeProperStacks.points W.W.toStack,
        Continuous f ∧
          (∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) birationalOpen.X) (s : T),
            f (dmFiniteTypeProperStacks.pointOfScheme birationalOpen.X T t s) =
              dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T
                (t.vcomp birationalOpenMap.left) s) ∧
          DenseRange f))
    (birationalProjectionEquivalence : ∀ b : Scheme.{u}ᵒᵖ,
      ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ν.left birationalOpenMap.left).app ⟨b⟩).toFunctor.IsEquivalence) :
    ∃ fieldIso : substackFunctionField X W ≃+* substackFunctionField S sourceWhole,
      normalizationFieldPullback X W S sourceWhole ν birationalOpen birationalOpenMap fieldIso := by
  letI : AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen X W).2.2.1 :=
    (selectedCoarseDenseAffineOpen_properties X W).2.2
  letI : AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen S sourceWhole).2.2.1 :=
    (selectedCoarseDenseAffineOpen_properties S sourceWhole).2.2
  obtain ⟨U, T, a, i, g, hT, hiDom, hgDom, tProd, hEt, hSurj, tOpen, tS, hEtOpen,
    hEtS, hm1, hm2, hm3, hm4⟩ :=
    exists_common_chart X W S sourceWhole source_is_whole ν birationalOpen
      birationalOpenMap birationalOpenImmersion birationalDense
      birationalProjectionEquivalence
  obtain ⟨fieldIso, hfield⟩ :=
    exists_fieldIso_of_common_chart X W S sourceWhole source_is_whole ν birationalOpen
      birationalOpenMap birationalOpenImmersion birationalDense
      birationalProjectionEquivalence U T a i g hT hiDom hgDom tProd hEt hSurj tOpen tS
      hEtOpen hEtS hm1 hm2 hm3 hm4
  refine ⟨fieldIso, ?_⟩
  rw [normalizationFieldPullback_eq]
  have heqv : StackInGroupoids.Hom.IsFiberwiseEquiv
      (X := twoFibreProductStack ν.left birationalOpenMap.left)
      (Y := birationalOpen.X)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ν.left birationalOpenMap.left) :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mpr fun T =>
      birationalProjectionEquivalence (Opposite.op T)
  exact ⟨source_is_whole, birationalOpenImmersion, birationalDense, heqv, U, T, a, i, g,
    hT, hiDom, hgDom, tProd, hEt, hSurj, tOpen, tS, hEtOpen, hEtS, hm1, hm2, hm3, hm4,
    fun x => hfield x⟩

end HodgeAtoms.Stack.IntegralSubstack
