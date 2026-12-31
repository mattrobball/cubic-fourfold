module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.firstChernNormalizedDivisor
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_public.rationalSectionPullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.cycle_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.wholeIntegralClosedSubstack

import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Sites.Point.Skyscraper
import Mathlib.Topology.NoetherianSpace
import TauCeti.AlgebraicGeometry.RationalPoint.Image
import StacksFrontier.AlgebraicGeometry.GenericFlatness.Morphism
import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.FaithfullyFlatLocalHom
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.PullbackStalk.ElementsColimit
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.StalkBaseChangeMate
import StacksFrontier.RingTheory.Flat.UniversallyInjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.component_over_generic_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.components_dominate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.integral_points_generic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_map_of_scheme_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_t0
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_of_scheme_eq_of_modification
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_atlas_points_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_closed.scheme_stack_hom_representation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_etale_comparison_public.schemeYoneda_morphism_isEtale_iff
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.«def».chow.stack_points.api
import HodgeAtoms.Nodes.«def».chow.stack_points.api.api
import HodgeAtoms.Nodes.«def».chow.stack_points.rel_trans
import HodgeAtoms.Nodes.«def».chow.stack_points_scheme
import HodgeAtoms.Nodes.«def».chow.stack_points_topology.api
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.points_map_continuous_exists_unique
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_zero_germ_open_vanish
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.normalization_rational_section_pullback_ne_zero
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_public.pullback
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_public.rationalSectionPullbackUnit
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_public.rationalSectionPullbackUnit.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.geometric_point_etale_point_exists
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.induced_etale_point_pushforward
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.two_fibre_product_fst_is_representable_with
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.liftOver
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.lift_comp_inclusion
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.affine_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.zariski_restriction_object_map
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.rational_section_representative.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.tensor_power_rational_section_exists_child1.dense_open_chart_reduced
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.geometric_points_conservative
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.ringHomFlat_of_iso_commSquare
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.smooth_surjective_pullback_reflects_zero.smooth_surjective_pullback_zero_geometric_stalks
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.stack_base_change_locally_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.stalkIso_of_etaleChart_at_geometric_point
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.strict_henselization_map_flat
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_map_flat_at_geometric_point

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- For an abstract site `(C, K)`, site point `p'`, and morphism `θ : R ⟶ S` of sheaves of
commutative rings whose stalk at `p'` is faithfully flat, the underlying `Type`-stalk at `p'` of
the unit of `SheafOfModules.pullbackPushforwardAdjunction` for `α = U.map θ` is injective. -/
private theorem extendScalars_pullbackPushforward_unit_presheafFiber_injective
    {C : Type u'} [Category.{v, u'} C] [LocallySmall.{u + 1, v, u'} C]
    (K : GrothendieckTopology C)
    [HasWeakSheafify K AddCommGrpCat.{u + 1}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    (p' : GrothendieckTopology.Point.{u + 1} K)
    (R S : Sheaf K CommRingCat.{u + 1})
    (θ : R ⟶ S)
    (hff : RingHom.FaithfullyFlat
      (((p'.sheafFiber (A := CommRingCat.{u + 1})).map θ).hom))
    (α : (sheafCompose K (forget₂ CommRingCat RingCat.{u + 1})).obj R ⟶
      ((𝟭 C).sheafPushforwardContinuous RingCat.{u + 1} K K).obj
        ((sheafCompose K (forget₂ CommRingCat RingCat.{u + 1})).obj S))
    (hα : α = ((sheafCompose K (forget₂ CommRingCat RingCat.{u + 1})).map θ :
      (sheafCompose K (forget₂ CommRingCat RingCat.{u + 1})).obj R ⟶
        ((𝟭 C).sheafPushforwardContinuous RingCat.{u + 1} K K).obj
          ((sheafCompose K (forget₂ CommRingCat RingCat.{u + 1})).obj S)))
    [instS : (SheafOfModules.pushforward.{u + 1} (F := 𝟭 _) (J := K) (K := K) α).IsRightAdjoint]
    (M : SheafOfModules.{u + 1}
      ((sheafCompose K (forget₂ CommRingCat RingCat.{u + 1})).obj R)) :
    Function.Injective (p'.presheafFiber.map
      (Functor.whiskerRight ((PresheafOfModules.toPresheaf _).map
        ((SheafOfModules.pullbackPushforwardAdjunction.{u + 1}
          (F := 𝟭 _) (J := K) (K := K) α).unit.app M).val)
        (CategoryTheory.forget AddCommGrpCat.{u + 1}))) := by
  subst hα
  let U := sheafCompose K (forget₂ CommRingCat RingCat.{u + 1})
  let h₁ : Presheaf.IsSheaf K (Stacks.ringPresheaf R.obj) := (U.obj R).property
  let h₂ : Presheaf.IsSheaf K (Stacks.ringPresheaf S.obj) := (U.obj S).property
  let θR : U.obj R ⟶ ((𝟭 C).sheafPushforwardContinuous RingCat.{u + 1} K K).obj (U.obj S) :=
    U.map θ
  let adj₁ := SheafOfModules.pullbackPushforwardAdjunction.{u + 1}
    (F := 𝟭 _) (J := K) (K := K) θR
  let adj₂ := Stacks.Sheaves.RingedToposModules.extendRestrictScalarsAdjunction K θ.hom h₁ h₂
  let eR : SheafOfModules.pushforward.{u + 1} (F := 𝟭 _) (J := K) (K := K) θR ≅
      SheafOfModules.restrictScalars.{u + 1}
        (Stacks.Sheaves.RingedToposModules.commRingSheafMap K θ.hom h₁ h₂) :=
    NatIso.ofComponents (fun _ => Iso.refl _)
      (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)
  let adj₁' := adj₁.ofNatIsoRight eR
  let cmp := Adjunction.leftAdjointUniq adj₁' adj₂
  let isoPost :
      (SheafOfModules.pushforward.{u + 1} (F := 𝟭 _) (J := K) (K := K) θR).obj
        ((SheafOfModules.pullback.{u + 1} (F := 𝟭 _) (J := K) (K := K) θR).obj M) ≅
      (SheafOfModules.restrictScalars.{u + 1}
        (Stacks.Sheaves.RingedToposModules.commRingSheafMap K θ.hom h₁ h₂)).obj
        ((Stacks.Sheaves.RingedToposModules.extendScalars K θ.hom h₁ h₂).obj M) :=
    eR.app ((SheafOfModules.pullback.{u + 1} (F := 𝟭 _) (J := K) (K := K) θR).obj M) ≪≫
      (SheafOfModules.restrictScalars.{u + 1}
        (Stacks.Sheaves.RingedToposModules.commRingSheafMap K θ.hom h₁ h₂)).mapIso (cmp.app M)
  have hunit' : adj₁.unit.app M ≫ isoPost.hom = adj₂.unit.app M := by
    have h0 := Adjunction.unit_leftAdjointUniq_hom_app adj₁' adj₂ M
    have h1 : adj₁'.unit.app M =
        adj₁.unit.app M ≫
          eR.hom.app ((SheafOfModules.pullback.{u + 1}
            (F := 𝟭 _) (J := K) (K := K) θR).obj M) :=
      rfl
    rw [h1, Category.assoc] at h0
    exact h0
  have hunitType :
      Functor.whiskerRight ((PresheafOfModules.toPresheaf _).map (adj₁.unit.app M).val)
          (CategoryTheory.forget AddCommGrpCat.{u + 1}) ≫
        Functor.whiskerRight ((PresheafOfModules.toPresheaf _).map isoPost.hom.val)
          (CategoryTheory.forget AddCommGrpCat.{u + 1}) =
      Functor.whiskerRight ((PresheafOfModules.toPresheaf _).map (adj₂.unit.app M).val)
        (CategoryTheory.forget AddCommGrpCat.{u + 1}) := by
    have h1 := congrArg (fun m => Functor.whiskerRight
      ((PresheafOfModules.toPresheaf _).map m.val)
      (CategoryTheory.forget AddCommGrpCat.{u + 1})) hunit'
    exact (Functor.whiskerRight_comp _ _ _).symm.trans
      ((congrArg (fun τ => Functor.whiskerRight τ (CategoryTheory.forget AddCommGrpCat.{u + 1}))
        ((PresheafOfModules.toPresheaf _).map_comp (adj₁.unit.app M).val isoPost.hom.val)).symm.trans h1)
  have hinj₂ : Function.Injective
      ((Stacks.Sheaves.StalkPullback.sheafStalk p' R.obj h₁).map (adj₂.unit.app M)) := by
    intro m₁ m₂ hm
    have hsq1 := Stacks.Sheaves.StalkPullback.unit_square_app p' θ.hom h₁ h₂ M m₁
    have hsq2 := Stacks.Sheaves.StalkPullback.unit_square_app p' θ.hom h₁ h₂ M m₂
    let eStalk := Stacks.Sheaves.StalkPullback.extendScalarsSheafStalkNatIso p' θ.hom h₁ h₂
    have heq := hsq1.trans ((congrArg _ hm).trans hsq2.symm)
    have hinv := congrArg (eStalk.hom.app M) heq
    have htmul :=
      (ConcreteCategory.congr_hom (Iso.inv_hom_id_app eStalk M) _).symm.trans
        (hinv.trans (ConcreteCategory.congr_hom (Iso.inv_hom_id_app eStalk M) _))
    exact Stacks.faithfullyFlat_tensor_mk_injective
      (Stacks.SitePointBaseChange.stalkRingHom θ.hom p') hff _ htmul
  have hinjAdd : Function.Injective
      ((p'.presheafFiber (A := AddCommGrpCat.{u + 1})).map
        ((PresheafOfModules.toPresheaf _).map (adj₂.unit.app M).val)) := by
    intro a b hab
    exact hinj₂ hab
  have hinjType₂ : Function.Injective
      (p'.presheafFiber.map
        (Functor.whiskerRight ((PresheafOfModules.toPresheaf _).map (adj₂.unit.app M).val)
          (CategoryTheory.forget AddCommGrpCat.{u + 1}))) := by
    let eComp := p'.presheafFiberCompIso (CategoryTheory.forget AddCommGrpCat.{u + 1})
    have hcomp := eComp.hom.naturality
      ((PresheafOfModules.toPresheaf _).map (adj₂.unit.app M).val)
    intro a b hab
    have h1 := congrArg (eComp.hom.app _) hab
    have hnat : ∀ x,
        eComp.hom.app _
          (p'.presheafFiber.map
            (Functor.whiskerRight ((PresheafOfModules.toPresheaf _).map (adj₂.unit.app M).val)
              (CategoryTheory.forget AddCommGrpCat.{u + 1})) x) =
        ((p'.presheafFiber (A := AddCommGrpCat.{u + 1})).map
          ((PresheafOfModules.toPresheaf _).map (adj₂.unit.app M).val))
          (eComp.hom.app _ x) :=
      fun x => ConcreteCategory.congr_hom hcomp x
    rw [hnat a, hnat b] at h1
    have h2 := hinjAdd h1
    have h3 := congrArg (eComp.inv.app _) h2
    exact (ConcreteCategory.congr_hom (Iso.hom_inv_id_app eComp _) a).symm.trans
      (h3.trans (ConcreteCategory.congr_hom (Iso.hom_inv_id_app eComp _) b))
  intro a b hab
  have hmap := congrArg p'.presheafFiber.map hunitType
  have hmap' : p'.presheafFiber.map
        (Functor.whiskerRight ((PresheafOfModules.toPresheaf _).map (adj₁.unit.app M).val)
          (CategoryTheory.forget AddCommGrpCat.{u + 1})) ≫
      p'.presheafFiber.map (Functor.whiskerRight
        ((PresheafOfModules.toPresheaf _).map isoPost.hom.val)
        (CategoryTheory.forget AddCommGrpCat.{u + 1})) =
      p'.presheafFiber.map (Functor.whiskerRight
        ((PresheafOfModules.toPresheaf _).map (adj₂.unit.app M).val)
        (CategoryTheory.forget AddCommGrpCat.{u + 1})) :=
    (p'.presheafFiber.map_comp _ _).symm.trans hmap
  have ha := ConcreteCategory.congr_hom hmap' a
  have hb := ConcreteCategory.congr_hom hmap' b
  have hmid := congrArg
    (p'.presheafFiber.map (Functor.whiskerRight
      ((PresheafOfModules.toPresheaf _).map isoPost.hom.val)
      (CategoryTheory.forget AddCommGrpCat.{u + 1}))) hab
  exact hinjType₂ ((ha.symm.trans hmid).trans hb)

/-- At a site point `p'` of `X` where the stalk of the structure map of `φ : X ⟶ Y` is
faithfully flat, the stalk at `p'` of `rationalSectionPullbackUnit φ hX hY L` is injective. -/
private theorem rationalSectionPullbackUnit_presheafFiber_injective
    {X Y : StackInGroupoids.{u}}
    (φ : StackInGroupoids.Hom X Y) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (L : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor))
    (p' : GrothendieckTopology.Point.{u + 1} (etaleTopology X.toSchPseudofunctor))
    (hff : RingHom.FaithfullyFlat
      (((p'.sheafFiber (A := CommRingCat.{u + 1})).map
        (inducedEtaleRingedToposMorphism φ hY hX).structureMap).hom)) :
    Function.Injective (p'.presheafFiber.map (rationalSectionPullbackUnit φ hX hY L)) := by
  have hunit_raw := rationalSectionPullbackUnit_eq φ hX hY L
  dsimp only at hunit_raw
  rw [hunit_raw]
  exact extendScalars_pullbackPushforward_unit_presheafFiber_injective
    (etaleTopology X.toSchPseudofunctor) p'
    ((Sheaf.ringedInverseImage (inducedEtaleRingedToposMorphism φ hY hX).geometric).obj
      (structureSheafCommRing Y.toSchPseudofunctor))
    (structureSheafCommRing X.toSchPseudofunctor)
    (inducedEtaleRingedToposMorphism φ hY hX).structureMap hff _ (Category.comp_id _) _

/-- A single flat étale chart square at a geometric point suffices for the stalk of the
structure map of `inducedEtaleRingedToposMorphism` to be faithfully flat. -/
private theorem faithfullyFlat_structureMap_stalk_of_flatChart
    {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (p : GrothendieckTopology.Point.{u + 1} (etaleTopology X'.toSchPseudofunctor))
    (x : GeometricPoint X') (e : p.fiber ≅ geometricPointEtaleFiber x.point)
    (U : Scheme.{u}) (a : StackInGroupoids.Hom (schemeStack U) X)
    (ha : IsRepresentableWith (HoldsViaSome @Etale) a)
    (V : Scheme.{u}) (b : StackInGroupoids.Hom (schemeStack V) X')
    (hb : IsRepresentableWith (HoldsViaSome @Etale) b)
    (f : V ⟶ U) [AlgebraicGeometry.Flat f]
    (ηsq : Iso (C := (schemeStack V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      (b ≫ g) ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map f)) ≫ a))
    (s : Spec (CommRingCat.of x.K) ⟶ U) (t : Spec (CommRingCat.of x.K) ⟶ V)
    (htf : t ≫ f = s)
    (ηT : (b.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
        (ULift.up (Discrete.mk t)) ≅
        (x.point.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
          (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K))))))
    (ηS : (a.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
        (ULift.up (Discrete.mk s)) ≅
        (g.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
          ((x.point.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
            (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K)))))))
    (hcompatSq :
      ((g.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.map ηT.hom) ≫ ηS.inv =
        ((ηsq.hom.as.app ⟨op (Spec (CommRingCat.of x.K))⟩).toNatTrans.app
          (ULift.up (Discrete.mk t))) ≫
          (a.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.map
            (eqToHom (congrArg (fun w => ULift.up (Discrete.mk w)) htf))) :
    RingHom.FaithfullyFlat
      (((p.sheafFiber (A := CommRingCat.{u + 1})).map
        (inducedEtaleRingedToposMorphism g hX hX').structureMap).hom) := by
  obtain ⟨ξ, y, _hy, φr, hφr, i₁, i₂, hsq⟩ :=
    stalkIso_of_etaleChart_at_geometricPoint g hX hX' p x e
      U a ha V b hb f (HodgeAtoms.Stack.ofPresheafHom (yoneda.map f))
      (fun _ _ => rfl) ηsq s t htf ηT ηS hcompatSq
  have hflatStalk : RingHom.Flat (f.stalkMap y).hom :=
    AlgebraicGeometry.Flat.stalkMap f y
  have hflatSH : RingHom.Flat (TauCeti.StrictHenselization.map (f.stalkMap y).hom φr hφr) :=
    HodgeAtoms.strictHenselization_map_flat (f.stalkMap y).hom φr hφr hflatStalk
  have hflat : RingHom.Flat
      (((p.sheafFiber (A := CommRingCat.{u + 1})).map
        (inducedEtaleRingedToposMorphism g hX hX').structureMap).hom) :=
    HodgeAtoms.ringHomFlat_of_iso_commSquare _ _ i₁ i₂ hsq hflatSH
  have : IsLocalRing ↥((p.sheafFiber (A := CommRingCat.{u + 1})).obj
      ((Sheaf.ringedInverseImage
        (inducedEtaleRingedToposMorphism g hX hX').geometric).obj
        (structureSheafCommRing X.toSchPseudofunctor))) :=
    i₁.symm.isLocalRing
  have : IsLocalRing ↥((p.sheafFiber (A := CommRingCat.{u + 1})).obj
      (structureSheafCommRing X'.toSchPseudofunctor)) :=
    i₂.symm.isLocalRing
  have : IsLocalHom φr := by
    refine ⟨?_⟩
    intro a ha
    rw [isUnit_iff_ne_zero] at ha ⊢
    intro ha0
    apply ha
    rw [ha0, map_zero]
  have hm_local : IsLocalHom (TauCeti.StrictHenselization.map (f.stalkMap y).hom φr hφr) :=
    TauCeti.StrictHenselization.isLocalHom_map _ _ hφr
  have : IsLocalHom
      (((p.sheafFiber (A := CommRingCat.{u + 1})).map
        (inducedEtaleRingedToposMorphism g hX hX').structureMap).hom) := by
    refine ⟨?_⟩
    intro a hua
    have h2 : (TauCeti.StrictHenselization.map (f.stalkMap y).hom φr hφr) (i₁ a) =
        i₂ ((((p.sheafFiber (A := CommRingCat.{u + 1})).map
          (inducedEtaleRingedToposMorphism g hX hX').structureMap).hom) a) := by
      have h := DFunLike.congr_fun hsq a
      simpa using h
    have h1 : IsUnit (i₁ a) :=
      hm_local.map_nonunit (i₁ a) (by rw [h2]; exact hua.map i₂.toRingHom)
    have h3 : IsUnit (i₁.symm.toRingHom (i₁ a)) := h1.map i₁.symm.toRingHom
    simpa using h3
  exact Stacks.RingHom.Flat.faithfullyFlat_of_isLocalHom hflat

/-- Abstract 2-isomorphism assembly for restricting a 2-fiber-product chart square along
open immersions of schemes. -/
private theorem strongTrans_iso_of_scheme_square
    {Z W Fst : StackInGroupoids.{u}} {P₀ UW Q₁ U₂ : Scheme.{u}}
    (φ : StackInGroupoids.Hom Z W)
    (aW : StackInGroupoids.Hom (schemeStack UW) W)
    (c : StackInGroupoids.Hom (schemeStack P₀) Fst)
    (fstF : StackInGroupoids.Hom Fst Z)
    (sndF : StackInGroupoids.Hom Fst (schemeStack UW))
    (ηF : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := Fst.toSchPseudofunctor) (G := W.toSchPseudofunctor))
      (fstF ≫ φ) (sndF ≫ aW))
    (ψ₀ : P₀ ⟶ UW)
    (hψ₀eq : c.vcomp sndF = HodgeAtoms.schemeStackMap ψ₀)
    (ιU₂ : U₂ ⟶ UW) (ιQ₁ : Q₁ ⟶ P₀) (ψ₂ : Q₁ ⟶ U₂)
    (hsq : ψ₂ ≫ ιU₂ = ιQ₁ ≫ ψ₀) :
    Nonempty (@Iso ((schemeStack Q₁).toSchPseudofunctor ⟶ W.toSchPseudofunctor)
      (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack Q₁).toSchPseudofunctor) (G := W.toSchPseudofunctor))
      ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map ψ₂)).vcomp
        ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map ιU₂)).vcomp aW))
      (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map ιQ₁)).vcomp (c.vcomp fstF)).vcomp φ)) := by
  let _ : Category ((schemeStack Q₁).toSchPseudofunctor ⟶ W.toSchPseudofunctor) :=
    Pseudofunctor.StrongTrans.homCategory
  let _ : Category ((schemeStack P₀).toSchPseudofunctor ⟶ W.toSchPseudofunctor) :=
    Pseudofunctor.StrongTrans.homCategory
  have hcomp_eq :
      ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map ψ₂)).vcomp
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map ιU₂))) =
      ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map ιQ₁)).vcomp (c.vcomp sndF)) := by
    rw [hψ₀eq]
    have h1 : (HodgeAtoms.Stack.ofPresheafHom (yoneda.map ψ₂)).vcomp
          (HodgeAtoms.Stack.ofPresheafHom (yoneda.map ιU₂)) =
        HodgeAtoms.schemeStackMap (ψ₂ ≫ ιU₂) := by
      rw [schemeStackMap_comp_eq, HodgeAtoms.schemeStackMap_def, HodgeAtoms.schemeStackMap_def]
      rfl
    have h2 : (HodgeAtoms.Stack.ofPresheafHom (yoneda.map ιQ₁)).vcomp
          (HodgeAtoms.schemeStackMap ψ₀) =
        HodgeAtoms.schemeStackMap (ιQ₁ ≫ ψ₀) := by
      rw [schemeStackMap_comp_eq, HodgeAtoms.schemeStackMap_def]
      rfl
    rw [h1, h2, hsq]
  let eP₀ : ((c.vcomp sndF).vcomp aW) ≅ ((c.vcomp fstF).vcomp φ) :=
    (Pseudofunctor.StrongTrans.associator c sndF aW) ≪≫
    (CategoryTheory.Bicategory.whiskerLeftIso c ηF.symm) ≪≫
    (Pseudofunctor.StrongTrans.associator c fstF φ).symm
  refine ⟨(Pseudofunctor.StrongTrans.associator
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map ψ₂))
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map ιU₂)) aW).symm ≪≫
    eqToIso (congrArg (fun m => m.vcomp aW) hcomp_eq) ≪≫
    Pseudofunctor.StrongTrans.associator
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map ιQ₁)) (c.vcomp sndF) aW ≪≫
    CategoryTheory.Bicategory.whiskerLeftIso
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map ιQ₁)) eP₀ ≪≫
    (Pseudofunctor.StrongTrans.associator
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map ιQ₁)) (c.vcomp fstF) φ).symm⟩

/-- Existence of a flat surjective locally-of-finite-type scheme morphism between nonempty étale
charts of `Z` (over `B`) and `W` (over `A`), 2-commuting with `φZ : Z ⟶ W`. -/
private theorem exists_flat_surjective_chart_over_opens
    (K : Type u) [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (W : IntegralClosedSubstack Y) (Z : IntegralClosedSubstack X)
    (φZ : StackOver.Hom (Z.W.toStackOver X) (W.W.toStackOver Y))
    (f : dmFiniteTypeProperStacks.points Z.W.toStack →
      dmFiniteTypeProperStacks.points W.W.toStack)
    (hf : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology Z.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) f)
    (hpoints : ∀ (S : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack S) Z.W.toStack) (x : S),
      f (dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack S t x) =
        dmFiniteTypeProperStacks.pointOfScheme W.W.toStack S
          (Pseudofunctor.StrongTrans.vcomp t φZ.left) x)
    (hdense : ∀ A : Set (dmFiniteTypeProperStacks.points W.W.toStack),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology Z.W.toStack) (f ⁻¹' A))
    (A : Set (dmFiniteTypeProperStacks.points W.W.toStack))
    (hAopen : @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) A)
    (hAdense : @Dense _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) A)
    (B : Set (dmFiniteTypeProperStacks.points Z.W.toStack))
    (hBopen : @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology Z.W.toStack) B)
    (hBdense : @Dense _ (dmFiniteTypeProperStacks.pointsTopology Z.W.toStack) B) :
    ∃ (U₂ Q₁ : Scheme.{u})
      (aW₂ : StackInGroupoids.Hom (schemeStack U₂) W.W.toStack)
      (_haW₂ : IsRepresentableWith (HoldsViaSome @Etale) aW₂)
      (bZ₂ : StackInGroupoids.Hom (schemeStack Q₁) Z.W.toStack)
      (_hbZ₂ : IsRepresentableWith (HoldsViaSome @Etale) bZ₂)
      (ψ₂ : Q₁ ⟶ U₂),
      AlgebraicGeometry.Flat ψ₂ ∧
      AlgebraicGeometry.Surjective ψ₂ ∧
      AlgebraicGeometry.LocallyOfFiniteType ψ₂ ∧
      Nonempty (@Iso ((schemeStack Q₁).toSchPseudofunctor ⟶ W.W.toStack.toSchPseudofunctor)
        (Pseudofunctor.StrongTrans.homCategory
          (F := (schemeStack Q₁).toSchPseudofunctor) (G := W.W.toStack.toSchPseudofunctor))
        ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map ψ₂)).vcomp aW₂)
        (bZ₂.vcomp φZ.left)) ∧
      Nonempty U₂ ∧
      (∀ u : U₂, dmFiniteTypeProperStacks.pointOfScheme W.W.toStack U₂ aW₂ u ∈ A) ∧
      (∀ q : Q₁, dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack Q₁ bZ₂ q ∈ B) := by
  classical
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology W.W.toStack
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points Z.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology Z.W.toStack
  have : IrreducibleSpace (dmFiniteTypeProperStacks.points W.W.toStack) := W.irreducible
  have : IrreducibleSpace (dmFiniteTypeProperStacks.points Z.W.toStack) := Z.irreducible
  have : T0Space (dmFiniteTypeProperStacks.points W.W.toStack) :=
    integralClosedSubstack_points_t0Space hY W
  have hWDM : IsDeligneMumford W.W.toStack := (wholeIntegralClosedSubstack Y W).isDeligneMumford
  have hZDM : IsDeligneMumford Z.W.toStack := (wholeIntegralClosedSubstack X Z).isDeligneMumford
  have hWFT : dmFiniteTypeProperStacks.IsFiniteTypeStack (W.W.toStackOver Y) :=
    (wholeIntegralClosedSubstack Y W).isFiniteType
  have hZFT : dmFiniteTypeProperStacks.IsFiniteTypeStack (Z.W.toStackOver X) :=
    (wholeIntegralClosedSubstack X Z).isFiniteType
  -- Step 1: Affine étale atlas of `W` over `Spec K`, locally of finite type.
  obtain ⟨U₀, p₀, hU₀Aff, hU₀LFT, hp₀Et, hp₀Surj⟩ :=
    exists_affine_etale_atlas (W.W.toStackOver Y) hWDM hWFT
  have : IsAffine U₀.left := hU₀Aff
  have : LocallyOfFiniteType U₀.hom := hU₀LFT
  have : IsLocallyNoetherian (Spec (CommRingCat.of K)) := inferInstance
  have : IsLocallyNoetherian U₀.left :=
    AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian U₀.hom
  have : CompactSpace U₀.left := inferInstance
  have : AlgebraicGeometry.IsNoetherian U₀.left := ⟨⟩
  have : TopologicalSpace.NoetherianSpace U₀.left := inferInstance
  -- Preimage of `A` in `U₀.left` is nonempty open.
  have hpreA_open : IsOpen ((StackPoints.ofScheme p₀.left) ⁻¹' A) :=
    (StackPoints.isOpen_iff_ofScheme.mp hAopen) U₀.left p₀.left
  have hp₀Smooth : IsRepresentableWith (HoldsViaSome @Smooth) p₀.left := by
    refine ⟨hp₀Et.1, hp₀Et.2.1, fun T t => ?_⟩
    obtain ⟨R, π, hπ⟩ := hp₀Et.2.2 T t
    exact ⟨R, π, by have := hπ; exact inferInstance⟩
  let A₀ : SmoothAtlas W.W.toStack.toSchPseudofunctor := ⟨U₀.left, p₀.left, hp₀Smooth, hp₀Surj⟩
  have hp₀PtsSurj : Function.Surjective
      (fun u : U₀.left => dmFiniteTypeProperStacks.pointOfScheme W.W.toStack U₀.left p₀.left u) :=
    (points_atlas_and_space_agreement.2 A₀).2.2
  obtain ⟨wA, hwA⟩ := hAdense.nonempty
  obtain ⟨u₀, hu₀⟩ := hp₀PtsSurj wA
  have hu₀mem : u₀ ∈ (StackPoints.ofScheme p₀.left) ⁻¹' A := by
    dsimp only at hu₀
    show StackPoints.ofScheme p₀.left u₀ ∈ A
    change dmFiniteTypeProperStacks.pointOfScheme W.W.toStack U₀.left p₀.left u₀ ∈ A
    rw [hu₀]
    exact hwA
  -- Shrink `U₀.left` to a nonempty irreducible affine open `U_W` inside `preimage A`.
  let VA : U₀.left.Opens := ⟨(StackPoints.ofScheme p₀.left) ⁻¹' A, hpreA_open⟩
  have : Nonempty VA.toScheme := ⟨⟨u₀, hu₀mem⟩⟩
  have : TopologicalSpace.NoetherianSpace VA.toScheme :=
    VA.ι.isOpenEmbedding.isInducing.noetherianSpace
  obtain ⟨c₀⟩ := ‹Nonempty VA.toScheme›
  let C₀ : Set VA.toScheme := irreducibleComponent c₀
  obtain ⟨o, hoOpen, ⟨u₁, hu₁o⟩, hoSub⟩ :=
    TopologicalSpace.NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent
      C₀ (irreducibleComponent_mem_irreducibleComponents c₀)
  let Virr : VA.toScheme.Opens := ⟨o, hoOpen⟩
  obtain ⟨UW, hUWaff, hu₁UW, hUWsub⟩ :=
    exists_isAffineOpen_mem_and_subset (U := Virr) (x := u₁) hu₁o
  have : IsAffine UW.toScheme := hUWaff
  have : Nonempty UW.toScheme := ⟨⟨u₁, hu₁UW⟩⟩
  -- `UW` is contained in the irreducible component `C₀`, hence is irreducible.
  have hUWsubC₀ : (UW : Set VA.toScheme) ⊆ C₀ := fun v hv => hoSub (hUWsub hv)
  have : PreirreducibleSpace UW.toScheme := by
    refine ⟨?_⟩
    have hpre : IsPreirreducible (UW : Set VA.toScheme) := by
      intro u v hu hv ⟨x, hxU, hxu⟩ ⟨y, hyU, hyv⟩
      have hCpre : IsPreirreducible C₀ := isIrreducible_irreducibleComponent.2
      obtain ⟨z, _, ⟨hzU, hzu⟩, hzv⟩ := hCpre (UW.carrier ∩ u) v (UW.isOpen.inter hu) hv
        ⟨x, hUWsubC₀ hxU, hxU, hxu⟩ ⟨y, hUWsubC₀ hyU, hyv⟩
      exact ⟨z, hzU, hzu, hzv⟩
    intro s t hs ht hne_s hne_t
    obtain ⟨s', hs', rfl⟩ := isOpen_induced_iff.mp hs
    obtain ⟨t', ht', rfl⟩ := isOpen_induced_iff.mp ht
    obtain ⟨⟨x, hxU⟩, _, hxs⟩ := hne_s
    obtain ⟨⟨y, hyU⟩, _, hyt⟩ := hne_t
    obtain ⟨z, hzU, hzs, hzt⟩ := hpre s' t' hs' ht' ⟨x, hxU, hxs⟩ ⟨y, hyU, hyt⟩
    exact ⟨⟨z, hzU⟩, trivial, hzs, hzt⟩
  have : IrreducibleSpace UW.toScheme := ⟨inferInstance⟩
  -- The étale morphism `aW : schemeStack UW.toScheme ⟶ W.W.toStack` lands in `A`.
  let ιUW : UW.toScheme ⟶ U₀.left := UW.ι ≫ VA.ι
  let aW : StackInGroupoids.Hom (schemeStack UW.toScheme) W.W.toStack :=
    (HodgeAtoms.Stack.ofPresheafHom (yoneda.map ιUW)).vcomp p₀.left
  have haW : IsRepresentableWith (HoldsViaSome @Etale) aW :=
    compositionRepresentableEtale _ p₀.left
      ((isEtaleSpaceHom_iff _).1 ((schemeYoneda_morphism_isEtale_iff _ _ ιUW).1 inferInstance)) hp₀Et
  have : AlgebraicGeometry.IsReduced UW.toScheme :=
    etaleChart_isReduced_of_integralClosedSubstack (W.W.toStackOver Y)
      (wholeIntegralClosedSubstack Y W)
      (fun _ _ => by
        rw [show (wholeIntegralClosedSubstack Y W).W.objects.prop = ⊤ from
          ClosedSubstack.top_objects_prop W.W.toStack]
        trivial) aW haW
  have haW_A : ∀ u : UW.toScheme,
      dmFiniteTypeProperStacks.pointOfScheme W.W.toStack UW.toScheme aW u ∈ A := by
    intro u
    rw [dmFiniteTypeProperStacks_pointOfScheme]
    have hpre : StackPoints.ofScheme aW u = StackPoints.ofScheme p₀.left (ιUW u) :=
      StackPoints.ofScheme_precomp p₀.left ιUW u
    rw [hpre]
    exact (UW.ι u).2
  -- Generic point of `UW.toScheme` maps to the generic point `ηW` of `W`.
  let ηU : UW.toScheme := genericPoint UW.toScheme
  have hηU : IsGenericPoint ηU Set.univ := genericPoint_spec UW.toScheme
  obtain ⟨ηW, hηW⟩ := integral_points_generic W
  let gW : UW.toScheme → dmFiniteTypeProperStacks.points W.W.toStack :=
    fun u => dmFiniteTypeProperStacks.pointOfScheme W.W.toStack UW.toScheme aW u
  have hgW_eq : ∀ u, gW u = StackPoints.ofScheme aW u :=
    fun u => dmFiniteTypeProperStacks_pointOfScheme aW u
  have haW_openMap : IsOpenMap gW := by
    have haWfl : IsRepresentableWith
        (HoldsViaSome (fun {V₁ W₁ : Scheme.{u}} (φ : V₁ ⟶ W₁) =>
          Flat φ ∧ LocallyOfFinitePresentation φ)) aW := by
      refine ⟨haW.1, haW.2.1, fun T t => ?_⟩
      obtain ⟨R, hR⟩ := haW.2.2 T t
      obtain ⟨π, hπ⟩ := (holdsViaSome_iff_exists R.toBase).mp hR
      exact ⟨R, (holdsViaSome_iff_exists R.toBase).mpr
        ⟨π, by have := hπ; exact ⟨inferInstance, inferInstance⟩⟩⟩
    intro s hs
    have heq : gW '' s = StackPoints.ofScheme aW '' s := by
      ext p
      simp only [Set.mem_image, hgW_eq]
      rfl
    rw [heq]
    exact etaleAtlas_isOpenMap aW haWfl s hs
  have haW_cont : Continuous gW := by
    rw [continuous_def]
    intro s hs
    have heq : gW ⁻¹' s = StackPoints.ofScheme aW ⁻¹' s := by
      ext u
      simp only [Set.mem_preimage, hgW_eq]
      rfl
    rw [heq]
    exact (StackPoints.isOpen_iff_ofScheme.mp hs) UW.toScheme aW
  have haW_ηU : gW ηU = ηW := by
    have hgen : IsGenericPoint (gW ηU) Set.univ := by
      rw [IsGenericPoint]
      have hsub : Set.range gW ⊆ closure {gW ηU} := by
        rintro _ ⟨u, rfl⟩
        have hu : u ∈ closure ({ηU} : Set UW.toScheme) := hηU.def.symm ▸ Set.mem_univ u
        have hmem := image_closure_subset_closure_image haW_cont (Set.mem_image_of_mem gW hu)
        simpa using hmem
      have hrange_open : IsOpen (Set.range gW) := by
        rw [← Set.image_univ]
        exact haW_openMap _ isOpen_univ
      have hrange_dense : Dense (Set.range gW) :=
        hrange_open.dense ⟨gW ηU, ⟨ηU, rfl⟩⟩
      exact Set.eq_univ_of_subset (closure_minimal hsub isClosed_closure) hrange_dense.closure_eq
    exact hgen.eq hηW
  -- Step 2: Form the 2-fiber product `Fst = Z ×_W UW` and take an étale atlas `c : P₀ ⟶ Fst`.
  let Fst := twoFibreProductStack φZ.left aW
  have hFDM : IsDeligneMumford Fst :=
    dmStackFibreProduct_isDeligneMumford φZ.left aW hZDM hWDM (schemeStack_isDeligneMumford _)
  obtain ⟨P₀, c, hcEt, hcSurj⟩ := hFDM.exists_etale_atlas
  let fstF : StackInGroupoids.Hom Fst Z.W.toStack :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} φZ.left aW
  let sndF : StackInGroupoids.Hom Fst (schemeStack UW.toScheme) :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} φZ.left aW
  let ηF : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := Fst.toSchPseudofunctor) (G := W.W.toStack.toSchPseudofunctor))
      (fstF ≫ φZ.left) (sndF ≫ aW) :=
    TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} φZ.left aW
  have hfstEt : IsRepresentableWith (HoldsViaSome @Etale) fstF :=
    twoFiberProductFst_isRepresentableWith_gen φZ.left aW
      (fun T => Z.W.toStack.isGroupoid T)
      (fun T => (schemeStack UW.toScheme).isGroupoid T) haW
  let bZ₀ : StackInGroupoids.Hom (schemeStack P₀) Z.W.toStack := c.vcomp fstF
  have hbZ₀ : IsRepresentableWith (HoldsViaSome @Etale) bZ₀ :=
    compositionRepresentableEtale c fstF hcEt hfstEt
  let pU₀ : StackInGroupoids.Hom (schemeStack P₀) (schemeStack UW.toScheme) := c.vcomp sndF
  obtain ⟨ψ₀, hψ₀eq, -⟩ := schemeStackHom_representation pU₀
  -- Show `LocallyOfFiniteType ψ₀` via `stackBaseChange_locallyOfFiniteType`.
  have hZLFT : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack (Z.W.toStackOver X) := by
    rw [dmFiniteTypeProperStacks_isFiniteTypeStack_iff] at hZFT
    rw [dmFiniteTypeProperStacks_isLocallyOfFiniteTypeStack_iff]
    obtain ⟨hZalg, AZ, _, hAZlft⟩ := hZFT
    exact ⟨hZalg, AZ, hAZlft⟩
  have hFstLFT : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack
      (⟨Fst, sndF⟩ : StackOver UW.toScheme) :=
    stackBaseChange_locallyOfFiniteType φZ hZLFT hWDM.isAlgebraicStack aW
  have hcSm : IsRepresentableWith (HoldsViaSome @Smooth) c := by
    refine ⟨hcEt.1, hcEt.2.1, fun T t => ?_⟩
    obtain ⟨R, π, hπ⟩ := hcEt.2.2 T t
    exact ⟨R, π, by have := hπ; exact inferInstance⟩
  let AFst : SmoothAtlas Fst.toSchPseudofunctor := ⟨P₀, c, hcSm, hcSurj⟩
  have hψ₀LFT : LocallyOfFiniteType ψ₀ := by
    have h1 := ((finite_type_atlas_criterion
      (⟨Fst, sndF⟩ : StackOver UW.toScheme) hFDM.isAlgebraicStack).1.mpr hFstLFT) AFst
    have hstr : (⟨Fst, sndF⟩ : StackOver UW.toScheme).str
        ((AFst.map.app (.mk (op AFst.U))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (AFst.U ⟶ AFst.U)) from ⟨⟨𝟙 AFst.U⟩⟩)) = ψ₀ := by
      change pt (yoneda.obj UW.toScheme)
        ((pU₀.app (.mk (op P₀))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (P₀ ⟶ P₀)) from ⟨⟨𝟙 P₀⟩⟩)) = ψ₀
      rw [hψ₀eq]
      exact Category.id_comp ψ₀
    rw [← hstr]
    exact h1
  -- Step 3: Lift `(ηZ, ηU)` to a point `q₀ : P₀` with `bZ₀(q₀) = ηZ ∈ B` and `ψ₀(q₀) = ηU`.
  obtain ⟨ηZ, hηZ⟩ := integral_points_generic Z
  have hηZ_B : ηZ ∈ B := by
    by_contra hnot
    have huniv : (Set.univ : Set (dmFiniteTypeProperStacks.points Z.W.toStack)) ⊆ Bᶜ :=
      hηZ.def.symm ▸ closure_minimal (Set.singleton_subset_iff.mpr hnot) hBopen.isClosed_compl
    have hBempty : B = ∅ :=
      Set.eq_empty_of_forall_notMem fun q hq => huniv (Set.mem_univ q) hq
    have hmem := hBdense ηZ
    rw [hBempty, closure_empty] at hmem
    exact hmem
  have hfηZ : f ηZ = ηW := by
    -- `f ηZ` lies in every dense open of `|W|`; since `|W|` is irreducible and T₀, `f ηZ = ηW`.
    have hgen : IsGenericPoint (f ηZ) Set.univ := by
      rw [IsGenericPoint]
      by_contra hne
      have hopen : IsOpen (closure ({f ηZ} : Set (dmFiniteTypeProperStacks.points W.W.toStack)))ᶜ :=
        isClosed_closure.isOpen_compl
      have hnonempty : ((closure ({f ηZ} :
          Set (dmFiniteTypeProperStacks.points W.W.toStack)))ᶜ).Nonempty :=
        Set.nonempty_compl.mpr hne
      have hd : Dense (closure ({f ηZ} :
          Set (dmFiniteTypeProperStacks.points W.W.toStack)))ᶜ :=
        hopen.dense hnonempty
      have hpre_dense := hdense _ hopen hd
      have hpre_open : IsOpen (f ⁻¹' (closure ({f ηZ} :
          Set (dmFiniteTypeProperStacks.points W.W.toStack)))ᶜ) :=
        hopen.preimage hf
      have hηZ_in : ηZ ∈ f ⁻¹' (closure ({f ηZ} :
          Set (dmFiniteTypeProperStacks.points W.W.toStack)))ᶜ := by
        by_contra hnot
        have huniv : (Set.univ : Set (dmFiniteTypeProperStacks.points Z.W.toStack)) ⊆
            (f ⁻¹' (closure ({f ηZ} : Set (dmFiniteTypeProperStacks.points W.W.toStack)))ᶜ)ᶜ :=
          hηZ.def.symm ▸ closure_minimal (Set.singleton_subset_iff.mpr hnot)
            hpre_open.isClosed_compl
        have hmem := hpre_dense ηZ
        have hemp : f ⁻¹' (closure ({f ηZ} :
            Set (dmFiniteTypeProperStacks.points W.W.toStack)))ᶜ = ∅ :=
          Set.eq_empty_of_forall_notMem fun q hq => huniv (Set.mem_univ q) hq
        rw [hemp, closure_empty] at hmem
        exact hmem
      exact hηZ_in (subset_closure (Set.mem_singleton (f ηZ)))
    exact hgen.eq hηW
  have hstackmap_f : ∀ z, stackPointsMap φZ.left z = f z := by
    obtain ⟨f0, hf0c, hf0eq⟩ := stackPoints_map_continuous φZ.left
    have hfeq : f0 = stackPointsMap φZ.left := by
      funext w
      induction w using Quot.ind with
      | _ a =>
        rcases a with ⟨S, hS, x⟩
        rw [stackPointsMap_mk]
        exact hf0eq ⟨S, hS, x⟩
    have hf0eq' : ∀ (T : Scheme.{u})
        (t : StackInGroupoids.Hom (schemeStack T) Z.W.toStack) (s : T),
        f0 (dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack T t s) =
          dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T (t.vcomp φZ.left) s := by
      intro T t s
      rw [hfeq, dmFiniteTypeProperStacks_pointOfScheme, dmFiniteTypeProperStacks_pointOfScheme]
      exact stackPointsMap_ofScheme_comp t φZ.left s
    have h1 : f = f0 :=
      (points_map_continuous_existsUnique φZ.left).unique ⟨hf, hpoints⟩ ⟨hf0c, hf0eq'⟩
    intro z
    rw [← hfeq, h1]
  -- Build a point `rF : StackPoints Fst` mapping to `ηZ` and `StackPoints.ofScheme id ηU`.
  have hexact : ∀ {A : StackInGroupoids.{u}}
      {a b : StackFieldPoint A.toSchPseudofunctor},
      Relation.EqvGen StackPoints.Rel a b →
      ∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (i : L ⟶ a.S) (j : L ⟶ b.S),
        Nonempty ((A.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj a.x ≅
          (A.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj b.x) := by
    intro A a b hab
    induction hab with
    | rel _ _ hrel => exact StackPoints.rel_iff.mp hrel
    | refl a => exact ⟨a.S, a.isSpecOfField, 𝟙 _, 𝟙 _, ⟨Iso.refl _⟩⟩
    | symm _ _ _ ih =>
      obtain ⟨L, hL, i, j, ⟨e⟩⟩ := ih
      exact ⟨L, hL, j, i, ⟨e.symm⟩⟩
    | trans _ _ _ _ _ ih₁ ih₂ => exact StackPoints.rel_trans ih₁ ih₂
  let ηZ_sp : StackPoints Z.W.toStack := ηZ
  let uPt : StackPoints (schemeStack UW.toScheme) :=
    StackPoints.ofScheme (Pseudofunctor.StrongTrans.id (schemeStack UW.toScheme).toSchPseudofunctor) ηU
  obtain ⟨⟨S₁, hS₁, x₁⟩, hx₁⟩ := StackPoints.exists_rep ηZ_sp
  obtain ⟨⟨S₂, hS₂, x₂⟩, hx₂⟩ := StackPoints.exists_rep uPt
  have hfg_raw : stackPointsMap aW uPt = stackPointsMap φZ.left ηZ_sp := by
    have h1 : stackPointsMap aW uPt = gW ηU := by
      rw [hgW_eq]
      have h1a := stackPointsMap_ofScheme_comp
        (Pseudofunctor.StrongTrans.id (schemeStack UW.toScheme).toSchPseudofunctor) aW ηU
      have h1b := StackPoints.ofScheme_eq_of_modification
        (Pseudofunctor.StrongTrans.leftUnitor aW).hom.as ηU
      exact h1a.trans h1b
    have h2 : stackPointsMap φZ.left ηZ_sp = f ηZ := hstackmap_f ηZ
    exact (h1.trans haW_ηU).trans (hfηZ.symm.trans h2.symm)
  have hfg : (Quot.mk _ ⟨S₂, hS₂, (aW.app (.mk (op S₂))).toFunctor.obj x₂⟩ :
        StackPoints W.W.toStack) =
      Quot.mk _ ⟨S₁, hS₁, (φZ.left.app (.mk (op S₁))).toFunctor.obj x₁⟩ := by
    have hL : stackPointsMap aW uPt =
        Quot.mk _ ⟨S₂, hS₂, (aW.app (.mk (op S₂))).toFunctor.obj x₂⟩ := by
      have h := congrArg (fun p : StackPoints (schemeStack UW.toScheme) => stackPointsMap aW p) hx₂
      exact h.symm.trans (stackPointsMap_mk aW S₂ hS₂ x₂)
    have hR : stackPointsMap φZ.left ηZ_sp =
        Quot.mk _ ⟨S₁, hS₁, (φZ.left.app (.mk (op S₁))).toFunctor.obj x₁⟩ := by
      have h := congrArg (fun p : StackPoints Z.W.toStack => stackPointsMap φZ.left p) hx₁
      exact h.symm.trans (stackPointsMap_mk φZ.left S₁ hS₁ x₁)
    exact hL.symm.trans (hfg_raw.trans hR)
  have heqv : Relation.EqvGen StackPoints.Rel
      (⟨S₂, hS₂, (aW.app (.mk (op S₂))).toFunctor.obj x₂⟩ :
        StackFieldPoint W.W.toStack.toSchPseudofunctor)
      (⟨S₁, hS₁, (φZ.left.app (.mk (op S₁))).toFunctor.obj x₁⟩ :
        StackFieldPoint W.W.toStack.toSchPseudofunctor) := by
    apply StackPoints.mk_eq_mk.mp
    rw [StackPoints.mk_eq_quot_mk, StackPoints.mk_eq_quot_mk]
    exact hfg
  obtain ⟨L, hL, iL, jL, ⟨eL⟩⟩ := hexact heqv
  let xL := (Z.W.toStack.toSchPseudofunctor.map jL.op.toLoc).toFunctor.obj x₁
  let zL := ((schemeStack UW.toScheme).toSchPseudofunctor.map iL.op.toLoc).toFunctor.obj x₂
  have eW : (aW.app (.mk (op L))).toFunctor.obj zL ≅
      (φZ.left.app (.mk (op L))).toFunctor.obj xL :=
    (Cat.Hom.toNatIso (aW.naturality iL.op.toLoc)).app x₂ ≪≫ eL ≪≫
      (Cat.Hom.toNatIso (φZ.left.naturality jL.op.toLoc)).symm.app x₁
  let yL : Fst.toSchPseudofunctor.obj (.mk (op L)) :=
    Limits.CategoricalPullback.mk xL zL eW.symm
  let rF : dmFiniteTypeProperStacks.points Fst := StackPoints.mk ⟨L, hL, yL⟩
  have hr1 : stackPointsMap fstF rF = ηZ := by
    have hfst : stackPointsMap fstF rF = StackPoints.mk ⟨L, hL, xL⟩ :=
      stackPointsMap_mk fstF L hL yL
    exact hfst.trans ((StackPoints.mk_eq_of_pullback_iso hL hS₁ hL (𝟙 L) jL
      ((Cat.Hom.toNatIso (Z.W.toStack.toSchPseudofunctor.mapId (.mk (op L)))).app xL)).trans hx₁)
  have hr2 : stackPointsMap sndF rF = uPt := by
    have hsnd : stackPointsMap sndF rF = StackPoints.mk ⟨L, hL, zL⟩ :=
      stackPointsMap_mk sndF L hL yL
    exact hsnd.trans ((StackPoints.mk_eq_of_pullback_iso hL hS₂ hL (𝟙 L) iL
      ((Cat.Hom.toNatIso ((schemeStack UW.toScheme).toSchPseudofunctor.mapId (.mk (op L)))).app zL)).trans hx₂)
  have hcPtsSurj : Function.Surjective
      (fun q : P₀ => dmFiniteTypeProperStacks.pointOfScheme Fst P₀ c q) :=
    (points_atlas_and_space_agreement.2 AFst).2.2
  obtain ⟨q₀, hq₀⟩ := hcPtsSurj rF
  have hq₀_Z : StackPoints.ofScheme bZ₀ q₀ = ηZ := by
    have h1 := stackPointsMap_ofScheme_comp c fstF q₀
    have h2 : stackPointsMap fstF (StackPoints.ofScheme c q₀) = ηZ :=
      (congrArg (fun p : StackPoints Fst => stackPointsMap fstF p)
        ((dmFiniteTypeProperStacks_pointOfScheme c q₀).symm.trans hq₀)).trans hr1
    exact h1.symm.trans h2
  have hq₀_U : ψ₀ q₀ = ηU := by
    have h1 := stackPointsMap_ofScheme_comp c sndF q₀
    have h1' : StackPoints.ofScheme pU₀ q₀ = uPt :=
      h1.symm.trans ((congrArg (fun p : StackPoints Fst => stackPointsMap sndF p)
        ((dmFiniteTypeProperStacks_pointOfScheme c q₀).symm.trans hq₀)).trans hr2)
    have h2 : StackPoints.ofScheme pU₀ q₀ =
        StackPoints.ofScheme (Pseudofunctor.StrongTrans.id
          (schemeStack UW.toScheme).toSchPseudofunctor) (ψ₀ q₀) := by
      let fψ : StackInGroupoids.Hom (schemeStack P₀) (schemeStack UW.toScheme) :=
        HodgeAtoms.Stack.ofPresheafHom (yoneda.map ψ₀)
      have hpU : pU₀ = fψ :=
        hψ₀eq.trans (HodgeAtoms.schemeStackMap_def ψ₀)
      have hru : StackPoints.ofScheme fψ q₀ =
          StackPoints.ofScheme (fψ.vcomp (Pseudofunctor.StrongTrans.id
            (schemeStack UW.toScheme).toSchPseudofunctor)) q₀ :=
        StackPoints.ofScheme_eq_of_modification (Pseudofunctor.StrongTrans.rightUnitor fψ).inv.as q₀
      exact (congrArg (fun m => StackPoints.ofScheme m q₀) hpU).trans
        (hru.trans (StackPoints.ofScheme_precomp _ ψ₀ q₀))
    have h3 : StackPoints.ofScheme (Pseudofunctor.StrongTrans.id
          (schemeStack UW.toScheme).toSchPseudofunctor) (ψ₀ q₀) =
        StackPoints.ofScheme (Pseudofunctor.StrongTrans.id
          (schemeStack UW.toScheme).toSchPseudofunctor) ηU :=
      h2.symm.trans h1'
    exact (isHomeomorph_stackPointsOfScheme_id UW.toScheme).injective h3
  -- Step 4: Take an affine open `Q ⊆ P₀` containing `q₀` inside `(StackPoints.ofScheme bZ₀) ⁻¹' B`.
  have hpreB_open : IsOpen ((StackPoints.ofScheme bZ₀) ⁻¹' B) :=
    (StackPoints.isOpen_iff_ofScheme.mp hBopen) P₀ bZ₀
  let PB : P₀.Opens := ⟨(StackPoints.ofScheme bZ₀) ⁻¹' B, hpreB_open⟩
  have hq₀_PB : q₀ ∈ PB := by
    show StackPoints.ofScheme bZ₀ q₀ ∈ B
    rw [hq₀_Z]
    exact hηZ_B
  obtain ⟨Q, hQaff, hq₀Q, hQsub⟩ := exists_isAffineOpen_mem_and_subset (U := PB) (x := q₀) hq₀_PB
  have : IsAffine Q.toScheme := hQaff
  let ψQ : Q.toScheme ⟶ UW.toScheme := Q.ι ≫ ψ₀
  have : LocallyOfFiniteType ψ₀ := hψ₀LFT
  have : LocallyOfFiniteType ψQ := inferInstance
  have : IsAffineHom ψQ := inferInstance
  -- Step 5: Generic flatness on `ψQ : Q.toScheme ⟶ UW.toScheme`!
  obtain ⟨U₁, hU₁dense, hψ₁Flat, hψ₁LFP⟩ := Stacks.GenericFlatness.exists_dense_flat ψQ
  have : AlgebraicGeometry.Flat (ψQ ∣_ U₁) := hψ₁Flat
  have : AlgebraicGeometry.LocallyOfFinitePresentation (ψQ ∣_ U₁) := hψ₁LFP
  have : AlgebraicGeometry.UniversallyOpen (ψQ ∣_ U₁) :=
    AlgebraicGeometry.UniversallyOpen.of_flat (ψQ ∣_ U₁)
  have hηU_U₁ : ηU ∈ U₁ := by
    by_contra hnot
    have huniv : (Set.univ : Set UW.toScheme) ⊆ (U₁ : Set UW.toScheme)ᶜ :=
      hηU.def.symm ▸ closure_minimal (Set.singleton_subset_iff.mpr hnot) U₁.isOpen.isClosed_compl
    obtain ⟨x, hx⟩ := hU₁dense.nonempty
    exact huniv (Set.mem_univ x) hx
  have hq₀_preU₁ : (⟨q₀, hq₀Q⟩ : Q.toScheme) ∈ ψQ ⁻¹ᵁ U₁ := by
    show ψQ ⟨q₀, hq₀Q⟩ ∈ U₁
    change ψ₀ q₀ ∈ U₁
    rw [hq₀_U]
    exact hηU_U₁
  -- Image `U₂` of `ψQ ∣_ U₁` is nonempty open in `U₁.toScheme`!
  have hrange_open : IsOpen (Set.range (ψQ ∣_ U₁)) := by
    rw [← Set.image_univ]
    exact (Scheme.Hom.isOpenMap (ψQ ∣_ U₁)) _ isOpen_univ
  let U₂ : U₁.toScheme.Opens := ⟨Set.range (ψQ ∣_ U₁), hrange_open⟩
  let Q₁ : Scheme.{u} := (ψQ ⁻¹ᵁ U₁).toScheme
  let ψ₂ : Q₁ ⟶ U₂.toScheme :=
    IsOpenImmersion.lift U₂.ι (ψQ ∣_ U₁) (by rw [Scheme.Opens.range_ι]; exact Set.Subset.rfl)
  have hψ₂_fac : ψ₂ ≫ U₂.ι = ψQ ∣_ U₁ := IsOpenImmersion.lift_fac _ _ _
  have hψ₂Flat : AlgebraicGeometry.Flat ψ₂ := by
    apply AlgebraicGeometry.Flat.of_stalkMap
    intro q
    have hcomp : AlgebraicGeometry.Flat (ψ₂ ≫ U₂.ι) := hψ₂_fac.symm ▸ hψ₁Flat
    have hfl : ((ψ₂ ≫ U₂.ι).stalkMap q).hom.Flat := AlgebraicGeometry.Flat.stalkMap (ψ₂ ≫ U₂.ι) q
    rw [Scheme.Hom.stalkMap_comp] at hfl
    have hbij : Function.Bijective (U₂.ι.stalkMap (ψ₂ q)).hom :=
      ConcreteCategory.bijective_of_isIso (U₂.ι.stalkMap (ψ₂ q))
    exact (RingHom.Flat.comp_iff_of_bijective_right hbij).mp hfl
  have hψ₂LFT : AlgebraicGeometry.LocallyOfFiniteType ψ₂ := by
    have : LocallyOfFiniteType (ψ₂ ≫ U₂.ι) := hψ₂_fac.symm ▸ inferInstance
    exact AlgebraicGeometry.locallyOfFiniteType_of_comp ψ₂ U₂.ι
  have hψ₂Surj : AlgebraicGeometry.Surjective ψ₂ := by
    refine ⟨fun u => ?_⟩
    obtain ⟨q, hq⟩ := u.2
    refine ⟨q, ?_⟩
    apply U₂.ι.isOpenEmbedding.injective
    have h := congrArg (fun f : Q₁ ⟶ U₁.toScheme => f q) hψ₂_fac
    exact h.trans hq
  have hU₂ne : Nonempty U₂.toScheme :=
    ⟨ψ₂ ⟨⟨q₀, hq₀Q⟩, hq₀_preU₁⟩⟩
  -- Build the restricted charts `aW₂` and `bZ₂` and the 2-isomorphism `η₂`.
  let ιU₂ : U₂.toScheme ⟶ UW.toScheme := U₂.ι ≫ U₁.ι
  let ιQ₁ : Q₁ ⟶ P₀ := (ψQ ⁻¹ᵁ U₁).ι ≫ Q.ι
  have hsq_scheme : ψ₂ ≫ ιU₂ = ιQ₁ ≫ ψ₀ := by
    dsimp only [ιU₂, ιQ₁]
    rw [← Category.assoc, hψ₂_fac, morphismRestrict_ι, Category.assoc]
  let aW₂ : StackInGroupoids.Hom (schemeStack U₂.toScheme) W.W.toStack :=
    (HodgeAtoms.Stack.ofPresheafHom (yoneda.map ιU₂)).vcomp aW
  let bZ₂ : StackInGroupoids.Hom (schemeStack Q₁) Z.W.toStack :=
    (HodgeAtoms.Stack.ofPresheafHom (yoneda.map ιQ₁)).vcomp bZ₀
  have haW₂ : IsRepresentableWith (HoldsViaSome @Etale) aW₂ :=
    compositionRepresentableEtale _ aW
      ((isEtaleSpaceHom_iff _).1 ((schemeYoneda_morphism_isEtale_iff _ _ ιU₂).1 inferInstance)) haW
  have hbZ₂ : IsRepresentableWith (HoldsViaSome @Etale) bZ₂ :=
    compositionRepresentableEtale _ bZ₀
      ((isEtaleSpaceHom_iff _).1 ((schemeYoneda_morphism_isEtale_iff _ _ ιQ₁).1 inferInstance)) hbZ₀
  have hη₂ : Nonempty (@Iso ((schemeStack Q₁).toSchPseudofunctor ⟶ W.W.toStack.toSchPseudofunctor)
      (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack Q₁).toSchPseudofunctor) (G := W.W.toStack.toSchPseudofunctor))
      ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map ψ₂)).vcomp aW₂)
      (bZ₂.vcomp φZ.left)) :=
    strongTrans_iso_of_scheme_square φZ.left aW c fstF sndF ηF ψ₀ hψ₀eq ιU₂ ιQ₁ ψ₂ hsq_scheme
  have hU₂A : ∀ u : U₂.toScheme,
      dmFiniteTypeProperStacks.pointOfScheme W.W.toStack U₂.toScheme aW₂ u ∈ A := by
    intro u
    rw [dmFiniteTypeProperStacks_pointOfScheme, StackPoints.ofScheme_precomp,
      ← dmFiniteTypeProperStacks_pointOfScheme]
    exact haW_A (ιU₂ u)
  have hQ₁B : ∀ q : Q₁,
      dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack Q₁ bZ₂ q ∈ B := by
    intro q
    rw [dmFiniteTypeProperStacks_pointOfScheme, StackPoints.ofScheme_precomp]
    exact hQsub ((ψQ ⁻¹ᵁ U₁).ι q).2
  exact ⟨U₂.toScheme, Q₁, aW₂, haW₂, bZ₂, hbZ₂, ψ₂, hψ₂Flat, hψ₂Surj, hψ₂LFT,
    hη₂, hU₂ne, hU₂A, hQ₁B⟩

/-- If the pullback of `r` along `φZ` vanishes on a dense open `B` and we have a flat surjective
chart pair `(U₂, Q₁, ψ₂)` over `A` and `B`, then `r` represents the zero rational section on `W`. -/
private theorem rationalSection_eq_zero_of_flat_surjective_chart
    {B0 : Scheme.{u}} {X Y : StackOver B0}
    (W : IntegralClosedSubstack Y) (Z : IntegralClosedSubstack X)
    (hWDM : IsDeligneMumford W.W.toStack) (hZDM : IsDeligneMumford Z.W.toStack)
    (φ : StackInGroupoids.Hom Z.W.toStack W.W.toStack)
    (F : SheafOfModules.{u + 1} (structureSheaf W.W.toStack.toSchPseudofunctor))
    (f : dmFiniteTypeProperStacks.points Z.W.toStack →
      dmFiniteTypeProperStacks.points W.W.toStack)
    (hf : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology Z.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) f)
    (hpoints : ∀ (S : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack S) Z.W.toStack) (x : S),
      f (dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack S t x) =
        dmFiniteTypeProperStacks.pointOfScheme W.W.toStack S
          (Pseudofunctor.StrongTrans.vcomp t φ) x)
    (hdense : ∀ A : Set (dmFiniteTypeProperStacks.points W.W.toStack),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology Z.W.toStack) (f ⁻¹' A))
    (r : rationalSectionRepresentative W.W.toStack F)
    (B : {s : Set (dmFiniteTypeProperStacks.points Z.W.toStack) //
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology Z.W.toStack) s ∧
        @Dense _ (dmFiniteTypeProperStacks.pointsTopology Z.W.toStack) s})
    (hB : B.1 ⊆ (rationalSectionRepresentative.pullback φ hZDM hWDM F f hf hpoints hdense r).1.1)
    (hVanish : ∀ (V : AlgebraicSpaceEtaleObject Z.W.toStack.toSchPseudofunctor)
      (hV : ∀ (T : Scheme.{u})
        (g : AlgSpace.ofScheme.obj T ⟶ V.V) (t : T),
        dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack T
          (Pseudofunctor.StrongTrans.vcomp
            (HodgeAtoms.Stack.ofPresheafHom g.hom) V.v) t ∈ B.1),
      ((rationalSectionRepresentative.pullback φ hZDM hWDM F f hf hpoints hdense r).2.1
          (Opposite.op ⟨V, fun T g t => hB (hV T g t)⟩) :
        (rationalSectionPullbackTarget φ hZDM hWDM F).val.presheaf.obj (Opposite.op V)) =
        (0 : (rationalSectionPullbackTarget φ hZDM hWDM F).val.presheaf.obj (Opposite.op V)))
    (U₂ Q₁ : Scheme.{u})
    (aW₂ : StackInGroupoids.Hom (schemeStack U₂) W.W.toStack)
    (haW₂ : IsRepresentableWith (HoldsViaSome @Etale) aW₂)
    (bZ₂ : StackInGroupoids.Hom (schemeStack Q₁) Z.W.toStack)
    (hbZ₂ : IsRepresentableWith (HoldsViaSome @Etale) bZ₂)
    (ψ₂ : Q₁ ⟶ U₂) [AlgebraicGeometry.Flat ψ₂] [AlgebraicGeometry.Surjective ψ₂]
    [AlgebraicGeometry.LocallyOfFiniteType ψ₂]
    (η₂ : @Iso ((schemeStack Q₁).toSchPseudofunctor ⟶ W.W.toStack.toSchPseudofunctor)
      (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack Q₁).toSchPseudofunctor) (G := W.W.toStack.toSchPseudofunctor))
      ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map ψ₂)).vcomp aW₂)
      (bZ₂.vcomp φ))
    (hU₂ne : Nonempty U₂)
    (hU₂A : ∀ u : U₂, dmFiniteTypeProperStacks.pointOfScheme W.W.toStack U₂ aW₂ u ∈ r.denseOpen.val)
    (hQ₁B : ∀ q : Q₁, dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack Q₁ bZ₂ q ∈ B.1) :
    (rationalSection.mk r : rationalSection W.W.toStack F) =
      zeroRationalSection W.W.toStack F := by
  classical
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology W.W.toStack
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points Z.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology Z.W.toStack
  have : IrreducibleSpace (dmFiniteTypeProperStacks.points W.W.toStack) := W.irreducible
  -- Define the dense open `C = range (pointOfScheme aW₂) ⊆ r.denseOpen.val`.
  let C : Set (dmFiniteTypeProperStacks.points W.W.toStack) :=
    Set.range (fun u : U₂ => dmFiniteTypeProperStacks.pointOfScheme W.W.toStack U₂ aW₂ u)
  have hCsubA : C ⊆ r.denseOpen.val := by
    rintro _ ⟨u, rfl⟩
    exact hU₂A u
  have hCopen : IsOpen C := by
    have haWfl : IsRepresentableWith
        (HoldsViaSome (fun {V₁ W₁ : Scheme.{u}} (h : V₁ ⟶ W₁) =>
          Flat h ∧ LocallyOfFinitePresentation h)) aW₂ := by
      refine ⟨haW₂.1, haW₂.2.1, fun T t => ?_⟩
      obtain ⟨R, hR⟩ := haW₂.2.2 T t
      obtain ⟨π, hπ⟩ := (holdsViaSome_iff_exists R.toBase).mp hR
      exact ⟨R, (holdsViaSome_iff_exists R.toBase).mpr
        ⟨π, by have := hπ; exact ⟨inferInstance, inferInstance⟩⟩⟩
    have h1 : IsOpen (StackPoints.ofScheme aW₂ '' Set.univ) :=
      etaleAtlas_isOpenMap aW₂ haWfl _ isOpen_univ
    rw [Set.image_univ] at h1
    exact h1
  obtain ⟨u₂₀⟩ := hU₂ne
  have hCdense : Dense C := hCopen.dense ⟨_, ⟨u₂₀, rfl⟩⟩
  let C_open : {s : Set (dmFiniteTypeProperStacks.points W.W.toStack) //
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) s ∧
        @Dense _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) s} :=
    ⟨C, hCopen, hCdense⟩
  let rC : rationalSectionRepresentative W.W.toStack F :=
    rationalSectionRepresentative.mk C_open
      ⟨fun V => r.sectionData.val (op ⟨V.unop.1, fun T g t => hCsubA (V.unop.2 T g t)⟩),
        fun {V₁ V₂} m => by
          let P : ObjectProperty (AlgebraicSpaceEtaleObject W.W.toStack.toSchPseudofunctor) :=
            fun V => ∀ (T : Scheme.{u}) (g : AlgSpace.ofScheme.obj T ⟶ V.V) (t : T),
              dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T
                (Pseudofunctor.StrongTrans.vcomp
                  (HodgeAtoms.Stack.ofPresheafHom g.hom) V.v) t ∈ r.denseOpen.1
          let a : P.FullSubcategory := ⟨V₁.unop.1, fun T g t => hCsubA (V₁.unop.2 T g t)⟩
          let b : P.FullSubcategory := ⟨V₂.unop.1, fun T g t => hCsubA (V₂.unop.2 T g t)⟩
          exact Functor.sections_property r.sectionData (j := op a) (j' := op b)
            (Quiver.Hom.op (ObjectProperty.homMk m.unop.hom : b ⟶ a))⟩
  let zC : rationalSectionRepresentative W.W.toStack F :=
    rationalSectionRepresentative.mk C_open
      ⟨fun V => (0 : F.val.presheaf.obj (Opposite.op V.unop.1)),
        fun _ => map_zero (F.val.presheaf.map _).hom⟩
  let uC := rationalSectionRepresentative.toSheafHom hWDM F rC
  let zC_hom := rationalSectionRepresentative.toSheafHom hWDM F zC
  -- Prove `uC = zC_hom` by checking on every geometric-point stalk (conservative family).
  have hsheaf_eq : uC = zC_hom := by
    apply ((geometricPoints_conservative (X := W.W.toStack)).jointlyFaithful
      (Type (u + 1))).map_injective
    rintro ⟨p, ⟨x, ⟨e_x⟩⟩⟩
    let Tx : Scheme.{u} := Spec (CommRingCat.of x.K)
    let k₀ : Tx := IsLocalRing.closedPoint x.K
    let wx : dmFiniteTypeProperStacks.points W.W.toStack :=
      dmFiniteTypeProperStacks.pointOfScheme W.W.toStack Tx x.point k₀
    by_cases hwx : wx ∈ C
    · -- Case 2: `wx ∈ C`. Lift `x` to `s : Tx ⟶ U₂`, then to `t : Tx ⟶ Q₁`.
      obtain ⟨u, hu⟩ := hwx
      -- Show `x` lifts along `aW₂` to `s : Tx ⟶ U₂` with `aW₂(s) ≅ x.point(𝟙 Tx)`.
      have hhexact : ∀ {A : StackInGroupoids.{u}}
          {a b : StackFieldPoint A.toSchPseudofunctor},
          Relation.EqvGen StackPoints.Rel a b →
          ∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (i : L ⟶ a.S) (j : L ⟶ b.S),
            Nonempty ((A.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj a.x ≅
              (A.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj b.x) := by
        intro A a b hab
        induction hab with
        | rel _ _ hrel => exact StackPoints.rel_iff.mp hrel
        | refl a => exact ⟨a.S, a.isSpecOfField, 𝟙 _, 𝟙 _, ⟨Iso.refl _⟩⟩
        | symm _ _ _ ih =>
          obtain ⟨L, hL, i, j, ⟨e⟩⟩ := ih
          exact ⟨L, hL, j, i, ⟨e.symm⟩⟩
        | trans _ _ _ _ _ ih₁ ih₂ => exact StackPoints.rel_trans ih₁ ih₂
      obtain ⟨R, hR⟩ := haW₂.2.2 Tx x.point
      obtain ⟨π, hπEt⟩ := (holdsViaSome_iff_exists R.toBase).mp hR
      have : AlgebraicGeometry.Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπEt
      have : AlgebraicGeometry.LocallyOfFiniteType (yoneda.preimage (π.a ≫ R.toBase)) :=
        inferInstance
      -- `π.U` is nonempty because `aW₂(u) = wx` gives a common-field object in `R.space`.
      have hπUne : Nonempty π.U := by
        have hrel_pt : StackPoints.ofScheme aW₂ u = StackPoints.ofScheme x.point k₀ := hu
        rw [StackPoints.ofScheme_eq_ofObj, StackPoints.ofScheme_eq_ofObj] at hrel_pt
        have hu_rep : StackPoints.ofObj ((aW₂.app (.mk (op U₂))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (U₂ ⟶ U₂)) from ⟨⟨𝟙 U₂⟩⟩)) u =
            StackPoints.mk ⟨Spec (U₂.residueField u),
              ⟨U₂.residueField u, Field.toIsField _, ⟨Iso.refl _⟩⟩,
              (W.W.toStack.toSchPseudofunctor.map
                (U₂.fromSpecResidueField u).op.toLoc).toFunctor.obj
                ((aW₂.app (.mk (op U₂))).toFunctor.obj ⟨⟨𝟙 U₂⟩⟩)⟩ := rfl
        have hx_rep : StackPoints.ofObj ((x.point.app (.mk (op Tx))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (Tx ⟶ Tx)) from ⟨⟨𝟙 Tx⟩⟩)) k₀ =
            StackPoints.mk ⟨Spec (Tx.residueField k₀),
              ⟨Tx.residueField k₀, Field.toIsField _, ⟨Iso.refl _⟩⟩,
              (W.W.toStack.toSchPseudofunctor.map
                (Tx.fromSpecResidueField k₀).op.toLoc).toFunctor.obj
                ((x.point.app (.mk (op Tx))).toFunctor.obj ⟨⟨𝟙 Tx⟩⟩)⟩ := rfl
        rw [hu_rep, hx_rep] at hrel_pt
        obtain ⟨L, hL, iL, jL, ⟨eL⟩⟩ := hhexact (StackPoints.mk_eq_mk.mp hrel_pt)
        let fU : L ⟶ U₂ := iL ≫ U₂.fromSpecResidueField u
        let fT : L ⟶ Tx := jL ≫ Tx.fromSpecResidueField k₀
        have eU : (aW₂.app (.mk (op L))).toFunctor.obj ⟨⟨fU⟩⟩ ≅
            (W.W.toStack.toSchPseudofunctor.map iL.op.toLoc).toFunctor.obj
              ((W.W.toStack.toSchPseudofunctor.map
                (U₂.fromSpecResidueField u).op.toLoc).toFunctor.obj
                ((aW₂.app (.mk (op U₂))).toFunctor.obj ⟨⟨𝟙 U₂⟩⟩)) :=
          (aW₂.app (.mk (op L))).toFunctor.mapIso
              (eqToIso (congrArg (fun m => ULift.up (Discrete.mk m)) (Category.comp_id fU).symm)) ≪≫
            ((Cat.Hom.toNatIso (aW₂.naturality fU.op.toLoc)).app ⟨⟨𝟙 U₂⟩⟩) ≪≫
            (Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapComp
              (U₂.fromSpecResidueField u).op.toLoc iL.op.toLoc)).app _
        have eT : (x.point.app (.mk (op L))).toFunctor.obj ⟨⟨fT⟩⟩ ≅
            (W.W.toStack.toSchPseudofunctor.map jL.op.toLoc).toFunctor.obj
              ((W.W.toStack.toSchPseudofunctor.map
                (Tx.fromSpecResidueField k₀).op.toLoc).toFunctor.obj
                ((x.point.app (.mk (op Tx))).toFunctor.obj ⟨⟨𝟙 Tx⟩⟩)) :=
          (x.point.app (.mk (op L))).toFunctor.mapIso
              (eqToIso (congrArg (fun m => ULift.up (Discrete.mk m)) (Category.comp_id fT).symm)) ≪≫
            ((Cat.Hom.toNatIso (x.point.naturality fT.op.toLoc)).app ⟨⟨𝟙 Tx⟩⟩) ≪≫
            (Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapComp
              (Tx.fromSpecResidueField k₀).op.toLoc jL.op.toLoc)).app _
        let objL : Limits.CategoricalPullback (aW₂.app (.mk (op L))).toFunctor
            (x.point.app (.mk (op L))).toFunctor :=
          ⟨⟨⟨fU⟩⟩, ⟨⟨fT⟩⟩, eU ≪≫ eL ≪≫ eT.symm⟩
        have : (R.equiv (op L)).IsEquivalence := R.isEquivalence (op L)
        let ξL : R.space.obj (op L) := ((R.equiv (op L)).objPreimage objL).down.as
        let ξMap : yoneda.obj L ⟶ R.space := yonedaEquiv.symm ξL
        let hr := π.isEtaleAtlas.relativelyRepresentable
        have hqSurj : AlgebraicGeometry.Surjective (hr.snd ξMap) :=
          π.isEtaleAtlas.surjective_snd ξMap
        obtain ⟨kF, hkF, ⟨eLF⟩⟩ := hL
        let _ : Field kF := hkF.toField
        obtain ⟨z₀, -⟩ := hqSurj.surj (eLF.inv (IsLocalRing.closedPoint kF))
        exact ⟨(yoneda.preimage (hr.fst ξMap)) z₀⟩
      obtain ⟨z₀⟩ := hπUne
      obtain ⟨w₀, hw₀, -⟩ :=
        isClosed_univ.isLocallyClosed.exists_rationalPoint_mem
          (yoneda.preimage (π.a ≫ R.toBase)) ⟨z₀, trivial⟩
      let ξ₀ : R.space.obj (op Tx) := π.a.app (op Tx) w₀
      let obj₀ := (R.equiv (op Tx)).obj ⟨⟨ξ₀⟩⟩
      let s : Tx ⟶ U₂ := obj₀.fst.down.as
      have hsnd : obj₀.snd.down.as = 𝟙 Tx := by
        have h1 : obj₀.snd.down.as = (π.a ≫ R.toBase).app (op Tx) w₀ := rfl
        let fπ := yoneda.preimage (π.a ≫ R.toBase)
        have hfπ : yoneda.map fπ = π.a ≫ R.toBase := yoneda.map_preimage (π.a ≫ R.toBase)
        have h2 : (π.a ≫ R.toBase).app (op Tx) w₀ = w₀ ≫ fπ := by
          rw [← hfπ]; rfl
        exact h1.trans (h2.trans hw₀)
      let ηS₀ : (aW₂.app ⟨op Tx⟩).toFunctor.obj (ULift.up (Discrete.mk s)) ≅
          (x.point.app ⟨op Tx⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 Tx))) :=
        obj₀.iso ≪≫ (x.point.app ⟨op Tx⟩).toFunctor.mapIso
          (eqToIso (congrArg (fun m => ULift.up (Discrete.mk m)) hsnd))
      -- Lift `s : Tx ⟶ U₂` along the surjective locally-of-finite-type morphism `ψ₂ : Q₁ ⟶ U₂`.
      have : AlgebraicGeometry.Surjective (Limits.pullback.snd ψ₂ s) := inferInstance
      have : AlgebraicGeometry.LocallyOfFiniteType (Limits.pullback.snd ψ₂ s) := inferInstance
      obtain ⟨z₁, -⟩ := (‹AlgebraicGeometry.Surjective (Limits.pullback.snd ψ₂ s)›).surj k₀
      obtain ⟨w₁, hw₁, -⟩ :=
        isClosed_univ.isLocallyClosed.exists_rationalPoint_mem
          (Limits.pullback.snd ψ₂ s) ⟨z₁, trivial⟩
      let t : Tx ⟶ Q₁ := w₁ ≫ Limits.pullback.fst ψ₂ s
      have htf : t ≫ ψ₂ = s := by
        dsimp only [t]
        rw [Category.assoc, Limits.pullback.condition, ← Category.assoc, hw₁, Category.id_comp]
      -- Construct the geometric point `y` of `Z.W.toStack` lifting `x` via `t` and `bZ₂`.
      let y : GeometricPoint Z.W.toStack :=
        ⟨x.K, (HodgeAtoms.Stack.ofPresheafHom (yoneda.map t)).vcomp bZ₂⟩
      let ηT : (bZ₂.app ⟨op Tx⟩).toFunctor.obj (ULift.up (Discrete.mk t)) ≅
          (y.point.app ⟨op Tx⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 Tx))) :=
        (bZ₂.app ⟨op Tx⟩).toFunctor.mapIso
          (eqToIso (congrArg (fun m => ULift.up (Discrete.mk m)) (Category.id_comp t).symm))
      let i1 := (aW₂.app ⟨op Tx⟩).toFunctor.mapIso
        (eqToIso (congrArg (fun m => ULift.up (Discrete.mk m)) htf.symm))
      let i2 : (aW₂.app ⟨op Tx⟩).toFunctor.obj (ULift.up (Discrete.mk (t ≫ ψ₂))) ≅
          (φ.app ⟨op Tx⟩).toFunctor.obj ((bZ₂.app ⟨op Tx⟩).toFunctor.obj (ULift.up (Discrete.mk t))) :=
        { hom := (η₂.hom.as.app ⟨op Tx⟩).toNatTrans.app (ULift.up (Discrete.mk t))
          inv := (η₂.inv.as.app ⟨op Tx⟩).toNatTrans.app (ULift.up (Discrete.mk t))
          hom_inv_id :=
            congrArg (fun m => (m.as.app ⟨op Tx⟩).toNatTrans.app (ULift.up (Discrete.mk t)))
              η₂.hom_inv_id
          inv_hom_id :=
            congrArg (fun m => (m.as.app ⟨op Tx⟩).toNatTrans.app (ULift.up (Discrete.mk t)))
              η₂.inv_hom_id }
      let i3 := (φ.app ⟨op Tx⟩).toFunctor.mapIso ηT
      let ηS : (aW₂.app ⟨op Tx⟩).toFunctor.obj (ULift.up (Discrete.mk s)) ≅
          (φ.app ⟨op Tx⟩).toFunctor.obj
            ((y.point.app ⟨op Tx⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 Tx)))) :=
        (i1 ≪≫ i2) ≪≫ i3
      have hcompatSq :
          ((φ.app ⟨op Tx⟩).toFunctor.map ηT.hom) ≫ ηS.inv =
            ((η₂.symm.hom.as.app ⟨op Tx⟩).toNatTrans.app (ULift.up (Discrete.mk t))) ≫
              (aW₂.app ⟨op Tx⟩).toFunctor.map
                (eqToHom (congrArg (fun m => ULift.up (Discrete.mk m)) htf)) := by
        have hstep1 : i3.hom ≫ ηS.inv = i2.inv ≫ i1.inv :=
          (Category.assoc i3.hom i3.inv (i2.inv ≫ i1.inv)).symm.trans
            ((congrArg (· ≫ (i2.inv ≫ i1.inv)) i3.hom_inv_id).trans (Category.id_comp _))
        have hi1 : i1.inv =
            (aW₂.app ⟨op Tx⟩).toFunctor.map
              (eqToHom (congrArg (fun m => ULift.up (Discrete.mk m)) htf)) := rfl
        exact hstep1.trans (congrArg (i2.inv ≫ ·) hi1)
      -- Match site points `p` (on `W`) and `p'` (on `Z`) along `φ`.
      obtain ⟨p', ⟨e_y⟩⟩ := exists_point_geometricPointEtaleFiber hZDM y.point
      obtain ⟨q, ⟨hqSheaf⟩, ⟨hqFiber⟩⟩ := exists_point_sheafFiber_inducedEtale φ hWDM hZDM p'
      obtain ⟨isoSec⟩ := sectionPairFunctor_sheafFiber_of_charts φ hWDM hZDM p' y e_y
        aW₂ haW₂ bZ₂ hbZ₂ ψ₂ η₂ s t htf ηT
      have e_val : (x.point.app ⟨op Tx⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 Tx))) ≅
          ((y.point.vcomp φ).app ⟨op Tx⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 Tx))) :=
        ηS₀.symm ≪≫ ηS
      obtain ⟨e_xy⟩ := geometricPointEtaleFiber_iso_of_val_iso x.point (y.point.vcomp φ) e_val
      have e_pq : p.fiber ≅ q.fiber := e_x ≪≫ e_xy ≪≫ isoSec.symm ≪≫ hqFiber.symm
      let fL := (inducedEtaleRingedToposMorphism φ hWDM hZDM).geometric.L
      have e_match : p.sheafFiber (A := Type (u + 1)) ≅ fL ⋙ p'.sheafFiber (A := Type (u + 1)) :=
        Stacks.CategoryTheory.GrothendieckTopology.Point.sheafFiberIsoOfFiberIso p q e_pq ≪≫ hqSheaf
      -- Faithfully flat structure-map stalk at `p'` from our flat chart `(U₂, Q₁, ψ₂)`.
      have hff : RingHom.FaithfullyFlat
          (((p'.sheafFiber (A := CommRingCat.{u + 1})).map
            (inducedEtaleRingedToposMorphism φ hWDM hZDM).structureMap).hom) :=
        faithfullyFlat_structureMap_stalk_of_flatChart φ hWDM hZDM p' y e_y
          U₂ aW₂ haW₂ Q₁ bZ₂ hbZ₂ ψ₂ η₂.symm s t htf ηT ηS hcompatSq
      -- Show `(p'.sheafFiber _).obj (fL.obj (a Z_C))` is a subsingleton.
      have hsub : Subsingleton
          ((p'.sheafFiber (A := Type (u + 1))).obj
            (fL.obj ((presheafToSheaf (etaleTopology W.W.toStack.toSchPseudofunctor)
              (Type (u + 1))).obj (denseOpenSubterminal W.W.toStack C)))) := by
        constructor
        intro a₁ a₂
        let iso1 := e_match.symm.app ((presheafToSheaf (etaleTopology W.W.toStack.toSchPseudofunctor)
          (Type (u + 1))).obj (denseOpenSubterminal W.W.toStack C)) ≪≫
          (p.presheafToSheafCompSheafFiberIso (Type (u + 1))).app
            (denseOpenSubterminal W.W.toStack C)
        suffices h : iso1.hom a₁ = iso1.hom a₂ by
          have h' := congrArg iso1.inv h
          simpa using h'
        obtain ⟨V, zv, h₁, h₂, ha₁, ha₂⟩ :=
          p.toPresheafFiber_jointly_surjective₂ (A := Type (u + 1))
            (P := denseOpenSubterminal W.W.toStack C) (iso1.hom a₁) (iso1.hom a₂)
        rw [← ha₁, ← ha₂]
        have heq : h₁ = h₂ := by
          cases h₁ with | up h₁ =>
          cases h₂ with | up h₂ =>
          cases h₁ with | up _ =>
          cases h₂ with | up _ =>
          rfl
        rw [heq]
      -- Construct the étale object `Qobj` of `Z` over `B` and over `f ⁻¹' C`, with a lift at `p'`.
      let Qobj : AlgebraicSpaceEtaleObject Z.W.toStack.toSchPseudofunctor :=
        ⟨AlgSpace.ofScheme.obj Q₁, bZ₂, hbZ₂⟩
      have hQobjB : ∀ (T : Scheme.{u}) (g : AlgSpace.ofScheme.obj T ⟶ Qobj.V) (q : T),
          dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack T
            (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom g.hom) Qobj.v) q ∈ B.1 := by
        intro T g q
        let g' : T ⟶ Q₁ := yoneda.preimage g.hom
        have hg' : yoneda.map g' = g.hom := yoneda.map_preimage g.hom
        have h1 : StackPoints.ofScheme
            ((HodgeAtoms.Stack.ofPresheafHom (g.hom : yoneda.obj T ⟶ yoneda.obj Q₁)).vcomp bZ₂) q =
            StackPoints.ofScheme bZ₂ (g' q) := by
          rw [← hg']
          exact StackPoints.ofScheme_precomp bZ₂ g' q
        change StackPoints.ofScheme
          ((HodgeAtoms.Stack.ofPresheafHom (g.hom : yoneda.obj T ⟶ yoneda.obj Q₁)).vcomp bZ₂) q ∈ B.1
        rw [h1]
        exact (dmFiniteTypeProperStacks_pointOfScheme bZ₂ (g' q)) ▸ hQ₁B (g' q)
      have hQobjC : ∀ (T : Scheme.{u}) (g : AlgSpace.ofScheme.obj T ⟶ Qobj.V) (q : T),
          dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack T
            (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom g.hom) Qobj.v) q ∈
            f ⁻¹' C := by
        intro T g q
        show f _ ∈ C
        rw [hpoints]
        let g' : T ⟶ Q₁ := yoneda.preimage g.hom
        have hg' : yoneda.map g' = g.hom := yoneda.map_preimage g.hom
        have hmod : StackPoints.ofScheme
            (((HodgeAtoms.Stack.ofPresheafHom (g.hom : yoneda.obj T ⟶ yoneda.obj Q₁)).vcomp bZ₂).vcomp φ) q =
            StackPoints.ofScheme
              ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map (g' ≫ ψ₂))).vcomp aW₂) q := by
          rw [← hg']
          have h1 := StackPoints.ofScheme_eq_of_modification
            (Pseudofunctor.StrongTrans.associator
              (HodgeAtoms.Stack.ofPresheafHom (yoneda.map g')) bZ₂ φ).hom.as q
          have h2 := StackPoints.ofScheme_eq_of_modification
            (CategoryTheory.Bicategory.whiskerLeft
              (HodgeAtoms.Stack.ofPresheafHom (yoneda.map g')) η₂.inv).as q
          have h3 := StackPoints.ofScheme_eq_of_modification
            (Pseudofunctor.StrongTrans.associator
              (HodgeAtoms.Stack.ofPresheafHom (yoneda.map g'))
              (HodgeAtoms.Stack.ofPresheafHom (yoneda.map ψ₂)) aW₂).inv.as q
          have hcomp : (HodgeAtoms.Stack.ofPresheafHom (yoneda.map g')).vcomp
                (HodgeAtoms.Stack.ofPresheafHom (yoneda.map ψ₂)) =
              HodgeAtoms.Stack.ofPresheafHom (yoneda.map (g' ≫ ψ₂)) := by
            change (Pseudofunctor.ofPresheafMap (yoneda.map g')).vcomp
                (Pseudofunctor.ofPresheafMap (yoneda.map ψ₂)) =
              Pseudofunctor.ofPresheafMap (yoneda.map (g' ≫ ψ₂))
            rw [← HodgeAtoms.schemeStackMap_def, ← HodgeAtoms.schemeStackMap_def]
            exact (schemeStackMap_comp_eq g' ψ₂).symm.trans (HodgeAtoms.schemeStackMap_def (g' ≫ ψ₂))
          exact h1.trans (h2.trans (h3.trans (congrArg (fun m => StackPoints.ofScheme (m.vcomp aW₂) q) hcomp)))
        change StackPoints.ofScheme
          (((HodgeAtoms.Stack.ofPresheafHom (g.hom : yoneda.obj T ⟶ yoneda.obj Q₁)).vcomp bZ₂).vcomp φ) q ∈ C
        rw [hmod, StackPoints.ofScheme_precomp]
        exact ⟨(g' ≫ ψ₂) q, dmFiniteTypeProperStacks_pointOfScheme aW₂ ((g' ≫ ψ₂) q)⟩
      -- Lift `y` to an element `zQ : p'.fiber.obj Qobj`.
      let zQ_val : geometricPointEtaleFiberValue y.point Qobj :=
        { fst := Discrete.mk ()
          snd := ULift.up (Discrete.mk t)
          iso := ηT.symm }
      let zQ : p'.fiber.obj Qobj :=
        e_y.inv.app Qobj (cast (congrArg (fun G => G.obj Qobj)
          (geometricPointEtaleFiber_eq_functor y.point)).symm zQ_val)
      -- Unique section `ξC` of `fL(a Z_C)` over `Qobj`.
      let HC := Classical.choice (inverseImage_denseOpenSubterminal_unique φ hZDM hWDM
        f hpoints C hCopen Qobj hQobjC)
      let ξC : (fL.obj ((presheafToSheaf (etaleTopology W.W.toStack.toSchPseudofunctor)
          (Type (u + 1))).obj (denseOpenSubterminal W.W.toStack C))).obj.obj (op Qobj) :=
        HC.default
      -- Prove `fL.map uC ≫ unit` and `fL.map zC_hom ≫ unit` both send `ξC` to `0` on `Qobj`.
      let U_unit := rationalSectionPullbackUnit φ hZDM hWDM F
      have huC_val : ((fL.map uC).hom ≫ U_unit).app (op Qobj) ξC = 0 := by
        let incl : denseOpenSubterminal W.W.toStack C ⟶
            denseOpenSubterminal W.W.toStack r.denseOpen.val :=
          { app := fun V => TypeCat.ofHom fun z => ⟨⟨fun T g q => hCsubA (z.down.down T g q)⟩⟩
            naturality := fun _ _ _ => rfl }
        have hpre : incl ≫ rationalSectionRepresentative.toSubterminalHom hWDM F r =
            rationalSectionRepresentative.toSubterminalHom hWDM F rC := by
          ext V z
          rfl
        have hsh : (presheafToSheaf (etaleTopology W.W.toStack.toSchPseudofunctor)
              (Type (u + 1))).map incl ≫
            rationalSectionRepresentative.toSheafHom hWDM F r = uC := by
          unfold uC rationalSectionRepresentative.toSheafHom
          rw [← Adjunction.homEquiv_naturality_left_symm, hpre]
        let HA := Classical.choice (inverseImage_denseOpenSubterminal_unique φ hZDM hWDM
          f hpoints r.denseOpen.val r.denseOpen.property.1 Qobj
          (fun T g q => hCsubA (hQobjC T g q)))
        have h1 : ((fL.map uC).hom ≫ U_unit).app (op Qobj) ξC =
            U_unit.app (op Qobj)
              ((fL.map (rationalSectionRepresentative.toSheafHom hWDM F r)).hom.app (op Qobj)
                ((fL.map ((presheafToSheaf _ _).map incl)).hom.app (op Qobj) ξC)) := by
          have h0 := congrArg (fun m => U_unit.app (op Qobj) ((fL.map m).hom.app (op Qobj) ξC))
            hsh.symm
          rw [Functor.map_comp] at h0
          exact h0
        have h2 : U_unit.app (op Qobj)
              ((fL.map (rationalSectionRepresentative.toSheafHom hWDM F r)).hom.app (op Qobj)
                ((fL.map ((presheafToSheaf _ _).map incl)).hom.app (op Qobj) ξC)) =
            U_unit.app (op Qobj)
              ((fL.map (rationalSectionRepresentative.toSheafHom hWDM F r)).hom.app (op Qobj)
                HA.default) :=
          congrArg (fun z => U_unit.app (op Qobj)
            ((fL.map (rationalSectionRepresentative.toSheafHom hWDM F r)).hom.app (op Qobj) z))
            (@Subsingleton.elim _ (@Unique.instSubsingleton _ HA) _ _)
        have h3 : U_unit.app (op Qobj)
              ((fL.map (rationalSectionRepresentative.toSheafHom hWDM F r)).hom.app (op Qobj)
                HA.default) =
            (rationalSectionRepresentative.pullback φ hZDM hWDM F f hf hpoints hdense r).2.1
              (Opposite.op ⟨Qobj, fun T g q => hB (hQobjB T g q)⟩) := by
          change U_unit.app (op Qobj)
              ((fL.map (rationalSectionRepresentative.toSheafHom hWDM F r)).hom.app (op Qobj)
                HA.default) =
            U_unit.app (op Qobj)
              ((fL.map (rationalSectionRepresentative.toSheafHom hWDM F r)).hom.app (op Qobj)
                (Classical.choice (α := Unique _) _).default)
          exact congrArg (fun z => U_unit.app (op Qobj)
            ((fL.map (rationalSectionRepresentative.toSheafHom hWDM F r)).hom.app (op Qobj) z))
            (@Subsingleton.elim _ (@Unique.instSubsingleton _ HA) _ _)
        exact h1.trans (h2.trans (h3.trans (hVanish Qobj hQobjB)))
      have hzC_val : ((fL.map zC_hom).hom ≫ U_unit).app (op Qobj) ξC =
          (0 : (rationalSectionPullbackTarget φ hZDM hWDM F).val.presheaf.obj (Opposite.op Qobj)) := by
        -- `zC_hom = uC ≫ |0|`, and `rationalSectionPullbackUnit_natural` transfers `0` through `U_unit`.
        let zeroSheaf :=
          (sheafCompose (etaleTopology W.W.toStack.toSchPseudofunctor)
            (CategoryTheory.forget AddCommGrpCat.{u + 1})).map
            ((SheafOfModules.toSheaf _).map
              ((SheafOfModules.restrictScalars.{u + 1}
                (structureSheafComparison W.W.toStack).hom).map (0 : F ⟶ F)))
        have hpre0 : rationalSectionRepresentative.toSubterminalHom hWDM F zC =
            rationalSectionRepresentative.toSubterminalHom hWDM F rC ≫ zeroSheaf.hom := by
          ext V z
          rfl
        have hsh0 : zC_hom = uC ≫ zeroSheaf := by
          unfold zC_hom uC rationalSectionRepresentative.toSheafHom
          rw [← Adjunction.homEquiv_naturality_right_symm, hpre0]
          rfl
        have hnat := rationalSectionPullbackUnit_natural φ hZDM hWDM (0 : F ⟶ F)
        have h0apply := ConcreteCategory.congr_hom
          (congrArg (fun τ => τ.app (op Qobj)) hnat) ((fL.map uC).hom.app (op Qobj) ξC)
        have hcomp0 : ((fL.map zC_hom).hom ≫ U_unit).app (op Qobj) ξC =
            ((fL.map zeroSheaf).hom ≫ U_unit).app (op Qobj) ((fL.map uC).hom.app (op Qobj) ξC) := by
          rw [hsh0, Functor.map_comp]
          rfl
        rw [hcomp0, h0apply]
        dsimp only [NatTrans.comp_app, types_comp_apply, Functor.whiskerRight_app]
        have huC' : U_unit.app (op Qobj) ((fL.map uC).hom.app (op Qobj) ξC) =
            (0 : (rationalSectionPullbackTarget φ hZDM hWDM F).val.presheaf.obj (Opposite.op Qobj)) :=
          huC_val
        change (((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Z.W.toStack).inv).map
            ((CategoryTheory.Sheaf.modulePullback (structureSheafCommRing W.W.toStack.toSchPseudofunctor)
              (structureSheafCommRing Z.W.toStack.toSchPseudofunctor)
              (inducedEtaleRingedToposMorphism φ hWDM hZDM)).map
              ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison W.W.toStack).hom).map
                (0 : F ⟶ F)))).val.app (op Qobj)).hom
          (U_unit.app (op Qobj) ((fL.map uC).hom.app (op Qobj) ξC)) =
          (0 : (rationalSectionPullbackTarget φ hZDM hWDM F).val.presheaf.obj (Opposite.op Qobj))
        rw [huC']
        exact map_zero _
      -- Compare `p'.sheafFiber.map (fL.map uC)` and `p'.sheafFiber.map (fL.map zC_hom)` on `ξC`.
      have hp'_eq : (p'.sheafFiber (A := Type (u + 1))).map (fL.map uC) =
          (p'.sheafFiber (A := Type (u + 1))).map (fL.map zC_hom) := by
        let P_C := (fL.obj ((presheafToSheaf (etaleTopology W.W.toStack.toSchPseudofunctor)
          (Type (u + 1))).obj (denseOpenSubterminal W.W.toStack C))).obj
        let P_T := (rationalSectionPullbackTarget φ hZDM hWDM F).val.presheaf ⋙
          CategoryTheory.forget AddCommGrpCat.{u + 1}
        apply ConcreteCategory.hom_ext
        intro α
        have hα : α = p'.toPresheafFiber (A := Type (u + 1)) Qobj zQ P_C ξC :=
          Subsingleton.elim α (p'.toPresheafFiber (A := Type (u + 1)) Qobj zQ P_C ξC)
        rw [hα]
        apply rationalSectionPullbackUnit_presheafFiber_injective φ hZDM hWDM F p' hff
        have hL : p'.presheafFiber.map U_unit
              ((p'.sheafFiber (A := Type (u + 1))).map (fL.map uC)
                (p'.toPresheafFiber (A := Type (u + 1)) Qobj zQ P_C ξC)) =
            p'.toPresheafFiber (A := Type (u + 1)) Qobj zQ P_T
              (((fL.map uC).hom ≫ U_unit).app (op Qobj) ξC) := by
          have h1 := p'.toPresheafFiber_naturality_apply (A := Type (u + 1))
            (fL.map uC).hom Qobj zQ ξC
          have h2 := p'.toPresheafFiber_naturality_apply (A := Type (u + 1))
            U_unit Qobj zQ ((fL.map uC).hom.app (op Qobj) ξC)
          exact (congrArg (p'.presheafFiber.map U_unit) h1).trans h2
        have hR : p'.presheafFiber.map U_unit
              ((p'.sheafFiber (A := Type (u + 1))).map (fL.map zC_hom)
                (p'.toPresheafFiber (A := Type (u + 1)) Qobj zQ P_C ξC)) =
            p'.toPresheafFiber (A := Type (u + 1)) Qobj zQ P_T
              (((fL.map zC_hom).hom ≫ U_unit).app (op Qobj) ξC) := by
          have h1 := p'.toPresheafFiber_naturality_apply (A := Type (u + 1))
            (fL.map zC_hom).hom Qobj zQ ξC
          have h2 := p'.toPresheafFiber_naturality_apply (A := Type (u + 1))
            U_unit Qobj zQ ((fL.map zC_hom).hom.app (op Qobj) ξC)
          exact (congrArg (p'.presheafFiber.map U_unit) h1).trans h2
        rw [hL, hR, huC_val, hzC_val]
        rfl
      -- Transport equality back across `e_match : p.sheafFiber ≅ fL ⋙ p'.sheafFiber`.
      have hnat1 := e_match.hom.naturality uC
      have hnat2 := e_match.hom.naturality zC_hom
      have h3 : (p.sheafFiber (A := Type (u + 1))).map uC ≫ e_match.hom.app _ =
          (p.sheafFiber (A := Type (u + 1))).map zC_hom ≫ e_match.hom.app _ := by
        rw [hnat1, hnat2]
        exact congrArg (e_match.hom.app _ ≫ ·) hp'_eq
      exact (cancel_mono (e_match.hom.app _)).mp h3
    · -- Case 1: `wx ∉ C`. Then `p.sheafFiber (a Z_C)` is empty!
      apply ConcreteCategory.hom_ext
      intro α
      exfalso
      let α' := (p.presheafToSheafCompSheafFiberIso (Type (u + 1))).hom.app
        (denseOpenSubterminal W.W.toStack C) α
      obtain ⟨V, zv, hV, -⟩ := p.toPresheafFiber_jointly_surjective (A := Type (u + 1))
        (P := denseOpenSubterminal W.W.toStack C) α'
      let zv' : geometricPointEtaleFiberValue x.point V :=
        cast (congrArg (fun G => G.obj V) (geometricPointEtaleFiber_eq_functor x.point))
          (e_x.hom.app V zv)
      let gV : AlgSpace.ofScheme.obj Tx ⟶ V.V := ObjectProperty.homMk (yonedaEquiv.symm zv'.snd.down.as)
      have hmemC : dmFiniteTypeProperStacks.pointOfScheme W.W.toStack Tx
          ((HodgeAtoms.Stack.ofPresheafHom gV.hom).vcomp V.v) k₀ ∈ C :=
        hV.down.down Tx gV k₀
      have hwx_eq : wx = dmFiniteTypeProperStacks.pointOfScheme W.W.toStack Tx
          ((HodgeAtoms.Stack.ofPresheafHom gV.hom).vcomp V.v) k₀ := by
        have hL : wx = StackPoints.ofObj ((x.point.app (.mk (op Tx))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (Tx ⟶ Tx)) from ⟨⟨𝟙 Tx⟩⟩)) k₀ :=
          (dmFiniteTypeProperStacks_pointOfScheme x.point k₀).trans
            (StackPoints.ofScheme_eq_ofObj x.point k₀)
        have hR : dmFiniteTypeProperStacks.pointOfScheme W.W.toStack Tx
              ((HodgeAtoms.Stack.ofPresheafHom gV.hom).vcomp V.v) k₀ =
            StackPoints.ofObj
              ((((HodgeAtoms.Stack.ofPresheafHom gV.hom).vcomp V.v).app (.mk (op Tx))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (Tx ⟶ Tx)) from ⟨⟨𝟙 Tx⟩⟩)) k₀ :=
          (dmFiniteTypeProperStacks_pointOfScheme
            ((HodgeAtoms.Stack.ofPresheafHom gV.hom).vcomp V.v) k₀).trans
            (StackPoints.ofScheme_eq_ofObj
              ((HodgeAtoms.Stack.ofPresheafHom gV.hom).vcomp V.v) k₀)
        refine hL.trans (Eq.trans ?_ hR.symm)
        have hobj : (((HodgeAtoms.Stack.ofPresheafHom gV.hom).vcomp V.v).app (.mk (op Tx))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (Tx ⟶ Tx)) from ⟨⟨𝟙 Tx⟩⟩) =
            (V.v.app (.mk (op Tx))).toFunctor.obj zv'.snd := by
          have hgV : gV.hom.app (op Tx) (𝟙 Tx) = zv'.snd.down.as :=
            Equiv.apply_symm_apply yonedaEquiv zv'.snd.down.as
          cases hzv : zv'.snd with | up z1 =>
          cases z1 with | mk z2 =>
          rw [hzv] at hgV
          exact congrArg (fun w => (V.v.app (.mk (op Tx))).toFunctor.obj (ULift.up (Discrete.mk w)))
            hgV
        have hiso : (x.point.app (.mk (op Tx))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (Tx ⟶ Tx)) from ⟨⟨𝟙 Tx⟩⟩) ≅
            (((HodgeAtoms.Stack.ofPresheafHom gV.hom).vcomp V.v).app (.mk (op Tx))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (Tx ⟶ Tx)) from ⟨⟨𝟙 Tx⟩⟩) :=
          zv'.iso ≪≫ eqToIso hobj.symm
        let resk : Spec (Tx.residueField k₀) ⟶ Tx := Tx.fromSpecResidueField k₀
        have hSpecL : IsSpecOfField (Spec (Tx.residueField k₀)) :=
          ⟨Tx.residueField k₀, Field.toIsField _, ⟨Iso.refl _⟩⟩
        exact StackPoints.mk_eq_of_pullback_iso hSpecL hSpecL hSpecL (𝟙 _) (𝟙 _)
          (((Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapId (.mk (op _)))).app _) ≪≫
            (W.W.toStack.toSchPseudofunctor.map resk.op.toLoc).toFunctor.mapIso hiso ≪≫
            ((Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapId (.mk (op _)))).app _).symm)
      exact hwx (hwx_eq ▸ hmemC)
  -- From `uC = zC_hom`, deduce `rC` vanishes on every étale object over `C`, hence `mk r = 0`.
  have hsub_eq : rationalSectionRepresentative.toSubterminalHom hWDM F rC =
      rationalSectionRepresentative.toSubterminalHom hWDM F zC := by
    have h := congrArg ((sheafificationAdjunction
      (etaleTopology W.W.toStack.toSchPseudofunctor) (Type (u + 1))).homEquiv
      (denseOpenSubterminal W.W.toStack C) _) hsheaf_eq
    exact (Equiv.apply_symm_apply _ _).symm.trans (h.trans (Equiv.apply_symm_apply _ _))
  apply rationalSection.sound
  refine ⟨C_open, fun x hx => ⟨hCsubA hx, trivial⟩, fun V => ?_⟩
  have h1 := ConcreteCategory.congr_hom
    (congrArg (fun τ : denseOpenSubterminal W.W.toStack C ⟶ _ => τ.app (op V.unop.1)) hsub_eq)
    (show (denseOpenSubterminal W.W.toStack C).obj (op V.unop.1) from ⟨⟨V.unop.2⟩⟩)
  exact h1

/-- Nonvanishing of the pullback of a nonzero rational section `s` along `φ` given its
dominant continuous point map `f` and flat surjective charts over pairs of dense opens. -/
private theorem sectionDivisor_flatPullback_nonvanishing
    {B0 : Scheme.{u}} {X Y : StackOver B0}
    (W : IntegralClosedSubstack Y) (Z : IntegralClosedSubstack X)
    (hZDM : IsDeligneMumford Z.W.toStack) (hWDM : IsDeligneMumford W.W.toStack)
    (φ : StackInGroupoids.Hom Z.W.toStack W.W.toStack)
    (F : SheafOfModules.{u + 1} (structureSheaf W.W.toStack.toSchPseudofunctor))
    (s : rationalSection W.W.toStack F)
    (hs : s ≠ zeroRationalSection W.W.toStack F)
    (f : dmFiniteTypeProperStacks.points Z.W.toStack →
      dmFiniteTypeProperStacks.points W.W.toStack)
    (hf : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology Z.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) f)
    (hpoints : ∀ (S : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack S) Z.W.toStack) (x : S),
      f (dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack S t x) =
        dmFiniteTypeProperStacks.pointOfScheme W.W.toStack S
          (Pseudofunctor.StrongTrans.vcomp t φ) x)
    (hdense : ∀ A : Set (dmFiniteTypeProperStacks.points W.W.toStack),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology Z.W.toStack) (f ⁻¹' A))
    (hchart : ∀ (A : Set (dmFiniteTypeProperStacks.points W.W.toStack)),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) A →
      ∀ (B : Set (dmFiniteTypeProperStacks.points Z.W.toStack)),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology Z.W.toStack) B →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology Z.W.toStack) B →
      ∃ (U₂ Q₁ : Scheme.{u})
        (aW₂ : StackInGroupoids.Hom (schemeStack U₂) W.W.toStack)
        (_ : IsRepresentableWith (HoldsViaSome @Etale) aW₂)
        (bZ₂ : StackInGroupoids.Hom (schemeStack Q₁) Z.W.toStack)
        (_ : IsRepresentableWith (HoldsViaSome @Etale) bZ₂)
        (ψ₂ : Q₁ ⟶ U₂),
        AlgebraicGeometry.Flat ψ₂ ∧
        AlgebraicGeometry.Surjective ψ₂ ∧
        AlgebraicGeometry.LocallyOfFiniteType ψ₂ ∧
        Nonempty (@Iso ((schemeStack Q₁).toSchPseudofunctor ⟶ W.W.toStack.toSchPseudofunctor)
          (Pseudofunctor.StrongTrans.homCategory
            (F := (schemeStack Q₁).toSchPseudofunctor) (G := W.W.toStack.toSchPseudofunctor))
          ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map ψ₂)).vcomp aW₂)
          (bZ₂.vcomp φ)) ∧
        Nonempty U₂ ∧
        (∀ u : U₂, dmFiniteTypeProperStacks.pointOfScheme W.W.toStack U₂ aW₂ u ∈ A) ∧
        (∀ q : Q₁, dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack Q₁ bZ₂ q ∈ B)) :
    rationalSectionPullback φ hZDM hWDM F f hf hpoints hdense s ≠
      zeroRationalSection Z.W.toStack (rationalSectionPullbackTarget φ hZDM hWDM F) := by
  have hstep : ∀ r : rationalSectionRepresentative W.W.toStack F,
      (rationalSection.mk r : rationalSection W.W.toStack F) ≠ zeroRationalSection W.W.toStack F →
      rationalSectionPullback φ hZDM hWDM F f hf hpoints hdense (rationalSection.mk r) ≠
        zeroRationalSection Z.W.toStack (rationalSectionPullbackTarget φ hZDM hWDM F) := by
    intro r hne hcontra
    have hmk : (rationalSection.mk (rationalSectionRepresentative.pullback φ hZDM hWDM F
          f hf hpoints hdense r) :
        rationalSection Z.W.toStack (rationalSectionPullbackTarget φ hZDM hWDM F)) =
        zeroRationalSection Z.W.toStack (rationalSectionPullbackTarget φ hZDM hWDM F) :=
      (rationalSectionPullback_quotMk φ hZDM hWDM F f hf hpoints hdense r).symm.trans hcontra
    obtain ⟨B, hB, hVanish⟩ := rationalSection_mk_eq_zero_gives_dense_open_vanish
      (rationalSectionPullbackTarget φ hZDM hWDM F)
      (rationalSectionRepresentative.pullback φ hZDM hWDM F f hf hpoints hdense r) hmk
    obtain ⟨U₂, Q₁, aW₂, haW₂, bZ₂, hbZ₂, ψ₂, hψ₂Flat, hψ₂Surj, hψ₂LFT,
      ⟨η₂⟩, hU₂ne, hU₂A, hQ₁B⟩ :=
      hchart r.denseOpen.val r.denseOpen.property.1 r.denseOpen.property.2 B.1 B.2.1 B.2.2
    have := hψ₂Flat
    have := hψ₂Surj
    have := hψ₂LFT
    exact hne (rationalSection_eq_zero_of_flat_surjective_chart W Z hWDM hZDM φ F
      f hf hpoints hdense r B hB hVanish U₂ Q₁ aW₂ haW₂ bZ₂ hbZ₂ ψ₂ η₂ hU₂ne hU₂A hQ₁B)
  exact @rationalSection.inductionOn _ _
    (fun s => s ≠ zeroRationalSection W.W.toStack F →
      rationalSectionPullback φ hZDM hWDM F f hf hpoints hdense s ≠
        zeroRationalSection Z.W.toStack (rationalSectionPullbackTarget φ hZDM hWDM F)) s hstep hs

/-- The induced morphism from a reduced inverse-image component `Z` to `W` over `g`,
with its continuous point-space map preserving density of opens, and the pullback of
`s` along it nonzero. -/
@[blueprint "section_divisor_flat_pullback_morphism"]
theorem sectionDivisor_flatPullback_morphism
    (K : Type u) [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (g : StackOver.Hom X Y) (hg : IsFlatMorphismDMStacks g.left)
    (W : IntegralClosedSubstack Y)
    (F : SheafOfModules.{u + 1} (structureSheaf W.W.toStack.toSchPseudofunctor))
    (s : rationalSection W.W.toStack F)
    (hs : s ≠ zeroRationalSection W.W.toStack F)
    (Z : IntegralClosedSubstack X) (hZ : IsInverseImageComponent g W Z) :
    ∃ (φZ : StackOver.Hom (Z.W.toStackOver X) (W.W.toStackOver Y))
      (hcomm : Nonempty
        (((show Z.W.toStack.toSchPseudofunctor ⟶ W.W.toStack.toSchPseudofunctor from
            φZ.left) ≫
          (show W.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
            (ClosedSubstack.inclusionOver Y W.W).left)) ≅
        ((show Z.W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
            (ClosedSubstack.inclusionOver X Z.W).left) ≫
          (show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from g.left))))
      (f : dmFiniteTypeProperStacks.points Z.W.toStack →
          dmFiniteTypeProperStacks.points W.W.toStack)
      (hf : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology Z.W.toStack)
        (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) f)
      (hpoints : ∀ (S : Scheme.{u})
        (t : StackInGroupoids.Hom (schemeStack S) Z.W.toStack) (x : S),
        f (dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack S t x) =
          dmFiniteTypeProperStacks.pointOfScheme W.W.toStack S
            (Pseudofunctor.StrongTrans.vcomp t φZ.left) x)
      (hdense : ∀ A : Set (dmFiniteTypeProperStacks.points W.W.toStack),
        @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) A →
        @Dense _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) A →
        @Dense _ (dmFiniteTypeProperStacks.pointsTopology Z.W.toStack) (f ⁻¹' A)),
      rationalSectionPullback φZ.left
          (wholeIntegralClosedSubstack X Z).isDeligneMumford
          (wholeIntegralClosedSubstack Y W).isDeligneMumford F f hf hpoints hdense s ≠
        zeroRationalSection Z.W.toStack _ := by
  classical
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology _
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points Z.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology _
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points Y.X) :=
    dmFiniteTypeProperStacks.pointsTopology _
  have hZcont : IsContainedInInverseImage g.left W.W Z.W := hZ.1
  have hmem : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (w : Z.W.toStack.toSchPseudofunctor.obj T),
      W.W.objects.prop T (((Pseudofunctor.StrongTrans.vcomp
        (Z.W.inclusionOver X).left g.left).app T).toFunctor.obj w) :=
    fun T w => isContainedInInverseImage_apply hZcont T w.obj w.property
  let φZ : StackOver.Hom (Z.W.toStackOver X) (W.W.toStackOver Y) :=
    Z.W.liftOver W.W g hmem
  have hfac : φZ.left.vcomp (W.W.inclusionOver Y).left =
      (Z.W.inclusionOver X).left.vcomp g.left :=
    W.W.lift_comp_inclusion _ hmem
  have hcomm : Nonempty
      (((show Z.W.toStack.toSchPseudofunctor ⟶ W.W.toStack.toSchPseudofunctor from
          φZ.left) ≫
        (show W.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
          (ClosedSubstack.inclusionOver Y W.W).left)) ≅
      ((show Z.W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
          (ClosedSubstack.inclusionOver X Z.W).left) ≫
        (show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from g.left))) :=
    ⟨eqToIso hfac⟩
  obtain ⟨f, ⟨hf, hpoints⟩, -⟩ := points_map_continuous_existsUnique φZ.left
  obtain ⟨ηW, hηW⟩ := integral_points_generic W
  obtain ⟨⟨L₀, hL₀, y⟩, hy⟩ :=
    Quot.exists_rep (show StackPoints W.W.toStack from ηW)
  have hηW' : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack)
      (show dmFiniteTypeProperStacks.points W.W.toStack from
        Quot.mk _ ⟨L₀, hL₀, y⟩) Set.univ := hy ▸ hηW
  have hZdom : ∀ (Wc : ClosedSubstack Y.X), Wc ≤ W.W →
      W.W ≤ Wc ∨ ¬ IsContainedInInverseImage g.left Wc Z.W :=
    flat_components_dominate hX hY g hg W Z hZ
  obtain ⟨L, hL, w, ⟨T, t, x, hzgen, hxeq⟩, hw2⟩ :=
    inverse_image_component_over_generic_point hX hY g W L₀ hL₀ y hηW' Z hZcont hZdom
  have hfgen : f (dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack T t x) = ηW := by
    obtain ⟨ι, hιemb, hιmk⟩ := W.W.exists_isClosedEmbedding_points
    apply hιemb.isEmbedding.injective
    have hιeq : ∀ q : dmFiniteTypeProperStacks.points W.W.toStack,
        ι q = stackPointsMap (W.W.inclusionOver Y).left q := by
      intro q
      obtain ⟨⟨S, hS, a⟩, hq⟩ := Quot.exists_rep (show StackPoints W.W.toStack from q)
      have e1 : ι q = (Quot.mk _ ⟨S, hS, a.obj⟩ :
          dmFiniteTypeProperStacks.points Y.X) := by
        rw [← hq]
        exact hιmk ⟨S, hS, a⟩
      have e2 : (Quot.mk _ ⟨S, hS, a.obj⟩ :
            dmFiniteTypeProperStacks.points Y.X) =
          Quot.mk _ ⟨S, hS,
            ((W.W.inclusionOver Y).left.app (.mk (Opposite.op S))).toFunctor.obj a⟩ := rfl
      have e3 : Quot.mk _ ⟨S, hS,
            ((W.W.inclusionOver Y).left.app (.mk (Opposite.op S))).toFunctor.obj a⟩ =
          stackPointsMap (W.W.inclusionOver Y).left q := by
        rw [← hq]
        exact (stackPointsMap_mk _ S hS a).symm
      exact e1.trans (e2.trans e3)
    have step1 : ι (f (dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack T t x)) =
        StackPoints.ofScheme ((t.vcomp φZ.left).vcomp (W.W.inclusionOver Y).left) x := by
      have s1a : ι (f (dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack T t x)) =
          ι (dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T
            (t.vcomp φZ.left) x) := congrArg ι (hpoints T t x)
      have s1b : ι (dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T
            (t.vcomp φZ.left) x) =
          stackPointsMap (W.W.inclusionOver Y).left
            (StackPoints.ofScheme (t.vcomp φZ.left) x) := by
        rw [hιeq]
        exact congrArg _ (dmFiniteTypeProperStacks_pointOfScheme _ _)
      have s1c : stackPointsMap (W.W.inclusionOver Y).left
            (StackPoints.ofScheme (t.vcomp φZ.left) x) =
          StackPoints.ofScheme
            ((t.vcomp φZ.left).vcomp (W.W.inclusionOver Y).left) x :=
        stackPointsMap_ofScheme_comp _ _ _
      exact s1a.trans (s1b.trans s1c)
    have step2 : StackPoints.ofScheme ((t.vcomp φZ.left).vcomp (W.W.inclusionOver Y).left) x =
        StackPoints.ofScheme ((t.vcomp (Z.W.inclusionOver X).left).vcomp g.left) x := by
      have hobj : (((t.vcomp φZ.left).vcomp (W.W.inclusionOver Y).left).app
            (.mk (Opposite.op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩) =
          (((t.vcomp (Z.W.inclusionOver X).left).vcomp g.left).app
            (.mk (Opposite.op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩) :=
        congrArg (fun ψ : StackInGroupoids.Hom Z.W.toStack Y.X =>
          (ψ.app (.mk (Opposite.op T))).toFunctor.obj
            ((t.app (.mk (Opposite.op T))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩))) hfac
      rw [StackPoints.ofScheme_eq_ofObj, StackPoints.ofScheme_eq_ofObj, hobj]
    have step3 : StackPoints.ofScheme ((t.vcomp (Z.W.inclusionOver X).left).vcomp g.left) x =
        Quot.mk _ ⟨L, hL, (g.left.app (.mk (Opposite.op L))).toFunctor.obj w.fst⟩ := by
      have s3a : StackPoints.ofScheme ((t.vcomp (Z.W.inclusionOver X).left).vcomp g.left) x =
          stackPointsMap g.left
            (StackPoints.ofScheme (t.vcomp (Z.W.inclusionOver X).left) x) :=
        (stackPointsMap_ofScheme_comp _ _ _).symm
      have s3b : stackPointsMap g.left
            (StackPoints.ofScheme (t.vcomp (Z.W.inclusionOver X).left) x) =
          stackPointsMap g.left
            (show dmFiniteTypeProperStacks.points X.X from
              Quot.mk _ ⟨L, hL, w.fst⟩) := by
        rw [← dmFiniteTypeProperStacks_pointOfScheme]
        exact congrArg _ hxeq
      have s3c : stackPointsMap g.left
            (show dmFiniteTypeProperStacks.points X.X from
              Quot.mk _ ⟨L, hL, w.fst⟩) =
          Quot.mk _ ⟨L, hL, (g.left.app (.mk (Opposite.op L))).toFunctor.obj w.fst⟩ :=
        stackPointsMap_mk _ _ _ _
      exact s3a.trans (s3b.trans s3c)
    have e : (Y.X.toSchPseudofunctor.map (𝟙 L).op.toLoc).toFunctor.obj
          ((g.left.app (.mk (Opposite.op L))).toFunctor.obj w.fst) ≅
        (Y.X.toSchPseudofunctor.map (𝟙 L).op.toLoc).toFunctor.obj
          (((W.W.inclusionOver Y).left.app (.mk (Opposite.op L))).toFunctor.obj w.snd) :=
      ((Cat.Hom.toNatIso (Y.X.toSchPseudofunctor.mapId' (𝟙 L).op.toLoc)).app
        ((g.left.app (.mk (Opposite.op L))).toFunctor.obj w.fst)) ≪≫ w.iso ≪≫
        ((Cat.Hom.toNatIso (Y.X.toSchPseudofunctor.mapId' (𝟙 L).op.toLoc)).app
          (((W.W.inclusionOver Y).left.app (.mk (Opposite.op L))).toFunctor.obj w.snd)).symm
    have step4 : (Quot.mk _ ⟨L, hL, (g.left.app (.mk (Opposite.op L))).toFunctor.obj w.fst⟩ :
        dmFiniteTypeProperStacks.points Y.X) =
        Quot.mk _ ⟨L, hL, w.snd.obj⟩ :=
      StackPoints.mk_eq_of_pullback_iso hL hL hL (𝟙 L) (𝟙 L) e
    have step5 : (Quot.mk _ ⟨L, hL, w.snd.obj⟩ : dmFiniteTypeProperStacks.points Y.X) =
        ι ηW := by
      have s5a : (Quot.mk _ ⟨L, hL, w.snd.obj⟩ : dmFiniteTypeProperStacks.points Y.X) =
          ι (show dmFiniteTypeProperStacks.points W.W.toStack from
            Quot.mk _ ⟨L, hL, w.snd⟩) := (hιmk ⟨L, hL, w.snd⟩).symm
      have s5b : ι (show dmFiniteTypeProperStacks.points W.W.toStack from
            Quot.mk _ ⟨L, hL, w.snd⟩) = ι ηW := by
        rw [hw2, hy]
      exact s5a.trans s5b
    exact step1.trans (step2.trans (step3.trans (step4.trans step5)))
  have hdense : ∀ A : Set (dmFiniteTypeProperStacks.points W.W.toStack),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology Z.W.toStack) (f ⁻¹' A) := by
    intro A hAopen hAdense
    have hηA : ηW ∈ A := by
      by_contra hnot
      have huniv : (Set.univ : Set (dmFiniteTypeProperStacks.points W.W.toStack)) ⊆ Aᶜ :=
        hηW.def.symm ▸ closure_minimal (Set.singleton_subset_iff.mpr hnot)
          hAopen.isClosed_compl
      have hmemη := hAdense ηW
      have hAempty : A = ∅ :=
        Set.eq_empty_of_forall_notMem fun q hq => huniv (Set.mem_univ q) hq
      rw [hAempty, closure_empty] at hmemη
      exact hmemη
    have hzmem : dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack T t x ∈ f ⁻¹' A := by
      show f (dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack T t x) ∈ A
      rw [hfgen]
      exact hηA
    intro q
    have hsub : closure ({dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack T t x} :
        Set (dmFiniteTypeProperStacks.points Z.W.toStack)) ⊆ closure (f ⁻¹' A) :=
      closure_mono (Set.singleton_subset_iff.mpr hzmem)
    have hq : q ∈ closure ({dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack T t x} :
        Set (dmFiniteTypeProperStacks.points Z.W.toStack)) :=
      hzgen.def.symm ▸ Set.mem_univ q
    exact hsub hq
  refine ⟨φZ, hcomm, f, hf, hpoints, hdense, ?_⟩
  exact sectionDivisor_flatPullback_nonvanishing W Z
    (wholeIntegralClosedSubstack X Z).isDeligneMumford
    (wholeIntegralClosedSubstack Y W).isDeligneMumford φZ.left F s hs f hf hpoints hdense
    (exists_flat_surjective_chart_over_opens K hY W Z φZ f hf hpoints hdense)

end HodgeAtoms.Stack
