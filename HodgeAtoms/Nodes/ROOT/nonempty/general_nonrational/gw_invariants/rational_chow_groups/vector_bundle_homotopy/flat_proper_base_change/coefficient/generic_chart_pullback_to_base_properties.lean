module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation

import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.quasi_compact_space_hom.api
import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.separated_to_quasi_separated
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.atlas_str
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.affine_atlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.is_proper_stack_comp_sep.comp_space
import StacksFrontier.AlgebraicGeometry.Spaces.QuasiSeparatedTfae
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.repEtale_to_repSmooth
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.representability_for_artin_clauses_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.lft_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence.bicategoricalEquivalence_hom_app_obj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition.homOfStrongTrans_app
import HodgeAtoms.Nodes.«def».stack_layer.proper_stack_hom
import HodgeAtoms.Nodes.«def».stack_layer.proper_stack_hom.api
import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom.api
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import StacksFrontier.AlgebraicGeometry.Limits.CoproductSeparated
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.alg_space_separated_of_diagonal_closed_map
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProduct_universal
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.space_rep_of_atlas.comp_scheme_map
import HodgeAtoms.Nodes.«def».chow.chow_proper_flat_positive_push.representable_proper_dm_morphism_closed.stack_points_equivalence_homeomorph
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child1
import HodgeAtoms.Nodes.«def».chow.stack_points_scheme
import HodgeAtoms.Nodes.«def».stack_layer.universally_closed_space_hom.api.isClosedMap_of_uc
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.def.stack_layer.representation_source_projection
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_descent_cover_isom_pointwise
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.smooth_surjective_dm_morphism_definition_child2
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_sep.relative_diagonal_test_isom_space_algebraic
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_inertia_of_separated.etale_local_finite_presentation
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_inertia_of_separated.finite_scheme_of_separated_finite_presentation
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_inertia_of_separated.finite_scheme_of_etale_local_finite_scheme
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.pullback_is_algebraic_space
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.dm_stack_fibre_iso_presheaf
import Mathlib.Topology.KrullDimension
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.space_representation_iso_over_base
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.child1_2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.flat_proper_atlas_fibre_iso_presheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_isom_space_of_separated_dm

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory
attribute [local instance] CategoryTheory.Pseudofunctor.StrongTrans.homCategory

private theorem genericChartPullbackToBaseSeparated {K : Type u} [Field K]
    {S X : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack S) (V : IntegralClosedSubstack X)
    (q : StackOver.Hom (W.W.toStackOver S) (V.W.toStackOver X))
    (hq : IsProperMorphismDMStacks (closedSubstack_inherits_stack_properties S W)
      (closedSubstack_inherits_stack_properties X V) q)
    (U' : Scheme.{u})
    (aV' : StackInGroupoids.Hom (schemeStack U') V.W.toStack)
    (R' : SpaceRep q.left aV') :
    IsSeparatedHom R'.toBase := by
  have : ∀ b : Scheme.{u}ᵒᵖ, (R'.equiv b).IsEquivalence := R'.isEquivalence
  let _ : ∀ A : StackInGroupoids.{u}, TopologicalSpace (dmFiniteTypeProperStacks.points A) :=
    dmFiniteTypeProperStacks.pointsTopology
  obtain ⟨δ, eA, eB, hδ_compat, hδ_prop⟩ := hq.2.2.1
  have hδ : IsRepresentableWith IsProperHom δ := (IsProperStack.iff_representable δ).mp hδ_prop
  -- Homeomorphism `U ≃ₜ Points (yoneda.obj U)` realising `schemePoint U`.
  have hschemeHomeo : ∀ U : Scheme.{u},
      ∃ e : U ≃ₜ Points (yoneda.obj U), ∀ u : U, e u = schemePoint U u := by
    intro U
    let e1 : U ≃ₜ StackPoints (schemeStack U) :=
      (isHomeomorph_stackPointsOfScheme_id U).homeomorph
    obtain ⟨e2, he2⟩ := points_space_agreement_homeomorph (AlgSpace.ofScheme.obj U)
    refine ⟨e1.trans e2.symm, fun u => e2.injective ?_⟩
    exact (e2.apply_symm_apply (e1 u)).trans (Eq.symm (by
      erw [schemePoint_eq, he2]
      rfl))
  let M : AlgSpace.{u} := ⟨R'.space, R'.isAlgebraicSpace⟩
  let qM : M ⟶ AlgSpace.ofScheme.obj U' := ⟨R'.toBase⟩
  change IsSeparatedHom qM.hom
  refine algSpace_isSeparatedHom_of_diagonal_isClosedMap M qM fun Tv P g fst snd hpb => ?_
  dsimp only [M, qM] at g fst hpb
  let x₁ : yoneda.obj Tv ⟶ R'.space := g ≫ Limits.pullback.fst R'.toBase R'.toBase
  let x₂ : yoneda.obj Tv ⟶ R'.space := g ≫ Limits.pullback.snd R'.toBase R'.toBase
  have hx : x₁ ≫ R'.toBase = x₂ ≫ R'.toBase := by
    dsimp only [x₁, x₂]
    exact (Category.assoc _ _ _).trans
      ((congrArg (g ≫ ·) (Limits.pullback.condition (f := R'.toBase) (g := R'.toBase))).trans
        (Category.assoc _ _ _).symm)
  -- Induced maps `h_Tv ⟶ W` and comparison isomorphism `qx x ≫ q.left ≅ (x ≫ R'.toBase) ≫ aV'`.
  let qx (x : yoneda.obj Tv ⟶ R'.space) :
      (schemeStack Tv).toSchPseudofunctor ⟶ W.W.toStack.toSchPseudofunctor :=
    (ofPresheafHom x ≫ R'.bicategoricalEquivalence.hom) ≫
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q.left aV'
  let hiso (x : yoneda.obj Tv ⟶ R'.space) :
      qx x ≫ q.left ≅ ofPresheafHom (x ≫ R'.toBase) ≫ aV' :=
    (α_ (ofPresheafHom x ≫ R'.bicategoricalEquivalence.hom)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q.left aV') q.left) ≪≫
    Bicategory.whiskerLeftIso (ofPresheafHom x ≫ R'.bicategoricalEquivalence.hom)
      (twoFibreProductComm.{u, u + 1} q.left aV') ≪≫
    (α_ (ofPresheafHom x ≫ R'.bicategoricalEquivalence.hom)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q.left aV') aV').symm ≪≫
    Bicategory.whiskerRightIso
      ((α_ (ofPresheafHom x) R'.bicategoricalEquivalence.hom
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q.left aV')) ≪≫
      Bicategory.whiskerLeftIso (ofPresheafHom x) R'.bicategoricalEquivalenceToBase ≪≫
      (Pseudofunctor.ofPresheafMapComp.{u + 1} x R'.toBase).symm) aV'
  let hcomp : qx x₁ ≫ q.left ≅ qx x₂ ≫ q.left :=
    hiso x₁ ≪≫
      Bicategory.whiskerRightIso (eqToIso (congrArg ofPresheafHom hx)) aV' ≪≫
      (hiso x₂).symm
  -- Lift `(qx x₁, qx x₂, hcomp)` into `W ×_V W`.
  obtain ⟨t, ht₁, ht₂, ht_compat⟩ :=
    (twoFibreProduct_universal.{u, u + 1} q.left q.left
      (schemeStack Tv).toSchPseudofunctor).1 (qx x₁) (qx x₂) hcomp
  -- Apply properness of `δ` to `t`.
  obtain ⟨D, hD⟩ := hδ.2.2 Tv t
  have : ∀ b : Scheme.{u}ᵒᵖ, (D.equiv b).IsEquivalence := D.isEquivalence
  -- Subsingleton homs in discrete presheaf fibres.
  have hdisc_sub : ∀ {F : SchemePresheaf.{u}} {b : Scheme.{u}ᵒᵖ}
      {a c : (Pseudofunctor.ofPresheaf.{u + 1} F).obj ⟨b⟩} (m n : a ⟶ c), m = n :=
    fun m n => Subsingleton.elim m n
  -- Helper: the second components of `c₁, c₂` agree, and `hcomp` matches `c₁.iso` and `c₂.iso`.
  have hc_snd : ∀ (b : Scheme.{u}ᵒᵖ) (v : b.unop ⟶ Tv),
      ((R'.equiv b).obj ⟨⟨x₁.app b v⟩⟩).snd = ((R'.equiv b).obj ⟨⟨x₂.app b v⟩⟩).snd := by
    intro b v
    apply pt_injective
    have h1 := R'.toBase_app b (x₁.app b v)
    have h2 := R'.toBase_app b (x₂.app b v)
    have h3 : R'.toBase.app b (x₁.app b v) = R'.toBase.app b (x₂.app b v) :=
      congrArg (fun φ : yoneda.obj Tv ⟶ yoneda.obj U' => φ.app b v) hx
    exact h1.symm.trans (h3.trans h2)
  have hcomp_app : ∀ (b : Scheme.{u}ᵒᵖ) (v : b.unop ⟶ Tv),
      ((hcomp.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨v⟩⟩) ≫
        ((R'.equiv b).obj ⟨⟨x₂.app b v⟩⟩).iso.hom =
      ((R'.equiv b).obj ⟨⟨x₁.app b v⟩⟩).iso.hom ≫
        (aV'.app ⟨b⟩).toFunctor.map (eqToHom (hc_snd b v)) := by
    intro b v
    -- Compute the `(b, v)` component of `hiso x`.
    have hhiso : ∀ (x : yoneda.obj Tv ⟶ R'.space),
        ∃ ι : ((R'.equiv b).obj ⟨⟨x.app b v⟩⟩).snd ⟶
          ((ofPresheafHom (x ≫ R'.toBase)).app ⟨b⟩).toFunctor.obj ⟨⟨v⟩⟩,
        ((hiso x).hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨v⟩⟩ =
          ((R'.equiv b).obj ⟨⟨x.app b v⟩⟩).iso.hom ≫
            (aV'.app ⟨b⟩).toFunctor.map ι := by
      intro x
      refine ⟨((R'.bicategoricalEquivalenceToBase.hom.as.app ⟨b⟩).toNatTrans.app
          ⟨⟨x.app b v⟩⟩) ≫
          ((Pseudofunctor.ofPresheafMapComp.{u + 1} x R'.toBase).inv.as.app ⟨b⟩).toNatTrans.app ⟨⟨v⟩⟩, ?_⟩
      change 𝟙 _ ≫ ((R'.equiv b).obj ⟨⟨x.app b v⟩⟩).iso.hom ≫ 𝟙 _ ≫
          (aV'.app ⟨b⟩).toFunctor.map (𝟙 _ ≫
            (R'.bicategoricalEquivalenceToBase.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨x.app b v⟩⟩ ≫
            ((Pseudofunctor.ofPresheafMapComp.{u + 1} x R'.toBase).inv.as.app ⟨b⟩).toNatTrans.app ⟨⟨v⟩⟩) =
        _
      exact (Category.id_comp _).trans
        (congrArg _ ((Category.id_comp _).trans
          (congrArg (aV'.app ⟨b⟩).toFunctor.map (Category.id_comp _))))
    obtain ⟨ι₁, hι₁⟩ := hhiso x₁
    obtain ⟨ι₂, hι₂⟩ := hhiso x₂
    have hcomp_hom : hcomp.hom ≫ (hiso x₂).hom =
        (hiso x₁).hom ≫
          (Bicategory.whiskerRightIso (eqToIso (congrArg ofPresheafHom hx)) aV').hom := by
      exact (Category.assoc _ _ _).trans
        (congrArg ((hiso x₁).hom ≫ ·)
          ((Category.assoc _ _ _).trans
            ((congrArg (_ ≫ ·) (hiso x₂).inv_hom_id).trans (Category.comp_id _))))
    have hmid :
        ((hcomp.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨v⟩⟩) ≫
          ((hiso x₂).hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨v⟩⟩ =
        ((hiso x₁).hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨v⟩⟩ ≫
          (aV'.app ⟨b⟩).toFunctor.map
            (((eqToIso (congrArg ofPresheafHom hx)).hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨v⟩⟩) :=
      congrArg (fun η => (η.as.app ⟨b⟩).toNatTrans.app ⟨⟨v⟩⟩) hcomp_hom
    rw [hι₁, hι₂] at hmid
    have hι₂_inv : ι₂ ≫ homOfEq (yoneda.obj U') (hom_eq (yoneda.obj U') ι₂).symm = 𝟙 _ :=
      hdisc_sub _ _
    have h1 := congrArg (· ≫ (aV'.app ⟨b⟩).toFunctor.map
      (homOfEq (yoneda.obj U') (hom_eq (yoneda.obj U') ι₂).symm)) hmid
    have h1_lhs :
        ((hcomp.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨v⟩⟩ ≫
          ((R'.equiv b).obj ⟨⟨x₂.app b v⟩⟩).iso.hom ≫ (aV'.app ⟨b⟩).toFunctor.map ι₂) ≫
          (aV'.app ⟨b⟩).toFunctor.map (homOfEq (yoneda.obj U') (hom_eq (yoneda.obj U') ι₂).symm) =
        (hcomp.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨v⟩⟩ ≫
          ((R'.equiv b).obj ⟨⟨x₂.app b v⟩⟩).iso.hom :=
      (Category.assoc _ _ _).trans
        (congrArg ((hcomp.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨v⟩⟩ ≫ ·)
          ((Category.assoc _ _ _).trans
            ((congrArg (((R'.equiv b).obj ⟨⟨x₂.app b v⟩⟩).iso.hom ≫ ·)
              (((aV'.app ⟨b⟩).toFunctor.map_comp ι₂ _).symm.trans
                ((congrArg (aV'.app ⟨b⟩).toFunctor.map hι₂_inv).trans
                  ((aV'.app ⟨b⟩).toFunctor.map_id _)))).trans
              (Category.comp_id _))))
    have h1_rhs :
        ((((R'.equiv b).obj ⟨⟨x₁.app b v⟩⟩).iso.hom ≫ (aV'.app ⟨b⟩).toFunctor.map ι₁) ≫
          (aV'.app ⟨b⟩).toFunctor.map
            (((eqToIso (congrArg ofPresheafHom hx)).hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨v⟩⟩)) ≫
          (aV'.app ⟨b⟩).toFunctor.map (homOfEq (yoneda.obj U') (hom_eq (yoneda.obj U') ι₂).symm) =
        ((R'.equiv b).obj ⟨⟨x₁.app b v⟩⟩).iso.hom ≫
          (aV'.app ⟨b⟩).toFunctor.map (eqToHom (hc_snd b v)) :=
      (Category.assoc _ _ _).trans
        ((Category.assoc _ _ _).trans
          (congrArg (((R'.equiv b).obj ⟨⟨x₁.app b v⟩⟩).iso.hom ≫ ·)
            ((congrArg ((aV'.app ⟨b⟩).toFunctor.map ι₁ ≫ ·)
              ((aV'.app ⟨b⟩).toFunctor.map_comp _ _).symm).trans
              (((aV'.app ⟨b⟩).toFunctor.map_comp _ _).symm.trans
                (congrArg (aV'.app ⟨b⟩).toFunctor.map (hdisc_sub _ _))))))
    exact h1_lhs.symm.trans (h1.trans h1_rhs)
  -- Pointwise component of `ht_compat` and `hδ_compat`.
  have hht_app : ∀ (b : Scheme.{u}ᵒᵖ) (v : b.unop ⟶ Tv),
      (q.left.app ⟨b⟩).toFunctor.map ((ht₁.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨v⟩⟩) ≫
        ((hcomp.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨v⟩⟩) =
      ((t.app ⟨b⟩).toFunctor.obj ⟨⟨v⟩⟩).iso.hom ≫
        (q.left.app ⟨b⟩).toFunctor.map ((ht₂.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨v⟩⟩) := by
    intro b v
    have h := congrArg (fun η => (η.as.app ⟨b⟩).toNatTrans.app ⟨⟨v⟩⟩) ht_compat
    change (q.left.app ⟨b⟩).toFunctor.map ((ht₁.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨v⟩⟩) ≫
        ((hcomp.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨v⟩⟩) =
      𝟙 _ ≫ ((t.app ⟨b⟩).toFunctor.obj ⟨⟨v⟩⟩).iso.hom ≫ 𝟙 _ ≫
        (q.left.app ⟨b⟩).toFunctor.map ((ht₂.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨v⟩⟩) at h
    simpa only [Category.id_comp] using h
  have hδ_app : ∀ (b : Scheme.{u}ᵒᵖ) (w : W.W.toStack.toSchPseudofunctor.obj ⟨b⟩),
      (q.left.app ⟨b⟩).toFunctor.map ((eA.hom.as.app ⟨b⟩).toNatTrans.app w) =
      ((δ.app ⟨b⟩).toFunctor.obj w).iso.hom ≫
        (q.left.app ⟨b⟩).toFunctor.map ((eB.hom.as.app ⟨b⟩).toNatTrans.app w) := by
    intro b w
    have h := congrArg (fun η => (η.as.app ⟨b⟩).toNatTrans.app w) hδ_compat
    change (q.left.app ⟨b⟩).toFunctor.map ((eA.hom.as.app ⟨b⟩).toNatTrans.app w) =
      𝟙 _ ≫ ((δ.app ⟨b⟩).toFunctor.obj w).iso.hom ≫ 𝟙 _ ≫
        (q.left.app ⟨b⟩).toFunctor.map ((eB.hom.as.app ⟨b⟩).toNatTrans.app w) at h
    simpa only [Category.id_comp] using h
  -- Helper: extract the two components of a point `d : D.space.obj b` over `v` with `D.toBase.app b d = v`.
  have hD_snd_eq : ∀ (b : Scheme.{u}ᵒᵖ) (d : D.space.obj b) (v : b.unop ⟶ Tv),
      D.toBase.app b d = v →
      ((D.equiv b).obj ⟨⟨d⟩⟩).snd =
        (⟨⟨v⟩⟩ : (schemeStack Tv).toSchPseudofunctor.obj ⟨b⟩) := by
    intro b d v hv
    apply pt_injective
    exact (D.toBase_app b d).symm.trans hv
  let hD_α₁ (b : Scheme.{u}ᵒᵖ) (d : D.space.obj b) (v : b.unop ⟶ Tv) (hv : D.toBase.app b d = v) :
      ((D.equiv b).obj ⟨⟨d⟩⟩).fst ⟶ ((R'.equiv b).obj ⟨⟨x₁.app b v⟩⟩).fst :=
    ((eA.inv.as.app ⟨b⟩).toNatTrans.app ((D.equiv b).obj ⟨⟨d⟩⟩).fst) ≫
      ((D.equiv b).obj ⟨⟨d⟩⟩).iso.hom.fst ≫
      ((t.app ⟨b⟩).toFunctor.map (eqToHom (hD_snd_eq b d v hv))).fst ≫
      ((ht₁.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨v⟩⟩)
  let hD_α₂ (b : Scheme.{u}ᵒᵖ) (d : D.space.obj b) (v : b.unop ⟶ Tv) (hv : D.toBase.app b d = v) :
      ((D.equiv b).obj ⟨⟨d⟩⟩).fst ⟶ ((R'.equiv b).obj ⟨⟨x₂.app b v⟩⟩).fst :=
    ((eB.inv.as.app ⟨b⟩).toNatTrans.app ((D.equiv b).obj ⟨⟨d⟩⟩).fst) ≫
      ((D.equiv b).obj ⟨⟨d⟩⟩).iso.hom.snd ≫
      ((t.app ⟨b⟩).toFunctor.map (eqToHom (hD_snd_eq b d v hv))).snd ≫
      ((ht₂.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨v⟩⟩)
  have hD_compat : ∀ (b : Scheme.{u}ᵒᵖ) (d : D.space.obj b) (v : b.unop ⟶ Tv)
      (hv : D.toBase.app b d = v),
      (q.left.app ⟨b⟩).toFunctor.map (hD_α₁ b d v hv) ≫
        ((hcomp.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨v⟩⟩) =
      (q.left.app ⟨b⟩).toFunctor.map (hD_α₂ b d v hv) := by
    intro b d v hv
    dsimp only [hD_α₁, hD_α₂]
    set cd := (D.equiv b).obj ⟨⟨d⟩⟩
    set w := cd.fst
    set ev : cd.snd ⟶ ⟨⟨v⟩⟩ := eqToHom (hD_snd_eq b d v hv)
    have hδw := hδ_app b w
    have htv := hht_app b v
    have hcdw := cd.iso.hom.w
    have htev := ((t.app ⟨b⟩).toFunctor.map ev).w
    have heAinv : (eA.inv.as.app ⟨b⟩).toNatTrans.app w ≫ (eA.hom.as.app ⟨b⟩).toNatTrans.app w =
        𝟙 w := congrArg (fun η => (η.as.app ⟨b⟩).toNatTrans.app w) eA.inv_hom_id
    have heBhom : (eB.hom.as.app ⟨b⟩).toNatTrans.app w ≫ (eB.inv.as.app ⟨b⟩).toNatTrans.app w =
        𝟙 _ := congrArg (fun η => (η.as.app ⟨b⟩).toNatTrans.app w) eB.hom_inv_id
    have hδinv : (q.left.app ⟨b⟩).toFunctor.map ((eA.inv.as.app ⟨b⟩).toNatTrans.app w) ≫
        ((δ.app ⟨b⟩).toFunctor.obj w).iso.hom =
        (q.left.app ⟨b⟩).toFunctor.map ((eB.inv.as.app ⟨b⟩).toNatTrans.app w) := by
      have h1 := congrArg (fun m => (q.left.app ⟨b⟩).toFunctor.map
        ((eA.inv.as.app ⟨b⟩).toNatTrans.app w) ≫ m) hδw
      dsimp only at h1
      erw [← CategoryTheory.Functor.map_comp, heAinv, CategoryTheory.Functor.map_id] at h1
      have h2 := congrArg (· ≫ (q.left.app ⟨b⟩).toFunctor.map
        ((eB.inv.as.app ⟨b⟩).toNatTrans.app w)) h1
      erw [Category.assoc, Category.assoc, ← CategoryTheory.Functor.map_comp, heBhom,
        CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp] at h2
      exact h2.symm
    change (q.left.app ⟨b⟩).toFunctor.map
        ((eA.inv.as.app ⟨b⟩).toNatTrans.app w ≫ cd.iso.hom.fst ≫
          ((t.app ⟨b⟩).toFunctor.map ev).fst ≫ (ht₁.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨v⟩⟩) ≫
        (hcomp.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨v⟩⟩ =
      (q.left.app ⟨b⟩).toFunctor.map
        ((eB.inv.as.app ⟨b⟩).toNatTrans.app w ≫ cd.iso.hom.snd ≫
          ((t.app ⟨b⟩).toFunctor.map ev).snd ≫ (ht₂.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨v⟩⟩)
    erw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
      CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
      CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
      Category.assoc, Category.assoc, Category.assoc, htv]
    erw [← Category.assoc ((q.left.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map ev).fst),
      htev, Category.assoc]
    erw [← Category.assoc ((q.left.app ⟨b⟩).toFunctor.map cd.iso.hom.fst), hcdw, Category.assoc]
    erw [← Category.assoc ((q.left.app ⟨b⟩).toFunctor.map ((eA.inv.as.app ⟨b⟩).toNatTrans.app w)),
      hδinv]
    rfl
  -- (A) Every `d : D.space.obj b` witnesses `x₁.app b v = x₂.app b v` for `v = D.toBase.app b d`.
  have hD_eq : ∀ (b : Scheme.{u}ᵒᵖ) (d : D.space.obj b),
      x₁.app b (D.toBase.app b d) = x₂.app b (D.toBase.app b d) := by
    intro b d
    let v := D.toBase.app b d
    have : IsIso (hD_α₁ b d v rfl) := (W.W.toStack.isGroupoid b.unop).all_isIso _
    let β := (asIso (hD_α₁ b d v rfl)).inv ≫ hD_α₂ b d v rfl
    have hβ : (q.left.app ⟨b⟩).toFunctor.map β = (hcomp.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨v⟩⟩ := by
      dsimp only [β]
      erw [CategoryTheory.Functor.map_comp, ← hD_compat b d v rfl, ← Category.assoc,
        ← CategoryTheory.Functor.map_comp, asIso_inv, IsIso.inv_hom_id,
        CategoryTheory.Functor.map_id, Category.id_comp]
    let m : (R'.equiv b).obj ⟨⟨x₁.app b v⟩⟩ ⟶ (R'.equiv b).obj ⟨⟨x₂.app b v⟩⟩ :=
      ⟨β, eqToHom (hc_snd b v), by rw [hβ]; exact hcomp_app b v⟩
    exact hom_eq R'.space ((R'.equiv b).preimage m)
  -- (B) `D.toBase.app b` is injective.
  have hD_inj : ∀ (b : Scheme.{u}ᵒᵖ) {d d' : D.space.obj b},
      D.toBase.app b d = D.toBase.app b d' → d = d' := by
    intro b d d' hdd
    have haux : ∀ (v : b.unop ⟶ Tv) (hd : D.toBase.app b d = v) (hd' : D.toBase.app b d' = v),
        d = d' := by
      intro v hd hd'
      have : IsIso (hD_α₁ b d v hd) := (W.W.toStack.isGroupoid b.unop).all_isIso _
      have : IsIso (hD_α₁ b d' v hd') := (W.W.toStack.isGroupoid b.unop).all_isIso _
      let β := (asIso (hD_α₁ b d v hd)).inv ≫ hD_α₂ b d v hd
      let β' := (asIso (hD_α₁ b d' v hd')).inv ≫ hD_α₂ b d' v hd'
      have hβ : (q.left.app ⟨b⟩).toFunctor.map β = (hcomp.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨v⟩⟩ := by
        dsimp only [β]
        erw [CategoryTheory.Functor.map_comp, ← hD_compat b d v hd, ← Category.assoc,
          ← CategoryTheory.Functor.map_comp, asIso_inv, IsIso.inv_hom_id,
          CategoryTheory.Functor.map_id, Category.id_comp]
      have hβ' : (q.left.app ⟨b⟩).toFunctor.map β' =
          (hcomp.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨v⟩⟩ := by
        dsimp only [β']
        erw [CategoryTheory.Functor.map_comp, ← hD_compat b d' v hd', ← Category.assoc,
          ← CategoryTheory.Functor.map_comp, asIso_inv, IsIso.inv_hom_id,
          CategoryTheory.Functor.map_id, Category.id_comp]
      let m₁ : (R'.equiv b).obj ⟨⟨x₁.app b v⟩⟩ ⟶ (R'.equiv b).obj ⟨⟨x₂.app b v⟩⟩ :=
        ⟨β, eqToHom (hc_snd b v), by rw [hβ]; exact hcomp_app b v⟩
      let m₂ : (R'.equiv b).obj ⟨⟨x₁.app b v⟩⟩ ⟶ (R'.equiv b).obj ⟨⟨x₂.app b v⟩⟩ :=
        ⟨β', eqToHom (hc_snd b v), by rw [hβ']; exact hcomp_app b v⟩
      have hm : m₁ = m₂ := by
        rw [← (R'.equiv b).map_preimage m₁, ← (R'.equiv b).map_preimage m₂]
        congr 1
        exact hdisc_sub _ _
      have hβeq : β = β' := congrArg Limits.CategoricalPullback.Hom.fst hm
      let γ : ((D.equiv b).obj ⟨⟨d⟩⟩).fst ⟶ ((D.equiv b).obj ⟨⟨d'⟩⟩).fst :=
        hD_α₁ b d v hd ≫ (asIso (hD_α₁ b d' v hd')).inv
      have hγ₁ : γ ≫ hD_α₁ b d' v hd' = hD_α₁ b d v hd :=
        (Category.assoc _ _ _).trans
          ((congrArg (hD_α₁ b d v hd ≫ ·) (asIso (hD_α₁ b d' v hd')).inv_hom_id).trans
            (Category.comp_id _))
      have hγ₂ : γ ≫ hD_α₂ b d' v hd' = hD_α₂ b d v hd := by
        calc γ ≫ hD_α₂ b d' v hd'
            = hD_α₁ b d v hd ≫ β' := Category.assoc _ _ _
          _ = hD_α₁ b d v hd ≫ β := by rw [← hβeq]
          _ = hD_α₂ b d v hd :=
            (Category.assoc _ _ _).symm.trans
              ((congrArg (· ≫ hD_α₂ b d v hd) (asIso (hD_α₁ b d v hd)).hom_inv_id).trans
                (Category.id_comp _))
      let es : ((D.equiv b).obj ⟨⟨d⟩⟩).snd ⟶ ((D.equiv b).obj ⟨⟨d'⟩⟩).snd :=
        eqToHom ((hD_snd_eq b d v hd).trans (hD_snd_eq b d' v hd').symm)
      have heA_inv_nat : γ ≫ (eA.inv.as.app ⟨b⟩).toNatTrans.app ((D.equiv b).obj ⟨⟨d'⟩⟩).fst =
          (eA.inv.as.app ⟨b⟩).toNatTrans.app ((D.equiv b).obj ⟨⟨d⟩⟩).fst ≫
            ((δ.app ⟨b⟩).toFunctor.map γ).fst :=
        (eA.inv.as.app ⟨b⟩).toNatTrans.naturality γ
      have heB_inv_nat : γ ≫ (eB.inv.as.app ⟨b⟩).toNatTrans.app ((D.equiv b).obj ⟨⟨d'⟩⟩).fst =
          (eB.inv.as.app ⟨b⟩).toNatTrans.app ((D.equiv b).obj ⟨⟨d⟩⟩).fst ≫
            ((δ.app ⟨b⟩).toFunctor.map γ).snd :=
        (eB.inv.as.app ⟨b⟩).toNatTrans.naturality γ
      have ht_comp : (t.app ⟨b⟩).toFunctor.map es ≫
          (t.app ⟨b⟩).toFunctor.map (eqToHom (hD_snd_eq b d' v hd')) =
          (t.app ⟨b⟩).toFunctor.map (eqToHom (hD_snd_eq b d v hd)) := by
        erw [← CategoryTheory.Functor.map_comp]; congr 1; exact hdisc_sub _ _
      have hw : (δ.app ⟨b⟩).toFunctor.map γ ≫ ((D.equiv b).obj ⟨⟨d'⟩⟩).iso.hom =
          ((D.equiv b).obj ⟨⟨d⟩⟩).iso.hom ≫ (t.app ⟨b⟩).toFunctor.map es := by
        dsimp only [hD_α₁] at hγ₁
        dsimp only [hD_α₂] at hγ₂
        erw [← Category.assoc, heA_inv_nat, Category.assoc] at hγ₁
        erw [← Category.assoc, heB_inv_nat, Category.assoc] at hγ₂
        have : IsIso ((eA.inv.as.app ⟨b⟩).toNatTrans.app ((D.equiv b).obj ⟨⟨d⟩⟩).fst) :=
          (W.W.toStack.isGroupoid b.unop).all_isIso _
        have : IsIso ((eB.inv.as.app ⟨b⟩).toNatTrans.app ((D.equiv b).obj ⟨⟨d⟩⟩).fst) :=
          (W.W.toStack.isGroupoid b.unop).all_isIso _
        have : IsIso ((ht₁.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨v⟩⟩) :=
          (W.W.toStack.isGroupoid b.unop).all_isIso _
        have : IsIso ((ht₂.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨v⟩⟩) :=
          (W.W.toStack.isGroupoid b.unop).all_isIso _
        have : IsIso (((t.app ⟨b⟩).toFunctor.map (eqToHom (hD_snd_eq b d' v hd'))).fst) :=
          (W.W.toStack.isGroupoid b.unop).all_isIso _
        have : IsIso (((t.app ⟨b⟩).toFunctor.map (eqToHom (hD_snd_eq b d' v hd'))).snd) :=
          (W.W.toStack.isGroupoid b.unop).all_isIso _
        apply Limits.CategoricalPullback.hom_ext
        · change ((δ.app ⟨b⟩).toFunctor.map γ).fst ≫ ((D.equiv b).obj ⟨⟨d'⟩⟩).iso.hom.fst =
            ((D.equiv b).obj ⟨⟨d⟩⟩).iso.hom.fst ≫ ((t.app ⟨b⟩).toFunctor.map es).fst
          apply (cancel_mono (((t.app ⟨b⟩).toFunctor.map (eqToHom (hD_snd_eq b d' v hd'))).fst)).1
          apply (cancel_mono ((ht₁.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨v⟩⟩)).1
          apply (cancel_epi ((eA.inv.as.app ⟨b⟩).toNatTrans.app ((D.equiv b).obj ⟨⟨d⟩⟩).fst)).1
          have htc : ((t.app ⟨b⟩).toFunctor.map es).fst ≫
              ((t.app ⟨b⟩).toFunctor.map (eqToHom (hD_snd_eq b d' v hd'))).fst =
              ((t.app ⟨b⟩).toFunctor.map (eqToHom (hD_snd_eq b d v hd))).fst :=
            congrArg Limits.CategoricalPullback.Hom.fst ht_comp
          have hl : (eA.inv.as.app ⟨b⟩).toNatTrans.app ((D.equiv b).obj ⟨⟨d⟩⟩).fst ≫
              ((((δ.app ⟨b⟩).toFunctor.map γ).fst ≫ ((D.equiv b).obj ⟨⟨d'⟩⟩).iso.hom.fst) ≫
                ((t.app ⟨b⟩).toFunctor.map (eqToHom (hD_snd_eq b d' v hd'))).fst) ≫
              (ht₁.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨v⟩⟩ =
              (eA.inv.as.app ⟨b⟩).toNatTrans.app ((D.equiv b).obj ⟨⟨d⟩⟩).fst ≫
                ((δ.app ⟨b⟩).toFunctor.map γ).fst ≫ ((D.equiv b).obj ⟨⟨d'⟩⟩).iso.hom.fst ≫
                ((t.app ⟨b⟩).toFunctor.map (eqToHom (hD_snd_eq b d' v hd'))).fst ≫
                (ht₁.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨v⟩⟩ :=
            congrArg _ ((Category.assoc _ _ _).trans (Category.assoc _ _ _))
          have hr : (eA.inv.as.app ⟨b⟩).toNatTrans.app ((D.equiv b).obj ⟨⟨d⟩⟩).fst ≫
              ((((D.equiv b).obj ⟨⟨d⟩⟩).iso.hom.fst ≫ ((t.app ⟨b⟩).toFunctor.map es).fst) ≫
                ((t.app ⟨b⟩).toFunctor.map (eqToHom (hD_snd_eq b d' v hd'))).fst) ≫
              (ht₁.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨v⟩⟩ =
              (eA.inv.as.app ⟨b⟩).toNatTrans.app ((D.equiv b).obj ⟨⟨d⟩⟩).fst ≫
                ((D.equiv b).obj ⟨⟨d⟩⟩).iso.hom.fst ≫
                ((t.app ⟨b⟩).toFunctor.map (eqToHom (hD_snd_eq b d v hd))).fst ≫
                (ht₁.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨v⟩⟩ :=
            congrArg _ ((congrArg (· ≫ _)
              ((Category.assoc _ _ _).trans (congrArg _ htc))).trans (Category.assoc _ _ _))
          exact hl.trans (hγ₁.trans hr.symm)
        · change ((δ.app ⟨b⟩).toFunctor.map γ).snd ≫ ((D.equiv b).obj ⟨⟨d'⟩⟩).iso.hom.snd =
            ((D.equiv b).obj ⟨⟨d⟩⟩).iso.hom.snd ≫ ((t.app ⟨b⟩).toFunctor.map es).snd
          apply (cancel_mono (((t.app ⟨b⟩).toFunctor.map (eqToHom (hD_snd_eq b d' v hd'))).snd)).1
          apply (cancel_mono ((ht₂.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨v⟩⟩)).1
          apply (cancel_epi ((eB.inv.as.app ⟨b⟩).toNatTrans.app ((D.equiv b).obj ⟨⟨d⟩⟩).fst)).1
          have htc : ((t.app ⟨b⟩).toFunctor.map es).snd ≫
              ((t.app ⟨b⟩).toFunctor.map (eqToHom (hD_snd_eq b d' v hd'))).snd =
              ((t.app ⟨b⟩).toFunctor.map (eqToHom (hD_snd_eq b d v hd))).snd :=
            congrArg Limits.CategoricalPullback.Hom.snd ht_comp
          have hl : (eB.inv.as.app ⟨b⟩).toNatTrans.app ((D.equiv b).obj ⟨⟨d⟩⟩).fst ≫
              ((((δ.app ⟨b⟩).toFunctor.map γ).snd ≫ ((D.equiv b).obj ⟨⟨d'⟩⟩).iso.hom.snd) ≫
                ((t.app ⟨b⟩).toFunctor.map (eqToHom (hD_snd_eq b d' v hd'))).snd) ≫
              (ht₂.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨v⟩⟩ =
              (eB.inv.as.app ⟨b⟩).toNatTrans.app ((D.equiv b).obj ⟨⟨d⟩⟩).fst ≫
                ((δ.app ⟨b⟩).toFunctor.map γ).snd ≫ ((D.equiv b).obj ⟨⟨d'⟩⟩).iso.hom.snd ≫
                ((t.app ⟨b⟩).toFunctor.map (eqToHom (hD_snd_eq b d' v hd'))).snd ≫
                (ht₂.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨v⟩⟩ :=
            congrArg _ ((Category.assoc _ _ _).trans (Category.assoc _ _ _))
          have hr : (eB.inv.as.app ⟨b⟩).toNatTrans.app ((D.equiv b).obj ⟨⟨d⟩⟩).fst ≫
              ((((D.equiv b).obj ⟨⟨d⟩⟩).iso.hom.snd ≫ ((t.app ⟨b⟩).toFunctor.map es).snd) ≫
                ((t.app ⟨b⟩).toFunctor.map (eqToHom (hD_snd_eq b d' v hd'))).snd) ≫
              (ht₂.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨v⟩⟩ =
              (eB.inv.as.app ⟨b⟩).toNatTrans.app ((D.equiv b).obj ⟨⟨d⟩⟩).fst ≫
                ((D.equiv b).obj ⟨⟨d⟩⟩).iso.hom.snd ≫
                ((t.app ⟨b⟩).toFunctor.map (eqToHom (hD_snd_eq b d v hd))).snd ≫
                (ht₂.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨v⟩⟩ :=
            congrArg _ ((congrArg (· ≫ _)
              ((Category.assoc _ _ _).trans (congrArg _ htc))).trans (Category.assoc _ _ _))
          exact hl.trans (hγ₂.trans hr.symm)
      exact hom_eq D.space ((D.equiv b).preimage ⟨γ, es, hw⟩)
    exact haux (D.toBase.app b d) rfl hdd.symm
  -- (C) Conversely, `x₁.app b v = x₂.app b v` yields a `d : D.space.obj b` with `D.toBase.app b d = v`.
  have hD_exists : ∀ (b : Scheme.{u}ᵒᵖ) (v : b.unop ⟶ Tv),
      x₁.app b v = x₂.app b v → ∃ d : D.space.obj b, D.toBase.app b d = v := by
    intro b v hv
    have : IsGroupoid (W.W.toStack.toSchPseudofunctor.obj ⟨b⟩) := W.W.toStack.isGroupoid b.unop
    have hc : (R'.equiv b).obj ⟨⟨x₁.app b v⟩⟩ = (R'.equiv b).obj ⟨⟨x₂.app b v⟩⟩ := by rw [hv]
    set w := ((R'.equiv b).obj ⟨⟨x₁.app b v⟩⟩).fst
    let f₁ : ((δ.app ⟨b⟩).toFunctor.obj w).fst ⟶ ((t.app ⟨b⟩).toFunctor.obj ⟨⟨v⟩⟩).fst :=
      ((eA.hom.as.app ⟨b⟩).toNatTrans.app w) ≫
        ((ht₁.inv.as.app ⟨b⟩).toNatTrans.app ⟨⟨v⟩⟩)
    let f₂ : ((δ.app ⟨b⟩).toFunctor.obj w).snd ⟶ ((t.app ⟨b⟩).toFunctor.obj ⟨⟨v⟩⟩).snd :=
      ((eB.hom.as.app ⟨b⟩).toNatTrans.app w) ≫
        eqToHom (congrArg Limits.CategoricalPullback.fst hc) ≫
        ((ht₂.inv.as.app ⟨b⟩).toNatTrans.app ⟨⟨v⟩⟩)
    have hβeq : (q.left.app ⟨b⟩).toFunctor.map
        (eqToHom (congrArg Limits.CategoricalPullback.fst hc)) =
        (hcomp.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨v⟩⟩ := by
      have ha := hcomp_app b v
      have : IsGroupoid (V.W.toStack.toSchPseudofunctor.obj ⟨b⟩) := V.W.toStack.isGroupoid b.unop
      apply (cancel_mono ((R'.equiv b).obj ⟨⟨x₂.app b v⟩⟩).iso.hom).1
      erw [ha]
      have haux : ∀ (z₁ z₂ : R'.space.obj b) (hz : z₁ = z₂)
          (hcz : (R'.equiv b).obj ⟨⟨z₁⟩⟩ = (R'.equiv b).obj ⟨⟨z₂⟩⟩)
          (hsz : ((R'.equiv b).obj ⟨⟨z₁⟩⟩).snd = ((R'.equiv b).obj ⟨⟨z₂⟩⟩).snd),
          (q.left.app ⟨b⟩).toFunctor.map (eqToHom (congrArg Limits.CategoricalPullback.fst hcz)) ≫
            ((R'.equiv b).obj ⟨⟨z₂⟩⟩).iso.hom =
          ((R'.equiv b).obj ⟨⟨z₁⟩⟩).iso.hom ≫ (aV'.app ⟨b⟩).toFunctor.map (eqToHom hsz) := by
        rintro z₁ _ rfl _ _
        simp only [eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp]
        exact (Category.comp_id _).symm
      exact haux (x₁.app b v) (x₂.app b v) hv hc (hc_snd b v)
    have hfw : (q.left.app ⟨b⟩).toFunctor.map f₁ ≫ ((t.app ⟨b⟩).toFunctor.obj ⟨⟨v⟩⟩).iso.hom =
        ((δ.app ⟨b⟩).toFunctor.obj w).iso.hom ≫ (q.left.app ⟨b⟩).toFunctor.map f₂ := by
      have htv := hht_app b v
      have hδw := hδ_app b w
      have h1inv : (ht₁.inv.as.app ⟨b⟩).toNatTrans.app ⟨⟨v⟩⟩ ≫
          (ht₁.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨v⟩⟩ = 𝟙 _ :=
        congrArg (fun η => (η.as.app ⟨b⟩).toNatTrans.app ⟨⟨v⟩⟩) ht₁.inv_hom_id
      have h2hom : (ht₂.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨v⟩⟩ ≫
          (ht₂.inv.as.app ⟨b⟩).toNatTrans.app ⟨⟨v⟩⟩ = 𝟙 _ :=
        congrArg (fun η => (η.as.app ⟨b⟩).toNatTrans.app ⟨⟨v⟩⟩) ht₂.hom_inv_id
      have htv' : (q.left.app ⟨b⟩).toFunctor.map ((ht₁.inv.as.app ⟨b⟩).toNatTrans.app ⟨⟨v⟩⟩) ≫
          ((t.app ⟨b⟩).toFunctor.obj ⟨⟨v⟩⟩).iso.hom =
          ((hcomp.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨v⟩⟩) ≫
            (q.left.app ⟨b⟩).toFunctor.map ((ht₂.inv.as.app ⟨b⟩).toNatTrans.app ⟨⟨v⟩⟩) := by
        let F := (q.left.app ⟨b⟩).toFunctor
        have h := congrArg (fun m => F.map ((ht₁.inv.as.app ⟨b⟩).toNatTrans.app ⟨⟨v⟩⟩) ≫ m ≫
          F.map ((ht₂.inv.as.app ⟨b⟩).toNatTrans.app ⟨⟨v⟩⟩)) htv
        have hl : F.map ((ht₁.inv.as.app ⟨b⟩).toNatTrans.app ⟨⟨v⟩⟩) ≫
            (F.map ((ht₁.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨v⟩⟩) ≫
              (hcomp.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨v⟩⟩) ≫
            F.map ((ht₂.inv.as.app ⟨b⟩).toNatTrans.app ⟨⟨v⟩⟩) =
            (hcomp.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨v⟩⟩ ≫
              F.map ((ht₂.inv.as.app ⟨b⟩).toNatTrans.app ⟨⟨v⟩⟩) :=
          (Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ _)
              ((Category.assoc _ _ _).symm.trans
                ((congrArg (· ≫ _)
                  ((F.map_comp _ _).symm.trans ((congrArg F.map h1inv).trans (F.map_id _)))).trans
                  (Category.id_comp _))))
        have hr : F.map ((ht₁.inv.as.app ⟨b⟩).toNatTrans.app ⟨⟨v⟩⟩) ≫
            (((t.app ⟨b⟩).toFunctor.obj ⟨⟨v⟩⟩).iso.hom ≫
              F.map ((ht₂.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨v⟩⟩)) ≫
            F.map ((ht₂.inv.as.app ⟨b⟩).toNatTrans.app ⟨⟨v⟩⟩) =
            F.map ((ht₁.inv.as.app ⟨b⟩).toNatTrans.app ⟨⟨v⟩⟩) ≫
              ((t.app ⟨b⟩).toFunctor.obj ⟨⟨v⟩⟩).iso.hom :=
          congrArg (F.map _ ≫ ·)
            ((Category.assoc _ _ _).trans
              ((congrArg (_ ≫ ·)
                ((F.map_comp _ _).symm.trans ((congrArg F.map h2hom).trans (F.map_id _)))).trans
                (Category.comp_id _)))
        exact hr.symm.trans (h.symm.trans hl)
      dsimp only [f₁, f₂]
      erw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
        CategoryTheory.Functor.map_comp, Category.assoc, htv', ← hβeq, hδw, Category.assoc]
      rfl
    let αhom : (δ.app ⟨b⟩).toFunctor.obj w ⟶ (t.app ⟨b⟩).toFunctor.obj ⟨⟨v⟩⟩ := ⟨f₁, f₂, hfw⟩
    have : IsIso αhom := (hδ.2.1 b.unop).all_isIso αhom
    let α : (δ.app ⟨b⟩).toFunctor.obj w ≅ (t.app ⟨b⟩).toFunctor.obj ⟨⟨v⟩⟩ := asIso αhom
    let c : Limits.CategoricalPullback (δ.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
      ⟨w, ⟨⟨v⟩⟩, α⟩
    refine ⟨D.pointOf c, ?_⟩
    have hec : Nonempty ((D.equiv b).obj ⟨⟨D.pointOf c⟩⟩ ≅ c) := by
      rw [← D.objOf_eq, ← D.pointOf_eq_iff, D.pointOf_objOf]
    obtain ⟨i⟩ := hec
    rw [D.toBase_app b (D.pointOf c)]
    exact hom_eq (yoneda.obj Tv) i.hom.snd
  -- (D) Build an isomorphism `yoneda.obj P ≅ D.space` over `yoneda.obj Tv`.
  have hP_to_D : ∀ (b : Scheme.{u}ᵒᵖ) (p : b.unop ⟶ P),
      x₁.app b (p ≫ snd) = x₂.app b (p ≫ snd) := by
    intro b p
    have hsnd₁ : yoneda.map snd ≫ x₁ = fst := by
      dsimp only [x₁]
      have hw : fst ≫ Limits.pullback.diagonal R'.toBase = yoneda.map snd ≫ g := hpb.w
      erw [← Category.assoc, ← hw, Category.assoc, Limits.pullback.diagonal_fst, Category.comp_id]
    have hsnd₂ : yoneda.map snd ≫ x₂ = fst := by
      dsimp only [x₂]
      have hw : fst ≫ Limits.pullback.diagonal R'.toBase = yoneda.map snd ≫ g := hpb.w
      erw [← Category.assoc, ← hw, Category.assoc, Limits.pullback.diagonal_snd, Category.comp_id]
    have h1 : x₁.app b (p ≫ snd) = fst.app b p := congrArg (fun φ => φ.app b p) hsnd₁
    have h2 : x₂.app b (p ≫ snd) = fst.app b p := congrArg (fun φ => φ.app b p) hsnd₂
    exact h1.trans h2.symm
  let toD : yoneda.obj P ⟶ D.space :=
    { app := fun b => TypeCat.ofHom fun p => Classical.choose (hD_exists b (p ≫ snd) (hP_to_D b p))
      naturality := fun b b' u => by
        refine ConcreteCategory.hom_ext _ _ fun p => ?_
        apply hD_inj b'
        have hnat : D.toBase.app b' (D.space.map u
            (Classical.choose (hD_exists b (p ≫ snd) (hP_to_D b p)))) =
          u.unop ≫ D.toBase.app b (Classical.choose (hD_exists b (p ≫ snd) (hP_to_D b p))) :=
          NatTrans.naturality_apply D.toBase u _
        exact (Classical.choose_spec (hD_exists b' ((u.unop ≫ p) ≫ snd)
            (hP_to_D b' (u.unop ≫ p)))).trans
          ((Category.assoc u.unop p snd).trans
            ((congrArg (u.unop ≫ ·)
              (Classical.choose_spec (hD_exists b (p ≫ snd) (hP_to_D b p))).symm).trans
              hnat.symm)) }
  have htoD_base : toD ≫ D.toBase = yoneda.map snd := by
    refine NatTrans.ext (funext fun b => ConcreteCategory.hom_ext _ _ fun p => ?_)
    exact Classical.choose_spec (hD_exists b (p ≫ snd) (hP_to_D b p))
  have hD_to_P : ∀ (b : Scheme.{u}ᵒᵖ) (d : D.space.obj b),
      ∃ p : b.unop ⟶ P, p ≫ snd = D.toBase.app b d ∧
        yoneda.map p ≫ fst = yoneda.map (D.toBase.app b d) ≫ x₁ := by
    intro b d
    set v := D.toBase.app b d
    have hcomm : (yoneda.map v ≫ x₁) ≫ Limits.pullback.diagonal R'.toBase =
        yoneda.map v ≫ g := by
      apply Limits.pullback.hom_ext
      · rw [Category.assoc, Category.assoc, Limits.pullback.diagonal_fst, Category.comp_id]
        exact (Category.assoc _ _ _).symm
      · rw [Category.assoc, Category.assoc, Limits.pullback.diagonal_snd, Category.comp_id]
        refine NatTrans.ext (funext fun c => ConcreteCategory.hom_ext _ _ fun u => ?_)
        change x₁.app c (u ≫ v) = x₂.app c (u ≫ v)
        have h1 := NatTrans.naturality_apply x₁ u.op v
        have h2 := NatTrans.naturality_apply x₂ u.op v
        change x₁.app c (u ≫ v) = R'.space.map u.op (x₁.app b v) at h1
        change x₂.app c (u ≫ v) = R'.space.map u.op (x₂.app b v) at h2
        rw [h1, h2, hD_eq b d]
    let pY : yoneda.obj b.unop ⟶ yoneda.obj P :=
      hpb.lift (yoneda.map v ≫ x₁) (yoneda.map v) hcomm
    refine ⟨yoneda.preimage pY, yoneda.map_injective ?_, ?_⟩
    · rw [yoneda.map_comp, yoneda.map_preimage]; exact hpb.lift_snd _ _ _
    · rw [yoneda.map_preimage]; exact hpb.lift_fst _ _ _
  let fromD : D.space ⟶ yoneda.obj P :=
    { app := fun b => TypeCat.ofHom fun d => Classical.choose (hD_to_P b d)
      naturality := fun b b' u => by
        refine ConcreteCategory.hom_ext _ _ fun d => ?_
        apply yoneda.map_injective
        apply hpb.hom_ext
        · change yoneda.map (Classical.choose (hD_to_P b' (D.space.map u d))) ≫ fst =
            yoneda.map (u.unop ≫ Classical.choose (hD_to_P b d)) ≫ fst
          rw [yoneda.map_comp, Category.assoc,
            (Classical.choose_spec (hD_to_P b d)).2,
            (Classical.choose_spec (hD_to_P b' (D.space.map u d))).2,
            ← Category.assoc, ← yoneda.map_comp]
          have hnat := NatTrans.naturality_apply D.toBase u d
          change D.toBase.app b' (D.space.map u d) = u.unop ≫ D.toBase.app b d at hnat
          rw [hnat]
        · change yoneda.map (Classical.choose (hD_to_P b' (D.space.map u d))) ≫ yoneda.map snd =
            yoneda.map (u.unop ≫ Classical.choose (hD_to_P b d)) ≫ yoneda.map snd
          rw [← yoneda.map_comp, ← yoneda.map_comp, Category.assoc,
            (Classical.choose_spec (hD_to_P b d)).1,
            (Classical.choose_spec (hD_to_P b' (D.space.map u d))).1]
          exact congrArg yoneda.map (NatTrans.naturality_apply D.toBase u d) }
  have hIso : IsIso toD := ⟨fromD, by
    refine NatTrans.ext (funext fun b => ConcreteCategory.hom_ext _ _ fun p => ?_)
    apply yoneda.map_injective
    apply hpb.hom_ext
    · change yoneda.map (Classical.choose (hD_to_P b (toD.app b p))) ≫ fst = yoneda.map p ≫ fst
      rw [(Classical.choose_spec (hD_to_P b (toD.app b p))).2]
      have hspec : D.toBase.app b (toD.app b p) = p ≫ snd :=
        Classical.choose_spec (hD_exists b (p ≫ snd) (hP_to_D b p))
      rw [hspec, yoneda.map_comp, Category.assoc]
      have hsnd₁ : yoneda.map snd ≫ x₁ = fst :=
        (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ Limits.pullback.fst R'.toBase R'.toBase) hpb.w.symm).trans
            ((Category.assoc _ _ _).trans
              ((congrArg (fst ≫ ·) (Limits.pullback.diagonal_fst R'.toBase)).trans
                (Category.comp_id _))))
      exact congrArg (yoneda.map p ≫ ·) hsnd₁
    · change yoneda.map (Classical.choose (hD_to_P b (toD.app b p))) ≫ yoneda.map snd =
        yoneda.map p ≫ yoneda.map snd
      rw [← yoneda.map_comp, ← yoneda.map_comp, (Classical.choose_spec (hD_to_P b (toD.app b p))).1]
      exact congrArg yoneda.map (Classical.choose_spec (hD_exists b (p ≫ snd) (hP_to_D b p))),
    by
    refine NatTrans.ext (funext fun b => ConcreteCategory.hom_ext _ _ fun d => ?_)
    apply hD_inj b
    exact (Classical.choose_spec (hD_exists b ((fromD.app b d) ≫ snd)
      (hP_to_D b (fromD.app b d)))).trans (Classical.choose_spec (hD_to_P b d)).1⟩
  -- (E) Conclude `IsClosedMap snd`.
  have hD_uc : IsUniversallyClosedHom D.toBase := hD.2.2
  have hD_closed : IsClosedMap (Points.map D.toBase) :=
    isClosedMap_of_isUniversallyClosedHom D.toBase hD_uc
  have hsnd_pts : IsClosedMap (Points.map (yoneda.map snd)) := by
    have heq : Points.map (yoneda.map snd) = Points.map D.toBase ∘ Points.map toD := by
      funext z
      rw [← htoD_base, pointsMap_comp]; rfl
    rw [heq]
    exact hD_closed.comp (isClosedMap_points_of_iso toD)
  obtain ⟨eP, heP⟩ := hschemeHomeo P
  obtain ⟨eTv, heTv⟩ := hschemeHomeo Tv
  have hsnd_eq : (snd : P → Tv) = eTv.symm ∘ Points.map (yoneda.map snd) ∘ eP := by
    funext z
    simp only [Function.comp_apply, heP, schemePoint_map, ← heTv, Homeomorph.symm_apply_apply]
  rw [hsnd_eq]
  exact eTv.symm.isClosedMap.comp (hsnd_pts.comp eP.isClosedMap)

/-- Let `S` and `X` be stacks over `Spec K`, let `W` be an integral closed
substack of `S` and `V` an integral closed substack of `X`, and let
`q : W ⟶ V` be a proper morphism of Deligne-Mumford stacks over `Spec K`
(`IsProperMorphismDMStacks`). For a scheme `U'` with a chart
`aV' : U' ⟶ V` and an algebraic-space representation `R'`
(`SpaceRep q.left aV'`, an algebraic space representing the pullback of
`q` along `aV'`), the projection `R'.toBase : R' ⟶ U'` is locally of
finite type, quasi-separated and quasi-compact, each read on some étale
presentation (`HoldsViaSome` of each property), and it is a separated
morphism of algebraic spaces to a scheme (`IsSeparatedHom R'.toBase`):
the four clauses of `IsProperMorphismDMStacks` at the chart `aV'`
(relative quasi-compactness, locally finite type on smooth atlases, a
proper relative diagonal and universal closedness) transfer along the
representation equivalence to an étale presentation of the representing
algebraic space. Step 1 of `genericChartPullbackFiniteSchemeRep`. -/
@[blueprint "generic_chart_pullback_to_base_properties"]
theorem genericChartPullbackToBaseProperties {K : Type u} [Field K]
    {S X : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack S) (V : IntegralClosedSubstack X)
    (q : StackOver.Hom (W.W.toStackOver S) (V.W.toStackOver X))
    (hq : IsProperMorphismDMStacks (closedSubstack_inherits_stack_properties S W)
      (closedSubstack_inherits_stack_properties X V) q)
    (U' : Scheme.{u})
    (aV' : StackInGroupoids.Hom (schemeStack U') V.W.toStack)
    (R' : SpaceRep q.left aV') :
    HoldsViaSome @LocallyOfFiniteType R'.toBase ∧
    HoldsViaSome @QuasiSeparated R'.toBase ∧
    HoldsViaSome @QuasiCompact R'.toBase ∧
    IsSeparatedHom R'.toBase := by
  have hclause1 := hq.1
  have hclause2 := hq.2.1
  have h1 : HoldsViaSome @LocallyOfFiniteType R'.toBase := by
    obtain ⟨U0, a0, ha0⟩ := R'.isAlgebraicSpace.exists_etaleAtlas
    let π : EtalePresentation R'.space := ⟨U0, a0, ha0⟩
    let Lπ : (schemeStack π.U).toSchPseudofunctor.StrongTrans
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} q.left aV') :=
      (HodgeAtoms.Stack.ofPresheafHom π.a).vcomp R'.bicategoricalEquivalence.hom
    have hEt : IsRepresentableWith (HoldsViaSome @Etale) Lπ :=
      (isRepresentableWith_vcomp_equivalence_hom_iff (HoldsViaSome @Etale)
        R'.bicategoricalEquivalence (HodgeAtoms.Stack.ofPresheafHom π.a)).mp
        (etalePresentation_representable π).1
    have hSurj : IsRepresentableWith (HoldsViaSome @Surjective) Lπ :=
      (isRepresentableWith_vcomp_equivalence_hom_iff (HoldsViaSome @Surjective)
        R'.bicategoricalEquivalence (HodgeAtoms.Stack.ofPresheafHom π.a)).mp
        (etalePresentation_representable π).2
    let Aπ : SmoothAtlas (TauCeti.Stack.twoFiberProduct.{u + 1, u} q.left aV') :=
      { U := π.U
        map := Lπ
        isSmooth := repEtale_to_repSmooth Lπ hEt
        isSurjective := hSurj }
    have happ := hclause2 U' aV' Aπ
    have heq : homOfStrongTrans (X := yoneda.obj π.U) (Y := yoneda.obj U')
        (Lπ.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q.left aV')) =
        π.a ≫ R'.toBase := by
      refine NatTrans.ext (funext fun b => ConcreteCategory.hom_ext _ _ fun x => ?_)
      change (homOfStrongTrans (Lπ.vcomp
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q.left aV'))).app b x =
        (π.a ≫ R'.toBase).app b x
      rw [homOfStrongTrans_app (Lπ.vcomp
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q.left aV')) b x]
      have iso1 := ((CategoryTheory.Cat.Hom.toNatIso
        (CategoryTheory.Pseudofunctor.StrongTrans.isoApp
          R'.bicategoricalEquivalenceToBase ⟨b⟩)).app
        (((HodgeAtoms.Stack.ofPresheafHom π.a).app ⟨b⟩).toFunctor.obj ⟨⟨x⟩⟩))
      exact hom_eq (yoneda.obj U') iso1.hom
    refine (holdsViaSome_iff_exists _).2 ⟨π, ?_⟩
    rw [← heq]
    exact happ
  have h2 : HoldsViaSome @QuasiSeparated R'.toBase := by
    obtain ⟨U0, a0, ha0⟩ := R'.isAlgebraicSpace.exists_etaleAtlas
    let 𝒰 := U0.affineCover
    let f : ∐ 𝒰.X ⟶ U0 := Limits.Sigma.desc 𝒰.f
    have : Etale f := by
      have : IsZariskiLocalAtSource @Etale.{u} :=
        HasRingHomProperty.instIsZariskiLocalAtSource (P := @Etale.{u})
      exact IsZariskiLocalAtSource.sigmaDesc (P := @Etale.{u}) fun _ => inferInstance
    have : Surjective f := ⟨fun x => by
      obtain ⟨i, y, rfl⟩ := 𝒰.exists_eq x
      exact ⟨Limits.Sigma.ι 𝒰.X i y, by simp [f, ← Scheme.Hom.comp_apply]⟩⟩
    let π : EtalePresentation R'.space := ⟨∐ 𝒰.X, yoneda.map f ≫ a0, ha0.yoneda_map_comp f⟩
    have : (∐ 𝒰.X).IsSeparated := Stacks.AlgebraicGeometry.isSeparated_sigma_of_isAffine 𝒰.X fun i => inferInstance
    exact (holdsViaSome_iff_exists _).2 ⟨π, inferInstance⟩
  have h4 : IsSeparatedHom R'.toBase :=
    genericChartPullbackToBaseSeparated W V q hq U' aV' R'
  have h3 : HoldsViaSome @QuasiCompact R'.toBase := by
    -- One affine etale atlas of W base-changes to a chart of R' whose map to U'
    -- is finite over the quasi-compact projection E x_K U' -> U'.
    have hW := closedSubstack_inherits_stack_properties S W
    obtain ⟨Eover, pE, hEaff, _, hEet, hEsurj⟩ :=
      exists_affine_etale_atlas (W.W.toStackOver S) hW.1 hW.2.2
    have : IsAffine Eover.left := hEaff
    have hEcomp : CompactSpace Eover.left := inferInstance
    have hboth : IsRepresentableWith
        (fun {F : SchemePresheaf} {T : Scheme} (q : F ⟶ yoneda.obj T) =>
          HoldsViaSome @Etale q ∧ HoldsViaSome @Surjective q) pE.left := by
      refine ⟨hEet.1, hEet.2.1, fun Tbase tbase => ?_⟩
      obtain ⟨Re, hRe⟩ := hEet.2.2 Tbase tbase
      obtain ⟨Rs, hRs⟩ := hEsurj.2.2 Tbase tbase
      obtain ⟨eRS, heRS⟩ := space_representation_iso_over_base Rs Re
      refine ⟨Re, hRe, ?_⟩
      obtain ⟨πs, hπs⟩ := hRs
      refine ⟨⟨πs.U, πs.a ≫ eRS.hom, πs.isEtaleAtlas.comp_iso eRS⟩, ?_⟩
      have hpreS : yoneda.preimage ((πs.a ≫ eRS.hom) ≫ Re.toBase) =
          yoneda.preimage (πs.a ≫ Rs.toBase) := by
        apply yoneda.map_injective
        rw [yoneda.map_preimage, yoneda.map_preimage, Category.assoc, heRS]
      rw [hpreS]
      exact hπs
    obtain ⟨Q, φQ, hQbase, hPull⟩ :=
      spaceRep_vcomp_of_representable pE.left q.left aV' hboth R'
    let ZV : StackOver (Spec (CommRingCat.of K)) := V.W.toStackOver X
    let fE : StackInGroupoids.Hom (schemeStack Eover.left) ZV.X :=
      pE.left.vcomp q.left
    let φ : Eover.left ⟶ Spec (CommRingCat.of K) :=
      ZV.str ((fE.app (.mk (op Eover.left))).toFunctor.obj (StacksBridge.mapObj (𝟙 Eover.left)))
    let ψ : U' ⟶ Spec (CommRingCat.of K) :=
      ZV.str ((aV'.app (.mk (op U'))).toFunctor.obj
        (StacksBridge.mapObj (𝟙 U')))
    let P : Scheme.{u} := Limits.pullback φ ψ
    let pr1 : P ⟶ Eover.left := Limits.pullback.fst φ ψ
    let prU : P ⟶ U' := Limits.pullback.snd φ ψ
    let a' : StackInGroupoids.Hom (schemeStack P) ZV.X :=
      (schemeStackMap pr1).vcomp fE
    let b' : StackInGroupoids.Hom (schemeStack P) ZV.X :=
      (schemeStackMap prU).vcomp aV'
    have hφ : QuasiCompact φ :=
      Stacks.AlgebraicGeometry.quasiCompact_of_compactSpace_of_isAffine φ inferInstance hEcomp
    have hprU : QuasiCompact prU := by
      have : QuasiCompact φ := hφ
      infer_instance
    -- The structure map is invariant under isomorphism in a fibre.
    have hstrIso : ∀ {T : Scheme.{u}} {x y : ZV.X.toSchPseudofunctor.obj (.mk (op T))},
        (x ≅ y) → ZV.str x = ZV.str y := by
      intro T x y e
      exact hom_eq (yoneda.obj (Spec (CommRingCat.of K)))
        ((((ZV).toBase.app (.mk (op T))).toFunctor).mapIso e).hom
    -- The structure map of a restricted object is the composite with the structure map.
    have hstrMap : ∀ {S T : Scheme.{u}} (u : T ⟶ S)
        (y : ZV.X.toSchPseudofunctor.obj (.mk (op S))),
        ZV.str ((((ZV.X).toSchPseudofunctor).map u.op.toLoc).toFunctor.obj y) = u ≫ ZV.str y := by
      intro S T u y
      have e := (Cat.Hom.toNatIso ((ZV).toBase.naturality u.op.toLoc)).app y
      calc ZV.str ((((ZV.X).toSchPseudofunctor).map u.op.toLoc).toFunctor.obj y)
          = pt (yoneda.obj (Spec (CommRingCat.of K)))
              ((((schemeStack (Spec (CommRingCat.of K))).toSchPseudofunctor).map
                u.op.toLoc).toFunctor.obj (((ZV).toBase.app (.mk (op S))).toFunctor.obj y)) :=
            hom_eq _ e.hom
        _ = (yoneda.obj (Spec (CommRingCat.of K))).map u.op
              (pt (yoneda.obj (Spec (CommRingCat.of K)))
                ((((ZV).toBase.app (.mk (op S))).toFunctor.obj y))) := pt_map _ u _
        _ = u ≫ ZV.str y := rfl
    -- The structure map of the value of `fE` at `u` is `u ≫ φ`, and similarly for `aV'`.
    have hstrF : ∀ {b : Scheme.{u}} (u : b ⟶ Eover.left),
        ZV.str ((fE.app (.mk (op b))).toFunctor.obj (StacksBridge.mapObj u)) = u ≫ φ := by
      intro b u
      have e := StacksBridge.appCompIso fE u (𝟙 Eover.left)
      simp only [Category.comp_id] at e
      calc ZV.str ((fE.app (.mk (op b))).toFunctor.obj (StacksBridge.mapObj u))
          = ZV.str ((((ZV.X).toSchPseudofunctor).map u.op.toLoc).toFunctor.obj
              ((fE.app (.mk (op Eover.left))).toFunctor.obj (StacksBridge.mapObj (𝟙 Eover.left)))) := hstrIso e
        _ = u ≫ ZV.str ((fE.app (.mk (op Eover.left))).toFunctor.obj (StacksBridge.mapObj (𝟙 Eover.left))) :=
            hstrMap u _
        _ = u ≫ φ := rfl
    have hstrR : ∀ {b : Scheme.{u}} (s : b ⟶ U'),
        ZV.str ((aV'.app (.mk (op b))).toFunctor.obj (StacksBridge.mapObj s)) = s ≫ ψ := by
      intro b s
      have e := StacksBridge.appCompIso aV' s (𝟙 U')
      simp only [Category.comp_id] at e
      calc ZV.str ((aV'.app (.mk (op b))).toFunctor.obj (StacksBridge.mapObj s))
          = ZV.str ((((ZV.X).toSchPseudofunctor).map s.op.toLoc).toFunctor.obj
              ((aV'.app (.mk (op U'))).toFunctor.obj
                (StacksBridge.mapObj (𝟙 U')))) := hstrIso e
        _ = s ≫ ZV.str ((aV'.app (.mk (op U'))).toFunctor.obj
              (StacksBridge.mapObj (𝟙 U'))) := hstrMap s _
        _ = s ≫ ψ := rfl
    -- An isomorphism in `Z` between values of `fE` and `aV'` forces the structure maps to agree.
    have hS1 : ∀ {b : Scheme.{u}} (u : b ⟶ Eover.left) (s : b ⟶ U'),
        ((fE.app (.mk (op b))).toFunctor.obj (StacksBridge.mapObj u) ≅
          (aV'.app (.mk (op b))).toFunctor.obj (StacksBridge.mapObj s)) → u ≫ φ = s ≫ ψ := by
      intro b u s i
      rw [← hstrF u, ← hstrR s]
      exact hstrIso i
    -- Values of the composites `a'`, `b'` at a map to `P`.
    have hAobj : ∀ {b : Scheme.{u}} (t : b ⟶ P),
        (a'.app (.mk (op b))).toFunctor.obj (StacksBridge.mapObj t) =
          (fE.app (.mk (op b))).toFunctor.obj (StacksBridge.mapObj (t ≫ pr1)) := by
      intro b t
      have hst : ((schemeStackMap pr1).app (.mk (op b))).toFunctor.obj
          (StacksBridge.mapObj t) = StacksBridge.mapObj (t ≫ pr1) := by
        apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj Eover.left) (op b)).injective
        simp only [HodgeAtoms.schemeStackMap_def, StacksBridge.mapObj_eq]
        rfl
      exact congrArg (fE.app (.mk (op b))).toFunctor.obj hst
    have hBobj : ∀ {b : Scheme.{u}} (t : b ⟶ P),
        (b'.app (.mk (op b))).toFunctor.obj (StacksBridge.mapObj t) =
          (aV'.app (.mk (op b))).toFunctor.obj (StacksBridge.mapObj (t ≫ prU)) := by
      intro b t
      have hst : ((schemeStackMap prU).app (.mk (op b))).toFunctor.obj
          (StacksBridge.mapObj t) = StacksBridge.mapObj (t ≫ prU) := by
        apply (Pseudofunctor.ofPresheaf.objEquiv
          (P := yoneda.obj U') (op b)).injective
        simp only [HodgeAtoms.schemeStackMap_def, StacksBridge.mapObj_eq]
        rfl
      exact congrArg (aV'.app (.mk (op b))).toFunctor.obj hst
    -- `a'` and `b'` have the same structure map at the identity of `P`.
    have hS2 : ZV.str ((a'.app (.mk (op P))).toFunctor.obj (StacksBridge.mapObj (𝟙 P))) =
        ZV.str ((b'.app (.mk (op P))).toFunctor.obj (StacksBridge.mapObj (𝟙 P))) := by
      calc ZV.str ((a'.app (.mk (op P))).toFunctor.obj (StacksBridge.mapObj (𝟙 P)))
          = ZV.str ((fE.app (.mk (op P))).toFunctor.obj
              (StacksBridge.mapObj (𝟙 P ≫ pr1))) := congrArg ZV.str (hAobj (𝟙 P))
        _ = pr1 ≫ φ := by
            rw [Category.id_comp]
            exact hstrF pr1
        _ = prU ≫ ψ := Limits.pullback.condition
        _ = ZV.str ((aV'.app (.mk (op P))).toFunctor.obj
              (StacksBridge.mapObj (𝟙 P ≫ prU))) := by
            rw [Category.id_comp]
            exact (hstrR prU).symm
        _ = ZV.str ((b'.app (.mk (op P))).toFunctor.obj (StacksBridge.mapObj (𝟙 P))) :=
            congrArg ZV.str (hBobj (𝟙 P)).symm
    have hVdm : IsDeligneMumford ZV.X :=
      (closedSubstack_inherits_stack_properties X V).1
    have hVsep : dmFiniteTypeProperStacks.IsSeparatedStack ZV :=
      (closedSubstack_inherits_stack_properties X V).2.1
    have hscheme : ∃ (Z : Scheme.{u}) (fP : Z ⟶ P) (e : yoneda.obj Z ≅ Q.space),
        IsFinite fP ∧ e.hom ≫ Q.toBase = yoneda.map (fP ≫ prU) := by
      have hrepa := scheme_to_DMStack_representable (X := ZV.X) hVdm P a'
      obtain ⟨-, -, hR0exists⟩ := hrepa
      obtain ⟨R0, -⟩ := hR0exists P b'
      obtain ⟨Zc, fZ, eZ, hfinZ, hfZ⟩ :=
        finite_isomSpace_of_separated_dm ZV hVdm hVsep P a' b'
          (by have h := hS2; rw [StacksBridge.mapObj_eq] at h; exact h) R0
      obtain ⟨Rfib, isoB, hBbase, -⟩ :=
        flatProperAtlasFibreIsoPresheaf (X := ZV) hVdm Eover.left fE U' aV'
      obtain ⟨eQR, heQR⟩ := space_representation_iso_over_base Rfib Q
      obtain ⟨isoPW, hisoPW1, -⟩ := StacksBridge.isomSpace_iso_isomPointwise R0
      have hisoPWcompat : isoPW.hom ≫ StacksBridge.isomPointwiseToBase a' b' =
          R0.isomToBase := by
        ext bobj sobj
        obtain ⟨i, hi⟩ := hisoPW1 bobj sobj
        show (StacksBridge.isomPointwiseToBase a' b').app bobj (isoPW.hom.app bobj sobj) =
          R0.isomToBase.app bobj sobj
        rw [hi]
        exact StacksBridge.isomPointwiseToBase_app a' b' bobj _
      refine ⟨Zc, fZ, eZ ≪≫ isoPW ≪≫ isoB.symm ≪≫ eQR, hfinZ, ?_⟩
      simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
      erw [heQR, hBbase]
      have hmid :
          isoPW.hom ≫ StacksBridge.isomPointwiseToBase a' b' ≫ yoneda.map prU =
            R0.isomToBase ≫ yoneda.map prU := by
        rw [← Category.assoc, hisoPWcompat]
      erw [congrArg (fun m => eZ.hom ≫ m) hmid]
      rw [← Category.assoc, hfZ]
      exact (yoneda.map_comp fZ prU).symm
    obtain ⟨Z, fP, e, hfin, hcommZ⟩ := hscheme
    have hEtAtlas : EtaleAtlas (e.hom ≫ φQ) := by
      have hr := R'.isAlgebraicSpace.representableDiagonal.relativelyRepresentable
        (e.hom ≫ φQ)
      refine EtaleAtlas.of_snd hr ?_ ?_
      · intro T g
        obtain ⟨Wpull, kpull, qpull, hpb, hP⟩ := hPull T g
        have hsq : IsPullback (hr.fst g ≫ e.hom) (yoneda.map (hr.snd g)) φQ g :=
          (hr.isPullback g).of_iso (Iso.refl _) e (Iso.refl _) (Iso.refl _)
            (by simp [Category.id_comp])
            (by simp [Category.id_comp, Category.comp_id])
            (by simp [Category.comp_id])
            (by simp [Category.id_comp, Category.comp_id])
        let isoPQ : yoneda.obj (hr.pullback g) ≅ Wpull :=
          hsq.isoIsPullback Q.space (yoneda.obj T) hpb
        have hsnd : isoPQ.hom ≫ qpull = yoneda.map (hr.snd g) :=
          hsq.isoIsPullback_hom_snd Q.space (yoneda.obj T) hpb
        have hEtMap : HoldsViaSome @Etale (yoneda.map (hr.snd g)) := by
          obtain ⟨π, hπ⟩ := hP.1
          refine ⟨⟨π.U, π.a ≫ isoPQ.inv, π.isEtaleAtlas.comp_iso isoPQ.symm⟩, ?_⟩
          have hpreπ : yoneda.preimage ((π.a ≫ isoPQ.inv) ≫ yoneda.map (hr.snd g)) =
              yoneda.preimage (π.a ≫ qpull) := by
            apply yoneda.map_injective
            rw [yoneda.map_preimage, yoneda.map_preimage, Category.assoc, ← hsnd,
              Iso.inv_hom_id_assoc]
          rw [hpreπ]
          exact hπ
        exact (holdsViaSome_etale_iff_scheme_etale_component (hr.snd g)).1 hEtMap
      · intro T g
        obtain ⟨Wpull, kpull, qpull, hpb, hP⟩ := hPull T g
        have hsq : IsPullback (hr.fst g ≫ e.hom) (yoneda.map (hr.snd g)) φQ g :=
          (hr.isPullback g).of_iso (Iso.refl _) e (Iso.refl _) (Iso.refl _)
            (by simp [Category.id_comp])
            (by simp [Category.id_comp, Category.comp_id])
            (by simp [Category.comp_id])
            (by simp [Category.id_comp, Category.comp_id])
        let isoPQ : yoneda.obj (hr.pullback g) ≅ Wpull :=
          hsq.isoIsPullback Q.space (yoneda.obj T) hpb
        have hsnd : isoPQ.hom ≫ qpull = yoneda.map (hr.snd g) :=
          hsq.isoIsPullback_hom_snd Q.space (yoneda.obj T) hpb
        have hSurjMap : HoldsViaSome @Surjective (yoneda.map (hr.snd g)) := by
          obtain ⟨π, hπ⟩ := hP.2
          refine ⟨⟨π.U, π.a ≫ isoPQ.inv, π.isEtaleAtlas.comp_iso isoPQ.symm⟩, ?_⟩
          have hpreπ : yoneda.preimage ((π.a ≫ isoPQ.inv) ≫ yoneda.map (hr.snd g)) =
              yoneda.preimage (π.a ≫ qpull) := by
            apply yoneda.map_injective
            rw [yoneda.map_preimage, yoneda.map_preimage, Category.assoc, ← hsnd,
              Iso.inv_hom_id_assoc]
          rw [hpreπ]
          exact hπ
        have hEvery :=
          (holdsViaSome_iff_holdsViaEvery (P := @Surjective) (Or.inr (Or.inl rfl))
            (IsAlgebraicSpace.yoneda_obj (hr.pullback g)) (yoneda.map (hr.snd g))).1
            hSurjMap
        have hId : EtaleAtlas (yoneda.map (𝟙 (hr.pullback g))) :=
          (etaleAtlas_yoneda_map_iff (𝟙 (hr.pullback g))).2 ⟨inferInstance, inferInstance⟩
        have hpreId : yoneda.preimage
            (yoneda.map (𝟙 (hr.pullback g)) ≫ yoneda.map (hr.snd g)) = hr.snd g := by
          apply yoneda.map_injective
          rw [yoneda.map_preimage, yoneda.map_id, Category.id_comp]
        exact hpreId ▸ hEvery ⟨hr.pullback g, yoneda.map (𝟙 (hr.pullback g)), hId⟩
    have hqc : QuasiCompact (fP ≫ prU) := by
      have : IsFinite fP := hfin
      have : QuasiCompact fP := inferInstance
      have : QuasiCompact prU := hprU
      exact inferInstance
    refine (holdsViaSome_iff_exists _).2 ⟨⟨Z, e.hom ≫ φQ, hEtAtlas⟩, ?_⟩
    have hpre : yoneda.preimage ((e.hom ≫ φQ) ≫ R'.toBase) = fP ≫ prU := by
      apply yoneda.map_injective
      rw [yoneda.map_preimage, Category.assoc, ← hQbase]
      exact hcommZ
    rw [hpre]
    exact hqc
  exact ⟨h1, h2, h3, h4⟩

end HodgeAtoms.Stack
