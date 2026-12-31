module

public meta import HodgeAtoms.Blueprint.Attr

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map

import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api
import HodgeAtoms.Nodes.«def».chow.pointed_etale_chart_refinement_common_field_point
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.map_mem_of_field_points
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.scheme_case
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.lift_comp_inclusion
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum.finite_presheaf_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.closed_substack_mem_of_points_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.wholeIntegralClosedSubstack
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.stack_top_is_closed_substack.top
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.tensor_power_rational_section_exists_child1.dense_open_chart_reduced
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_atlas_points_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.codimension_one_open.atlas_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.closed_substack_inverse_image_scheme_rep
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.closed_substack_cancel_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.local_saturated_predicates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_norm_open_equiv
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_unique_component_length_one
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.FiniteDominant

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Cancelling a fibrewise fully faithful morphism from the right and bottom legs of a 2-Cartesian
square of stacks in groupoids (up to a 2-isomorphism on the right leg) yields a 2-Cartesian square. -/
theorem isTwoCartesian_of_comp_fullyFaithful
    {P B C V D : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom P B) (g : StackInGroupoids.Hom P C)
    (r : StackInGroupoids.Hom B V) (s : StackInGroupoids.Hom C V)
    (v : StackInGroupoids.Hom V D)
    (hv : ∀ b : LocallyDiscrete Scheme.{u}ᵒᵖ,
      (v.app b).toFunctor.Full ∧ (v.app b).toFunctor.Faithful)
    (r' : StackInGroupoids.Hom B D)
    (er : @Iso _ Pseudofunctor.StrongTrans.homCategory (r.vcomp v) r')
    (hCart : IsTwoCartesian f g r' (s.vcomp v)) :
    IsTwoCartesian f g r s := by
  classical
  obtain ⟨cell_p, hEquiv_p⟩ := hCart.exists_lift_isEquivalence
  let cell_D : @Iso _ Pseudofunctor.StrongTrans.homCategory
      ((f.vcomp r).vcomp v) ((g.vcomp s).vcomp v) :=
    @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ (strongTrans_vcomp_assoc f r v) ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) f er ≪≫
      cell_p ≪≫
      (@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ (strongTrans_vcomp_assoc g s v)).symm
  -- Typed components of `cell_D` so `v.preimage` is well-typed under `implicit` transparency.
  let cD : ∀ (a : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : P.toSchPseudofunctor.obj a),
      (v.app a).toFunctor.obj (((f.vcomp r).app a).toFunctor.obj x) ⟶
        (v.app a).toFunctor.obj (((g.vcomp s).app a).toFunctor.obj x) :=
    fun a x => (cell_D.hom.as.app a).toNatTrans.app x
  let cD_inv : ∀ (a : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : P.toSchPseudofunctor.obj a),
      (v.app a).toFunctor.obj (((g.vcomp s).app a).toFunctor.obj x) ⟶
        (v.app a).toFunctor.obj (((f.vcomp r).app a).toFunctor.obj x) :=
    fun a x => (cell_D.inv.as.app a).toNatTrans.app x
  let cell_r : @Iso _ Pseudofunctor.StrongTrans.homCategory (f.vcomp r) (g.vcomp s) := by
    refine Pseudofunctor.StrongTrans.isoMk (fun a => Cat.Hom.isoMk
      (NatIso.ofComponents (fun x =>
        letI : (v.app a).toFunctor.Full := (hv a).1
        letI : (v.app a).toFunctor.Faithful := (hv a).2
        { hom := (v.app a).toFunctor.preimage (cD a x)
          inv := (v.app a).toFunctor.preimage (cD_inv a x)
          hom_inv_id := (v.app a).toFunctor.map_injective
            ((CategoryTheory.Functor.map_comp (v.app a).toFunctor _ _).trans
              ((congrArg₂ (· ≫ ·) (Functor.map_preimage (v.app a).toFunctor (cD a x))
                (Functor.map_preimage (v.app a).toFunctor (cD_inv a x))).trans
                ((congrArg (fun m => (m.as.app a).toNatTrans.app x) cell_D.hom_inv_id).trans
                  (CategoryTheory.Functor.map_id (v.app a).toFunctor _).symm)))
          inv_hom_id := (v.app a).toFunctor.map_injective
            ((CategoryTheory.Functor.map_comp (v.app a).toFunctor _ _).trans
              ((congrArg₂ (· ≫ ·) (Functor.map_preimage (v.app a).toFunctor (cD_inv a x))
                (Functor.map_preimage (v.app a).toFunctor (cD a x))).trans
                ((congrArg (fun m => (m.as.app a).toNatTrans.app x) cell_D.inv_hom_id).trans
                  (CategoryTheory.Functor.map_id (v.app a).toFunctor _).symm))) })
      (fun {x y} k => by
        have : (v.app a).toFunctor.Full := (hv a).1
        have : (v.app a).toFunctor.Faithful := (hv a).2
        apply (v.app a).toFunctor.map_injective
        exact (CategoryTheory.Functor.map_comp (v.app a).toFunctor _ _).trans
          ((congrArg (_ ≫ ·) (Functor.map_preimage (v.app a).toFunctor (cD a y))).trans
            (((cell_D.hom.as.app a).toNatTrans.naturality k).trans
              ((congrArg (· ≫ _) (Functor.map_preimage (v.app a).toFunctor (cD a x)).symm).trans
                (CategoryTheory.Functor.map_comp (v.app a).toFunctor _ _).symm))))))
      (fun {aa bb} m => by
        have : (v.app aa).toFunctor.Full := (hv aa).1
        have : (v.app aa).toFunctor.Faithful := (hv aa).2
        have : (v.app bb).toFunctor.Full := (hv bb).1
        have : (v.app bb).toFunctor.Faithful := (hv bb).2
        apply Cat.Hom₂.ext
        apply NatTrans.ext
        funext x
        apply (v.app bb).toFunctor.map_injective
        have hnat := congrArg (fun α : _ => α.toNatTrans.app x) (cell_D.hom.as.naturality m)
        have hvn : (v.app bb).toFunctor.map
              ((V.toSchPseudofunctor.map m).toFunctor.map
                ((v.app aa).toFunctor.preimage (cD aa x))) ≫
            ((v.naturality m).hom.toNatTrans.app (((g.vcomp s).app aa).toFunctor.obj x)) =
          ((v.naturality m).hom.toNatTrans.app (((f.vcomp r).app aa).toFunctor.obj x)) ≫
            (D.toSchPseudofunctor.map m).toFunctor.map (cD aa x) := by
          have h1 := (v.naturality m).hom.toNatTrans.naturality
            ((v.app aa).toFunctor.preimage (cD aa x))
          change (v.app bb).toFunctor.map
              ((V.toSchPseudofunctor.map m).toFunctor.map
                ((v.app aa).toFunctor.preimage (cD aa x))) ≫
              ((v.naturality m).hom.toNatTrans.app (((g.vcomp s).app aa).toFunctor.obj x)) =
            ((v.naturality m).hom.toNatTrans.app (((f.vcomp r).app aa).toFunctor.obj x)) ≫
              (D.toSchPseudofunctor.map m).toFunctor.map
                ((v.app aa).toFunctor.map ((v.app aa).toFunctor.preimage (cD aa x))) at h1
          rw [Functor.map_preimage] at h1
          exact h1
        have hnatL : (((f.vcomp r).vcomp v).naturality m).hom.toNatTrans.app x =
            (v.app bb).toFunctor.map (((f.vcomp r).naturality m).hom.toNatTrans.app x) ≫
              (v.naturality m).hom.toNatTrans.app (((f.vcomp r).app aa).toFunctor.obj x) := by
          change (𝟙 _ ≫ (v.app bb).toFunctor.map (((f.vcomp r).naturality m).hom.toNatTrans.app x) ≫
            𝟙 _ ≫ (v.naturality m).hom.toNatTrans.app (((f.vcomp r).app aa).toFunctor.obj x) ≫ 𝟙 _) = _
          simp only [Category.id_comp, Category.comp_id]
        have hnatR : (((g.vcomp s).vcomp v).naturality m).hom.toNatTrans.app x =
            (v.app bb).toFunctor.map (((g.vcomp s).naturality m).hom.toNatTrans.app x) ≫
              (v.naturality m).hom.toNatTrans.app (((g.vcomp s).app aa).toFunctor.obj x) := by
          change (𝟙 _ ≫ (v.app bb).toFunctor.map (((g.vcomp s).naturality m).hom.toNatTrans.app x) ≫
            𝟙 _ ≫ (v.naturality m).hom.toNatTrans.app (((g.vcomp s).app aa).toFunctor.obj x) ≫ 𝟙 _) = _
          simp only [Category.id_comp, Category.comp_id]
        have h1 : (v.app bb).toFunctor.map
              (((f.vcomp r).naturality m).hom.toNatTrans.app x ≫
                (V.toSchPseudofunctor.map m).toFunctor.map
                  ((v.app aa).toFunctor.preimage (cD aa x))) ≫
            ((v.naturality m).hom.toNatTrans.app (((g.vcomp s).app aa).toFunctor.obj x)) =
          (v.app bb).toFunctor.map
              ((v.app bb).toFunctor.preimage (cD bb ((P.toSchPseudofunctor.map m).toFunctor.obj x)) ≫
                ((g.vcomp s).naturality m).hom.toNatTrans.app x) ≫
            ((v.naturality m).hom.toNatTrans.app (((g.vcomp s).app aa).toFunctor.obj x)) := by
          rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
            Functor.map_preimage, Category.assoc, hvn, ← Category.assoc, ← hnatL]
          exact hnat.symm.trans ((congrArg (cD bb ((P.toSchPseudofunctor.map m).toFunctor.obj x) ≫ ·) hnatR).trans
            (Category.assoc _ _ _).symm)
        have : IsIso ((v.naturality m).hom.toNatTrans.app (((g.vcomp s).app aa).toFunctor.obj x)) :=
          (D.isGroupoid (Opposite.unop bb.as)).all_isIso _
        exact (cancel_mono ((v.naturality m).hom.toNatTrans.app
          (((g.vcomp s).app aa).toFunctor.obj x))).mp h1.symm)
  have hcell_map : ∀ (b : Scheme.{u}ᵒᵖ) (w : P.toSchPseudofunctor.obj ⟨b⟩),
      (v.app ⟨b⟩).toFunctor.map ((cell_r.hom.as.app ⟨b⟩).toNatTrans.app w) =
        (er.hom.as.app ⟨b⟩).toNatTrans.app ((f.app ⟨b⟩).toFunctor.obj w) ≫
          (cell_p.hom.as.app ⟨b⟩).toNatTrans.app w := by
    intro b w
    have : (v.app ⟨b⟩).toFunctor.Full := (hv ⟨b⟩).1
    have : (v.app ⟨b⟩).toFunctor.Faithful := (hv ⟨b⟩).2
    have hD_gen : ∀ {φ₁ φ₂ ψ₂ χ₂ χ₁ : P.toSchPseudofunctor ⟶ D.toSchPseudofunctor}
        (h₁ : φ₁ = φ₂) (h₂ : χ₁ = χ₂)
        (α : @Iso _ Pseudofunctor.StrongTrans.homCategory φ₂ ψ₂)
        (β : @Iso _ Pseudofunctor.StrongTrans.homCategory ψ₂ χ₂),
        (((@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ h₁ ≪≫ α ≪≫ β ≪≫
            (@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ h₂).symm).hom.as.app ⟨b⟩).toNatTrans.app w) =
          eqToHom (congrArg (fun F : P.toSchPseudofunctor ⟶ D.toSchPseudofunctor =>
            (F.app ⟨b⟩).toFunctor.obj w) h₁) ≫
          (α.hom.as.app ⟨b⟩).toNatTrans.app w ≫
          (β.hom.as.app ⟨b⟩).toNatTrans.app w ≫
          eqToHom (congrArg (fun F : P.toSchPseudofunctor ⟶ D.toSchPseudofunctor =>
            (F.app ⟨b⟩).toFunctor.obj w) h₂.symm) := by
      rintro φ₁ _ ψ₂ χ₂ _ rfl rfl α β
      change (𝟙 _ ≫ (α.hom.as.app ⟨b⟩).toNatTrans.app w ≫
        (β.hom.as.app ⟨b⟩).toNatTrans.app w ≫ 𝟙 _) = _
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    have hD_eq := hD_gen (strongTrans_vcomp_assoc f r v) (strongTrans_vcomp_assoc g s v)
      (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) f er) cell_p
    have hD_simp : cD ⟨b⟩ w =
        (er.hom.as.app ⟨b⟩).toNatTrans.app ((f.app ⟨b⟩).toFunctor.obj w) ≫
          (cell_p.hom.as.app ⟨b⟩).toNatTrans.app w :=
      hD_eq.trans
        ((congrArg (· ≫ _) (eqToHom_refl _ rfl)).trans
          ((Category.id_comp _).trans
            (congrArg (_ ≫ ·)
              ((congrArg (_ ≫ ·) (eqToHom_refl _ rfl)).trans (Category.comp_id _)))))
    exact (Functor.map_preimage (v.app ⟨b⟩).toFunctor (cD ⟨b⟩ w)).trans hD_simp
  refine ⟨{
    apex := P.toSchPseudofunctor
    fst := f
    snd := g
    comm := cell_r
    isGroupoidValued_source := fun T => B.isGroupoid_obj _
    isGroupoidValued_target := fun T => V.isGroupoid_obj _
    isGroupoidValued_base := fun T => C.isGroupoid_obj _
    isEquivalence := by
      intro b
      let L_p := ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} r' (s.vcomp v) f g cell_p).app ⟨b⟩).toFunctor
      have : L_p.IsEquivalence := hEquiv_p b
      let vF := (v.app ⟨b⟩).toFunctor
      have : vF.Full := (hv ⟨b⟩).1
      have : vF.Faithful := (hv ⟨b⟩).2
      have hx : ∀ x, (L_p.obj x).iso.hom = (cell_p.hom.as.app ⟨b⟩).toNatTrans.app x := fun x =>
        (congrArg Iso.hom (TauCeti.Stack.twoFiberProduct.liftApp_obj_iso r' (s.vcomp v)
          f g cell_p ⟨b⟩ x)).trans
          (TauCeti.Stack.twoFiberProduct.liftIso_hom r' (s.vcomp v) f g cell_p ⟨b⟩ x)
      have hcr1 : (Pseudofunctor.StrongTrans.isoApp cell_r ⟨b⟩).hom = cell_r.hom.as.app ⟨b⟩ :=
        Pseudofunctor.StrongTrans.isoApp_hom _ _
      let er_iso : ∀ x : B.toSchPseudofunctor.obj ⟨b⟩,
          vF.obj ((r.app ⟨b⟩).toFunctor.obj x) ≅ (r'.app ⟨b⟩).toFunctor.obj x := fun x =>
        { hom := (er.hom.as.app ⟨b⟩).toNatTrans.app x
          inv := (er.inv.as.app ⟨b⟩).toNatTrans.app x
          hom_inv_id := congrArg (fun m => (m.as.app ⟨b⟩).toNatTrans.app x) er.hom_inv_id
          inv_hom_id := congrArg (fun m => (m.as.app ⟨b⟩).toNatTrans.app x) er.inv_hom_id }
      refine { faithful := ⟨?_⟩, full := ⟨?_⟩, essSurj := ⟨?_⟩ }
      · intro x y φ ψ h
        have h1 := congrArg Limits.CategoricalPullback.Hom.fst h
        have h2 := congrArg Limits.CategoricalPullback.Hom.snd h
        apply L_p.map_injective
        exact Limits.CategoricalPullback.hom_ext h1 h2
      · intro x y m
        have hmw0 : (r.app ⟨b⟩).toFunctor.map m.fst ≫
              (Pseudofunctor.StrongTrans.isoApp cell_r ⟨b⟩).hom.toNatTrans.app y =
            (Pseudofunctor.StrongTrans.isoApp cell_r ⟨b⟩).hom.toNatTrans.app x ≫
              (s.app ⟨b⟩).toFunctor.map m.snd := m.w
        rw [hcr1] at hmw0
        have hnat : (er_iso ((f.app ⟨b⟩).toFunctor.obj x)).inv ≫
              vF.map ((r.app ⟨b⟩).toFunctor.map m.fst) =
            (r'.app ⟨b⟩).toFunctor.map m.fst ≫ (er_iso ((f.app ⟨b⟩).toFunctor.obj y)).inv :=
          ((er.inv.as.app ⟨b⟩).toNatTrans.naturality m.fst).symm
        have hmw : (r'.app ⟨b⟩).toFunctor.map m.fst ≫ (L_p.obj y).iso.hom =
            (L_p.obj x).iso.hom ≫ ((s.vcomp v).app ⟨b⟩).toFunctor.map m.snd := by
          rw [hx x, hx y]
          have h1 : vF.map ((r.app ⟨b⟩).toFunctor.map m.fst) ≫
                (er_iso ((f.app ⟨b⟩).toFunctor.obj y)).hom ≫
                (cell_p.hom.as.app ⟨b⟩).toNatTrans.app y =
              ((er_iso ((f.app ⟨b⟩).toFunctor.obj x)).hom ≫
                (cell_p.hom.as.app ⟨b⟩).toNatTrans.app x) ≫
                vF.map ((s.app ⟨b⟩).toFunctor.map m.snd) :=
            (congrArg (vF.map ((r.app ⟨b⟩).toFunctor.map m.fst) ≫ ·) (hcell_map b y)).symm.trans
              ((CategoryTheory.Functor.map_comp vF _ _).symm.trans
                ((congrArg vF.map hmw0).trans
                  ((CategoryTheory.Functor.map_comp vF _ _).trans
                    (congrArg (· ≫ vF.map ((s.app ⟨b⟩).toFunctor.map m.snd)) (hcell_map b x)))))
          have h2 := congrArg ((er_iso ((f.app ⟨b⟩).toFunctor.obj x)).inv ≫ ·) h1
          have hL : (er_iso ((f.app ⟨b⟩).toFunctor.obj x)).inv ≫
                vF.map ((r.app ⟨b⟩).toFunctor.map m.fst) ≫
                (er_iso ((f.app ⟨b⟩).toFunctor.obj y)).hom ≫
                (cell_p.hom.as.app ⟨b⟩).toNatTrans.app y =
              (r'.app ⟨b⟩).toFunctor.map m.fst ≫ (cell_p.hom.as.app ⟨b⟩).toNatTrans.app y :=
            (Category.assoc _ _ _).symm.trans
              ((congrArg (· ≫ _) hnat).trans
                ((Category.assoc _ _ _).trans
                  (congrArg ((r'.app ⟨b⟩).toFunctor.map m.fst ≫ ·)
                    (Iso.inv_hom_id_assoc (er_iso ((f.app ⟨b⟩).toFunctor.obj y)) _))))
          have hR : (er_iso ((f.app ⟨b⟩).toFunctor.obj x)).inv ≫
                ((er_iso ((f.app ⟨b⟩).toFunctor.obj x)).hom ≫
                  (cell_p.hom.as.app ⟨b⟩).toNatTrans.app x) ≫
                  vF.map ((s.app ⟨b⟩).toFunctor.map m.snd) =
              (cell_p.hom.as.app ⟨b⟩).toNatTrans.app x ≫
                vF.map ((s.app ⟨b⟩).toFunctor.map m.snd) :=
            (Category.assoc _ _ _).symm.trans
              ((congrArg (· ≫ vF.map ((s.app ⟨b⟩).toFunctor.map m.snd))
                (Iso.inv_hom_id_assoc (er_iso ((f.app ⟨b⟩).toFunctor.obj x)) _)))
          exact hL.symm.trans (h2.trans hR)
        let n : L_p.obj x ⟶ L_p.obj y := ⟨m.fst, m.snd, hmw⟩
        obtain ⟨k, hk⟩ := L_p.map_surjective n
        exact ⟨k, Limits.CategoricalPullback.hom_ext
          (congrArg (fun φ : L_p.obj x ⟶ L_p.obj y => φ.fst) hk)
          (congrArg (fun φ : L_p.obj x ⟶ L_p.obj y => φ.snd) hk)⟩
      · intro z
        let o : Limits.CategoricalPullback (r'.app ⟨b⟩).toFunctor ((s.vcomp v).app ⟨b⟩).toFunctor :=
          ⟨z.fst, z.snd, (er_iso z.fst).symm ≪≫ vF.mapIso z.iso⟩
        let x := L_p.objPreimage o
        let κ : L_p.obj x ≅ o := L_p.objObjPreimageIso o
        let κ1 : (f.app ⟨b⟩).toFunctor.obj x ≅ z.fst :=
          ⟨κ.hom.fst, κ.inv.fst,
            congrArg Limits.CategoricalPullback.Hom.fst κ.hom_inv_id,
            congrArg Limits.CategoricalPullback.Hom.fst κ.inv_hom_id⟩
        let κ2 : (g.app ⟨b⟩).toFunctor.obj x ≅ z.snd :=
          ⟨κ.hom.snd, κ.inv.snd,
            congrArg Limits.CategoricalPullback.Hom.snd κ.hom_inv_id,
            congrArg Limits.CategoricalPullback.Hom.snd κ.inv_hom_id⟩
        have hκ : (r'.app ⟨b⟩).toFunctor.map κ.hom.fst ≫ ((er_iso z.fst).inv ≫ vF.map z.iso.hom) =
            (cell_p.hom.as.app ⟨b⟩).toNatTrans.app x ≫
              vF.map ((s.app ⟨b⟩).toFunctor.map κ.hom.snd) := by
          have h0 := κ.hom.w
          rw [hx x] at h0
          exact h0
        refine ⟨x, ⟨Limits.CategoricalPullback.mkIso κ1 κ2 ?_⟩⟩
        change (r.app ⟨b⟩).toFunctor.map κ.hom.fst ≫ z.iso.hom =
          (Pseudofunctor.StrongTrans.isoApp cell_r ⟨b⟩).hom.toNatTrans.app x ≫
            (s.app ⟨b⟩).toFunctor.map κ.hom.snd
        rw [hcr1]
        apply vF.map_injective
        have hnat : (er_iso ((f.app ⟨b⟩).toFunctor.obj x)).hom ≫
              (r'.app ⟨b⟩).toFunctor.map κ.hom.fst =
            vF.map ((r.app ⟨b⟩).toFunctor.map κ.hom.fst) ≫ (er_iso z.fst).hom :=
          ((er.hom.as.app ⟨b⟩).toNatTrans.naturality κ.hom.fst).symm
        have h1 := congrArg ((er_iso ((f.app ⟨b⟩).toFunctor.obj x)).hom ≫ ·) hκ
        have hL : (er_iso ((f.app ⟨b⟩).toFunctor.obj x)).hom ≫
              (r'.app ⟨b⟩).toFunctor.map κ.hom.fst ≫ ((er_iso z.fst).inv ≫ vF.map z.iso.hom) =
            vF.map ((r.app ⟨b⟩).toFunctor.map κ.hom.fst) ≫ vF.map z.iso.hom :=
          (Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ _) hnat).trans
              ((Category.assoc _ _ _).trans
                (congrArg (vF.map ((r.app ⟨b⟩).toFunctor.map κ.hom.fst) ≫ ·)
                  (Iso.hom_inv_id_assoc (er_iso z.fst) (vF.map z.iso.hom)))))
        have hR : (er_iso ((f.app ⟨b⟩).toFunctor.obj x)).hom ≫
              ((cell_p.hom.as.app ⟨b⟩).toNatTrans.app x ≫
                vF.map ((s.app ⟨b⟩).toFunctor.map κ.hom.snd)) =
            vF.map ((cell_r.hom.as.app ⟨b⟩).toNatTrans.app x) ≫
              vF.map ((s.app ⟨b⟩).toFunctor.map κ.hom.snd) :=
          (Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ vF.map ((s.app ⟨b⟩).toFunctor.map κ.hom.snd)) (hcell_map b x).symm)
        exact (CategoryTheory.Functor.map_comp vF _ _).trans
          ((hL.symm.trans (h1.trans hR)).trans (CategoryTheory.Functor.map_comp vF _ _).symm) },
    rfl, HEq.rfl, HEq.rfl⟩

/-- A finite dominant morphism from an integral closed substack of a normalization to an integral
closed substack of the ambient stack preserves dimension. -/
theorem finite_substack_dimension_eq
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (X : StackOver B) (V₀ : IntegralClosedSubstack X)
    (a : normalizationDatum X V₀)
    (D : IntegralClosedSubstack a.source) (V : IntegralClosedSubstack X)
    (r : StackOver.Hom (D.W.toStackOver a.source) (V.W.toStackOver X))
    (hr_comm : Nonempty
      (((show D.W.toStack.toSchPseudofunctor ⟶ V.W.toStack.toSchPseudofunctor from r.left) ≫
          (show V.W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
            (V.W.inclusionOver X).left)) ≅
        ((show D.W.toStack.toSchPseudofunctor ⟶ a.source.X.toSchPseudofunctor from
            (D.W.inclusionOver a.source).left) ≫
          (show a.source.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
            a.nu.left.vcomp (V₀.W.inclusionOver X).left))))
    (hr_dense : @Dense (dmFiniteTypeProperStacks.points V.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
      {y | ∃ p : StackFieldPoint D.W.toStack.toSchPseudofunctor,
        y = (show dmFiniteTypeProperStacks.points V.W.toStack from
          Quot.mk _ ⟨p.S, p.isSpecOfField, (r.left.app ⟨op p.S⟩).toFunctor.obj p.x⟩)}) :
    D.dimension = V.dimension := by
  classical
  let : TopologicalSpace (dmFiniteTypeProperStacks.points X.X) :=
    dmFiniteTypeProperStacks.pointsTopology X.X
  let : TopologicalSpace (dmFiniteTypeProperStacks.points V₀.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology V₀.W.toStack
  let : TopologicalSpace (dmFiniteTypeProperStacks.points V.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology V.W.toStack
  let : V₀.W.objects.IsClosedUnderMapObj := V₀.W.isClosedUnderMapObj
  let : V₀.W.objects.IsClosedUnderIsomorphisms := V₀.W.isClosedUnderIsomorphisms
  let : V.W.objects.IsClosedUnderMapObj := V.W.isClosedUnderMapObj
  let : V.W.objects.IsClosedUnderIsomorphisms := V.W.isClosedUnderIsomorphisms
  let : D.W.objects.IsClosedUnderMapObj := D.W.isClosedUnderMapObj
  let : D.W.objects.IsClosedUnderIsomorphisms := D.W.isClosedUnderIsomorphisms
  obtain ⟨er⟩ := hr_comm
  let incV₀ : StackInGroupoids.Hom V₀.W.toStack X.X := (V₀.W.inclusionOver X).left
  let incV : StackInGroupoids.Hom V.W.toStack X.X := (V.W.inclusionOver X).left
  let incD : StackInGroupoids.Hom D.W.toStack a.source.X := (D.W.inclusionOver a.source).left
  let rL : StackInGroupoids.Hom D.W.toStack V.W.toStack := r.left
  let nuL : StackInGroupoids.Hom a.source.X V₀.W.toStack := a.nu.left
  -- 1. Show `V.W ≤ V₀.W` so `V.W.toStack` maps into `V₀.W.toStack`.
  have hV_in_V₀ : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (w : V.W.toStack.toSchPseudofunctor.obj T),
      V₀.W.objects.prop T ((incV.app T).toFunctor.obj w) := by
    refine IntegralClosedSubstack.map_mem_of_fieldPoints V incV V₀.W ?_
    intro b
    obtain ⟨ιV, hιV_emb, hιV_mk⟩ := V.W.exists_isClosedEmbedding_points
    obtain ⟨ιV₀, hιV₀_emb, hιV₀_mk⟩ := V₀.W.exists_isClosedEmbedding_points
    have hιV_eq : ιV = V.W.pointsMap := funext (Quot.ind hιV_mk)
    have hιV₀_eq : ιV₀ = V₀.W.pointsMap := funext (Quot.ind hιV₀_mk)
    rw [hιV_eq] at hιV_emb
    rw [hιV₀_eq] at hιV₀_emb
    let S_closed : Set (dmFiniteTypeProperStacks.points V.W.toStack) :=
      V.W.pointsMap ⁻¹' Set.range V₀.W.pointsMap
    have hS_closed : IsClosed S_closed := hιV₀_emb.isClosed_range.preimage hιV_emb.continuous
    have hsub_S : {y | ∃ p : StackFieldPoint D.W.toStack.toSchPseudofunctor,
        y = (show dmFiniteTypeProperStacks.points V.W.toStack from
          Quot.mk _ ⟨p.S, p.isSpecOfField, (rL.app ⟨op p.S⟩).toFunctor.obj p.x⟩)} ⊆ S_closed := by
      rintro _ ⟨p, rfl⟩
      have he_p : (incV.app ⟨op p.S⟩).toFunctor.obj ((rL.app ⟨op p.S⟩).toFunctor.obj p.x) ≅
          (incV₀.app ⟨op p.S⟩).toFunctor.obj
            ((nuL.app ⟨op p.S⟩).toFunctor.obj ((incD.app ⟨op p.S⟩).toFunctor.obj p.x)) :=
        { hom := (er.hom.as.app ⟨op p.S⟩).toNatTrans.app p.x
          inv := (er.inv.as.app ⟨op p.S⟩).toNatTrans.app p.x
          hom_inv_id := congrArg (fun m => (m.as.app ⟨op p.S⟩).toNatTrans.app p.x) er.hom_inv_id
          inv_hom_id := congrArg (fun m => (m.as.app ⟨op p.S⟩).toNatTrans.app p.x) er.inv_hom_id }
      have hmemV₀ : V₀.W.objects.prop ⟨op p.S⟩
          ((incV.app ⟨op p.S⟩).toFunctor.obj ((rL.app ⟨op p.S⟩).toFunctor.obj p.x)) := by
        have := V₀.W.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms ⟨op p.S⟩
        exact (V₀.W.objects.prop ⟨op p.S⟩).prop_of_iso he_p.symm
          (((nuL.app ⟨op p.S⟩).toFunctor.obj ((incD.app ⟨op p.S⟩).toFunctor.obj p.x))).property
      exact ⟨Quot.mk _ ⟨p.S, p.isSpecOfField,
        ⟨(incV.app ⟨op p.S⟩).toFunctor.obj ((rL.app ⟨op p.S⟩).toFunctor.obj p.x), hmemV₀⟩⟩, rfl⟩
    have hS_univ : S_closed = Set.univ := by
      rw [← hS_closed.closure_eq]
      exact Set.eq_univ_of_subset (closure_mono hsub_S) hr_dense.closure_eq
    have hb_mem : (show dmFiniteTypeProperStacks.points V.W.toStack from Quot.mk _ b) ∈ S_closed := by
      rw [hS_univ]; trivial
    obtain ⟨q₀, hq₀⟩ := hb_mem
    induction q₀ using Quot.ind with
    | mk a₀ =>
      exact ClosedSubstack.mem_of_points_eq V₀.W
        ⟨b.S, b.isSpecOfField, b.x.obj⟩ ⟨a₀.S, a₀.isSpecOfField, a₀.x.obj⟩
        hq₀.symm a₀.x.property
  let ιVV₀ : StackInGroupoids.Hom V.W.toStack V₀.W.toStack := V₀.W.lift incV hV_in_V₀
  have hιVV₀_comp : ιVV₀.vcomp incV₀ = incV := V₀.W.lift_comp_inclusion incV hV_in_V₀
  -- 2. Take an étale surjective atlas `p_V : h_{A_V} ⟶ V` and pull back `a.nu` and `D.W`.
  obtain ⟨A_V, p_V, hpV_et, hpV_surj⟩ := V.etaleAtlas_exists
  let q_V : StackInGroupoids.Hom (schemeStack A_V) V₀.W.toStack := p_V.vcomp ιVV₀
  obtain ⟨R_V, hRV_fin⟩ := a.finite.2.2 A_V q_V
  obtain ⟨A_tilde, e_tilde, hπV_fin⟩ := (finite_presheaf_iff R_V.toBase).mp hRV_fin
  let π_V : A_tilde ⟶ A_V := yoneda.preimage (e_tilde.hom ≫ R_V.toBase)
  have : IsFinite π_V := hπV_fin
  let q_tilde_V : StackInGroupoids.Hom (schemeStack A_tilde) a.source.X :=
    (HodgeAtoms.Stack.ofPresheafHom e_tilde.hom :
      (schemeStack A_tilde).toSchPseudofunctor ⟶
        CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R_V.space) ≫
      R_V.bicategoricalEquivalence.hom ≫
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} nuL q_V
  have hCart1 : IsTwoCartesian q_tilde_V (HodgeAtoms.schemeStackMap π_V) nuL q_V :=
    spaceRep_isTwoCartesian nuL q_V R_V e_tilde
  obtain ⟨A_D, j_D, p_D, hjD_ci, hCart2⟩ :=
    closedSubstackInverseImageSchemeRep (X := a.source) D.W A_tilde q_tilde_V
  have : AlgebraicGeometry.IsClosedImmersion j_D := hjD_ci
  -- 3. Paste `hCart2` and `hCart1` to get `IsTwoCartesian p_D (j_D ≫ π_V) (incD ≫ nuL) q_V`.
  have hCart_paste : IsTwoCartesian p_D (HodgeAtoms.schemeStackMap (j_D ≫ π_V))
      (incD.vcomp nuL) (p_V.vcomp ιVV₀) := by
    have h1 := isTwoCartesian_swap hCart1
    have h2 := isTwoCartesian_swap hCart2
    have h3 := isTwoCartesian_paste_left h1 h2
      (HodgeAtoms.Stack.schemeStackMap_comp_eq j_D π_V) rfl
    exact isTwoCartesian_swap h3
  -- 4. Cancel the fibrewise fully faithful `ιVV₀` using `isTwoCartesian_of_comp_fullyFaithful`.
  have hιVV₀_ff : ∀ b : LocallyDiscrete Scheme.{u}ᵒᵖ,
      (ιVV₀.app b).toFunctor.Full ∧ (ιVV₀.app b).toFunctor.Faithful := by
    intro b
    refine ⟨⟨fun {x y} f => ⟨ObjectProperty.homMk f.hom, rfl⟩⟩, ⟨fun {x y} f₁ f₂ h => ?_⟩⟩
    exact InducedCategory.hom_ext
      (congrArg (fun m : (ιVV₀.app b).toFunctor.obj x ⟶ (ιVV₀.app b).toFunctor.obj y => m.hom) h)
  have hCart_r : IsTwoCartesian p_D (HodgeAtoms.schemeStackMap (j_D ≫ π_V)) rL p_V := by
    have hL : (rL.vcomp ιVV₀).vcomp incV₀ = rL.vcomp incV :=
      (strongTrans_vcomp_assoc rL ιVV₀ incV₀).trans (congrArg (rL.vcomp ·) hιVV₀_comp)
    have hR : (incD.vcomp nuL).vcomp incV₀ = incD.vcomp (nuL.vcomp incV₀) :=
      strongTrans_vcomp_assoc incD nuL incV₀
    let erX : @Iso _ Pseudofunctor.StrongTrans.homCategory
        ((rL.vcomp ιVV₀).vcomp incV₀) ((incD.vcomp nuL).vcomp incV₀) :=
      @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ hL ≪≫ er ≪≫
        (@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ hR).symm
    let er_V₀ : @Iso _ Pseudofunctor.StrongTrans.homCategory (rL.vcomp ιVV₀) (incD.vcomp nuL) :=
      iso_of_vcomp_inclusion_iso V₀.W erX
    exact isTwoCartesian_of_comp_fullyFaithful p_D (HodgeAtoms.schemeStackMap (j_D ≫ π_V))
      rL p_V ιVV₀ hιVV₀_ff (incD.vcomp nuL) er_V₀ hCart_paste
  -- 5. Deduce `p_D` is étale surjective, and `j_D ≫ π_V` is finite dominant.
  have hpD_et : IsRepresentableWith (HoldsViaSome @Etale) p_D :=
    isRepresentableWith_fst_of_isTwoCartesian hCart_r hpV_et
  have hpD_surj : IsRepresentableWith (HoldsViaSome @Surjective) p_D :=
    isRepresentableWith_fst_of_isTwoCartesian hCart_r hpV_surj
  have hFin : IsFinite (j_D ≫ π_V) := inferInstance
  have hDom : IsDominant (j_D ≫ π_V) := by
    refine ⟨?_⟩
    rw [denseRange_iff_closure_range, Set.eq_univ_iff_forall]
    intro w
    rw [mem_closure_iff]
    intro O hO hwO
    have hpV_open : IsOpenMap (dmFiniteTypeProperStacks.pointOfScheme V.W.toStack A_V p_V) := by
      have hfl : IsRepresentableWith (HoldsViaSome (fun {U₁ U₂ : Scheme.{u}} (g : U₁ ⟶ U₂) =>
          Flat g ∧ LocallyOfFinitePresentation g)) p_V := by
        refine ⟨hpV_et.1, hpV_et.2.1, fun S s => ?_⟩
        obtain ⟨Rs, πs, hπs⟩ := hpV_et.2.2 S s
        have : Etale (yoneda.preimage (πs.a ≫ Rs.toBase)) := hπs
        exact ⟨Rs, πs, ⟨inferInstance, inferInstance⟩⟩
      exact etaleAtlas_isOpenMap p_V hfl
    have hImgO : IsOpen (dmFiniteTypeProperStacks.pointOfScheme V.W.toStack A_V p_V '' O) :=
      hpV_open O hO
    obtain ⟨y, ⟨v, hvO, hv_eq⟩, pD_pt, hy_eq⟩ :=
      hr_dense.inter_open_nonempty _ hImgO ⟨_, ⟨w, hwO, rfl⟩⟩
    obtain ⟨cell_r, hEquiv_r⟩ := hCart_r.exists_lift_isEquivalence
    let p_pt : StackInGroupoids.Hom (schemeStack pD_pt.S) D.W.toStack :=
      pointTrans D.W.toStack.toSchPseudofunctor pD_pt.S pD_pt.x
    obtain ⟨K0, hK0, ⟨eK0⟩⟩ := pD_pt.isSpecOfField
    let : Field K0 := hK0.toField
    let s0 : pD_pt.S := eK0.inv (IsLocalRing.closedPoint K0)
    have hpt_match : StackPoints.ofScheme (p_pt.vcomp rL) s0 = StackPoints.ofScheme p_V v := by
      have h1 : StackPoints.ofScheme (p_pt.vcomp rL) s0 =
          Quot.mk _ ⟨pD_pt.S, pD_pt.isSpecOfField, (rL.app ⟨op pD_pt.S⟩).toFunctor.obj pD_pt.x⟩ := by
        change StackPoints.ofObj (((p_pt.vcomp rL).app ⟨op pD_pt.S⟩).toFunctor.obj ⟨⟨𝟙 pD_pt.S⟩⟩) s0 = _
        rw [StackPoints.ofObj_eq_quot_mk]
        refine Quot.sound ⟨Spec (pD_pt.S.residueField s0),
          ⟨pD_pt.S.residueField s0, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          𝟙 _, pD_pt.S.fromSpecResidueField s0, ⟨?_⟩⟩
        have hmapId := (Cat.Hom.toNatIso (V.W.toStack.toSchPseudofunctor.mapId
          ⟨op (Spec (pD_pt.S.residueField s0))⟩)).app
          ((V.W.toStack.toSchPseudofunctor.map (pD_pt.S.fromSpecResidueField s0).op.toLoc).toFunctor.obj
            (((p_pt.vcomp rL).app ⟨op pD_pt.S⟩).toFunctor.obj ⟨⟨𝟙 pD_pt.S⟩⟩))
        have hptId : ((p_pt.app ⟨op pD_pt.S⟩).toFunctor.obj ⟨⟨𝟙 pD_pt.S⟩⟩) ≅ pD_pt.x :=
          (Cat.Hom.toNatIso (D.W.toStack.toSchPseudofunctor.mapId ⟨op pD_pt.S⟩)).app pD_pt.x
        exact hmapId ≪≫
          (V.W.toStack.toSchPseudofunctor.map (pD_pt.S.fromSpecResidueField s0).op.toLoc).toFunctor.mapIso
            ((rL.app ⟨op pD_pt.S⟩).toFunctor.mapIso hptId)
      exact h1.trans (hy_eq.symm.trans hv_eq.symm)
    obtain ⟨L, hL, iS, jV, -, hjV, ⟨eLV⟩⟩ :=
      pointedEtaleChartRefinementCommonFieldPoint (p_pt.vcomp rL) p_V s0 v hpt_match
    let cL : CategoricalPullback (rL.app ⟨op L⟩).toFunctor (p_V.app ⟨op L⟩).toFunctor :=
      ⟨(p_pt.app ⟨op L⟩).toFunctor.obj ⟨⟨iS⟩⟩, ⟨⟨jV⟩⟩, eLV⟩
    have : ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} rL p_V p_D
        (HodgeAtoms.schemeStackMap (j_D ≫ π_V)) cell_r).app ⟨op L⟩).toFunctor.IsEquivalence :=
      hEquiv_r (op L)
    let wL_obj := ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} rL p_V p_D
        (HodgeAtoms.schemeStackMap (j_D ≫ π_V)) cell_r).app ⟨op L⟩).toFunctor.objPreimage cL
    let ewL := ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} rL p_V p_D
        (HodgeAtoms.schemeStackMap (j_D ≫ π_V)) cell_r).app ⟨op L⟩).toFunctor.objObjPreimageIso cL
    let wL : L ⟶ A_D := wL_obj.down.as
    have hwL : wL ≫ (j_D ≫ π_V) = jV := by
      have h1 := hom_eq (yoneda.obj A_V) ewL.hom.snd
      change pt (yoneda.obj A_V) (((HodgeAtoms.schemeStackMap (j_D ≫ π_V)).app ⟨op L⟩).toFunctor.obj wL_obj) = jV at h1
      rw [HodgeAtoms.schemeStackMap_def] at h1
      exact h1
    obtain ⟨KL, hKL, ⟨eKL⟩⟩ := hL
    let : Field KL := hKL.toField
    let ptL : L := eKL.inv (IsLocalRing.closedPoint KL)
    refine ⟨v, hvO, wL ptL, ?_⟩
    change (wL ≫ (j_D ≫ π_V)) ptL = v
    rw [hwL]
    exact hjV ptL
  calc D.dimension
      = topologicalKrullDim A_D := (D.dimension_eq_atlas A_D p_D hpD_et hpD_surj).symm
    _ = topologicalKrullDim A_V :=
        Stacks.AlgebraicGeometry.topologicalKrullDim_eq_of_isFinite_of_isDominant (j_D ≫ π_V)
    _ = V.dimension := V.dimension_eq_atlas A_V p_V hpV_et hpV_surj

/-- Over the open subset `Ω ⊆ |V₀|` where the pulled-back normalization `π ∣_ U_s` is an
isomorphism, the inverse image of an integral closed substack `V_s ≤ V₀` (whose generic point lies
in `Ω`) agrees scheme-theoretically with its strict transform `D_s` in `a.source`: any `T`-valued
object `x : h_T ⟶ a.source` landing in `Ω` whose image in `X` lies in `V_s.W` already lies in
`D_s.W`. -/
theorem section_case_norm_open_closedSubstack_mem
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (X : StackOver B) (V₀ : IntegralClosedSubstack X)
    (a : normalizationDatum X V₀)
    (U_int : Scheme.{u})
    (q_int : StackInGroupoids.Hom (schemeStack U_int) V₀.W.toStack)
    (hq_int : IsRepresentableWith (HoldsViaSome @Etale) q_int)
    (U_tilde : Scheme.{u}) (π : U_tilde ⟶ U_int)
    (q_tilde : StackInGroupoids.Hom (schemeStack U_tilde) a.source.X)
    (hCart : IsTwoCartesian q_tilde (HodgeAtoms.schemeStackMap π) a.nu.left q_int)
    (U_s : U_int.Opens) (hIsoUs : IsIso (π ∣_ U_s))
    (u_s : U_int) (hu_s : u_s ∈ U_s)
    (V_s : IntegralClosedSubstack X) (hVs_le : V_s.W ≤ V₀.W)
    (hVs_gen : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology X.X)
      (V₀.W.pointsMap (dmFiniteTypeProperStacks.pointOfScheme V₀.W.toStack U_int q_int u_s))
      (Set.range V_s.W.pointsMap))
    (D_s : IntegralClosedSubstack a.source)
    (hDs_gen : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology a.source.X)
      (dmFiniteTypeProperStacks.pointOfScheme a.source.X U_tilde q_tilde
        ((π ⁻¹ᵁ U_s).ι (inv (π ∣_ U_s) ⟨u_s, hu_s⟩)))
      (Set.range D_s.W.pointsMap))
    {T : Scheme.{u}} (x : StackInGroupoids.Hom (schemeStack T) a.source.X)
    (hx_in : ∀ t : T, dmFiniteTypeProperStacks.pointOfScheme V₀.W.toStack T
        (x.vcomp a.nu.left) t ∈
      Set.range (dmFiniteTypeProperStacks.pointOfScheme V₀.W.toStack U_s.toScheme
        ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map U_s.ι)).vcomp q_int)))
    (hx_Vs : V_s.W.objects.prop ⟨op T⟩
      (((x.vcomp (a.nu.left.vcomp (V₀.W.inclusionOver X).left)).app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩)) :
    D_s.W.objects.prop ⟨op T⟩ ((x.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩) := by
  classical
  let : TopologicalSpace (dmFiniteTypeProperStacks.points X.X) :=
    dmFiniteTypeProperStacks.pointsTopology X.X
  let : TopologicalSpace (dmFiniteTypeProperStacks.points V₀.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology V₀.W.toStack
  let : TopologicalSpace (dmFiniteTypeProperStacks.points V_s.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology V_s.W.toStack
  let : TopologicalSpace (dmFiniteTypeProperStacks.points a.source.X) :=
    dmFiniteTypeProperStacks.pointsTopology a.source.X
  let : TopologicalSpace (dmFiniteTypeProperStacks.points D_s.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology D_s.W.toStack
  let : V₀.W.objects.IsClosedUnderMapObj := V₀.W.isClosedUnderMapObj
  let : V₀.W.objects.IsClosedUnderIsomorphisms := V₀.W.isClosedUnderIsomorphisms
  let : V_s.W.objects.IsClosedUnderMapObj := V_s.W.isClosedUnderMapObj
  let : V_s.W.objects.IsClosedUnderIsomorphisms := V_s.W.isClosedUnderIsomorphisms
  let : D_s.W.objects.IsClosedUnderMapObj := D_s.W.isClosedUnderMapObj
  let : D_s.W.objects.IsClosedUnderIsomorphisms := D_s.W.isClosedUnderIsomorphisms
  let incV₀ : StackInGroupoids.Hom V₀.W.toStack X.X := (V₀.W.inclusionOver X).left
  let incVs : StackInGroupoids.Hom V_s.W.toStack X.X := (V_s.W.inclusionOver X).left
  let nuL : StackInGroupoids.Hom a.source.X V₀.W.toStack := a.nu.left
  -- 1. Pull back `V_s.W` along `q_Us : h_{U_s} ⟶ V₀ ↪ X` to get a closed subscheme `ι_ZV : Z_V ↪ U_s`.
  let q_Us : StackInGroupoids.Hom (schemeStack U_s.toScheme) V₀.W.toStack :=
    (HodgeAtoms.Stack.ofPresheafHom (yoneda.map U_s.ι)).vcomp q_int
  have hq_Us_et : IsRepresentableWith (HoldsViaSome @Etale) q_Us :=
    isRepresentableWith_etale_ofPresheafHom_vcomp U_s.ι q_int hq_int
  let q_Us_X : StackInGroupoids.Hom (schemeStack U_s.toScheme) X.X := q_Us.vcomp incV₀
  obtain ⟨Z_V, ι_ZV, p_ZV, hιZV_ci, hCart_ZV⟩ :=
    closedSubstackInverseImageSchemeRep (X := X) V_s.W U_s.toScheme q_Us_X
  have : AlgebraicGeometry.IsClosedImmersion ι_ZV := hιZV_ci
  -- 2. Show `p_ZV : h_{Z_V} ⟶ V_s` is étale via `isTwoCartesian_of_comp_fullyFaithful`.
  let ιVsV₀ : StackInGroupoids.Hom V_s.W.toStack V₀.W.toStack :=
    V₀.W.lift incVs (fun T w => hVs_le T w.obj w.property)
  have hιVsV₀_comp : ιVsV₀.vcomp incV₀ = incVs := V₀.W.lift_comp_inclusion incVs _
  have hincV₀_ff : ∀ b : LocallyDiscrete Scheme.{u}ᵒᵖ,
      (incV₀.app b).toFunctor.Full ∧ (incV₀.app b).toFunctor.Faithful := fun b =>
    ⟨(V₀.W.objects.prop b).fullyFaithfulι.full, (V₀.W.objects.prop b).fullyFaithfulι.faithful⟩
  have hCart_ZV_V₀ : IsTwoCartesian p_ZV (HodgeAtoms.schemeStackMap ι_ZV) ιVsV₀ q_Us :=
    isTwoCartesian_of_comp_fullyFaithful p_ZV (HodgeAtoms.schemeStackMap ι_ZV) ιVsV₀ q_Us
      incV₀ hincV₀_ff incVs (@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ hιVsV₀_comp) hCart_ZV
  have hpZV_et : IsRepresentableWith (HoldsViaSome @Etale) p_ZV :=
    isRepresentableWith_fst_of_isTwoCartesian hCart_ZV_V₀ hq_Us_et
  -- 3. Show `Z_V` is reduced because `p_ZV : h_{Z_V} ⟶ V_s` is an étale chart of the integral stack `V_s`.
  have hZV_red : IsReduced Z_V :=
    etaleChart_isReduced_of_integralClosedSubstack (V_s.W.toStackOver X)
      (wholeIntegralClosedSubstack X V_s)
      (fun _ _ => by change (ClosedSubstack.top V_s.W.toStack).objects.prop _ _; rw [ClosedSubstack.top_objects_prop]; trivial)
      p_ZV hpZV_et
  -- 4. Map `Z_V` into `a.source` via `ι_ZV ≫ inv (π ∣_ U_s) ≫ (π ⁻¹ᵁ U_s).ι ≫ q_tilde`.
  let ι_ZV_tilde : Z_V ⟶ U_tilde := ι_ZV ≫ inv (π ∣_ U_s) ≫ (π ⁻¹ᵁ U_s).ι
  have hι_ZV_π : ι_ZV_tilde ≫ π = ι_ZV ≫ U_s.ι := by
    dsimp [ι_ZV_tilde]
    rw [Category.assoc, Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc]
  let q_tilde_ZV : StackInGroupoids.Hom (schemeStack Z_V) a.source.X :=
    (HodgeAtoms.Stack.ofPresheafHom (yoneda.map ι_ZV_tilde)).vcomp q_tilde
  -- Show every point of `Z_V` maps into `Set.range D_s.W.pointsMap`.
  obtain ⟨fPts, hfPts_cont, hfPts_eq⟩ := stackPoints_map_continuous nuL
  have hfPts_scheme : ∀ (S : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack S) a.source.X) (s : S),
      fPts (dmFiniteTypeProperStacks.pointOfScheme a.source.X S t s) =
        dmFiniteTypeProperStacks.pointOfScheme V₀.W.toStack S (t.vcomp nuL) s := by
    intro S t s
    let idObj : (schemeStack S).toSchPseudofunctor.obj ⟨op S⟩ := ⟨⟨𝟙 S⟩⟩
    change fPts (StackPoints.ofObj ((t.app ⟨op S⟩).toFunctor.obj idObj) s) =
      StackPoints.ofObj (((t.vcomp nuL).app ⟨op S⟩).toFunctor.obj idObj) s
    rw [StackPoints.ofObj_eq_quot_mk, StackPoints.ofObj_eq_quot_mk]
    refine (hfPts_eq ⟨Spec (S.residueField s),
      ⟨S.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      (a.source.X.toSchPseudofunctor.map (S.fromSpecResidueField s).op.toLoc).toFunctor.obj
        ((t.app ⟨op S⟩).toFunctor.obj idObj)⟩).trans ?_
    refine Quot.sound ⟨Spec (S.residueField s),
      ⟨S.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
    exact (V₀.W.toStack.toSchPseudofunctor.map (𝟙 (Spec (S.residueField s))).op.toLoc).toFunctor.mapIso
      ((Cat.Hom.toNatIso (nuL.naturality (S.fromSpecResidueField s).op.toLoc)).app
        ((t.app ⟨op S⟩).toFunctor.obj idObj))
  have hZV_in_Ds_pts : ∀ z : Z_V,
      dmFiniteTypeProperStacks.pointOfScheme a.source.X Z_V q_tilde_ZV z ∈
        Set.range D_s.W.pointsMap := by
    intro z
    obtain ⟨ιDs, hιDs_emb, hιDs_mk⟩ := D_s.W.exists_isClosedEmbedding_points
    have hιDs_eq : ιDs = D_s.W.pointsMap := funext (Quot.ind hιDs_mk)
    rw [hιDs_eq] at hιDs_emb
    let : TopologicalSpace (dmFiniteTypeProperStacks.points (schemeStack Z_V)) :=
      dmFiniteTypeProperStacks.pointsTopology (schemeStack Z_V)
    have hcont : Continuous (dmFiniteTypeProperStacks.pointOfScheme a.source.X Z_V q_tilde_ZV) := by
      obtain ⟨fq, hfq_cont, hfq_eq⟩ := stackPoints_map_continuous q_tilde_ZV
      let idZ : StackInGroupoids.Hom (schemeStack Z_V) (schemeStack Z_V) :=
        HodgeAtoms.Stack.ofPresheafHom (yoneda.map (𝟙 Z_V))
      let atlasZ : SmoothAtlas (schemeStack Z_V).toSchPseudofunctor :=
        ⟨Z_V, idZ,
          schemeMap_isRepresentableWith (P := @Smooth) (𝟙 Z_V) inferInstance,
          schemeMap_isRepresentableWith (P := @Surjective) (𝟙 Z_V) inferInstance⟩
      have heq : fq ∘ dmFiniteTypeProperStacks.pointOfScheme (schemeStack Z_V) Z_V idZ =
          dmFiniteTypeProperStacks.pointOfScheme a.source.X Z_V q_tilde_ZV := by
        funext w
        let idZObj : (schemeStack Z_V).toSchPseudofunctor.obj ⟨op Z_V⟩ := ⟨⟨𝟙 Z_V⟩⟩
        change fq (StackPoints.ofObj ((idZ.app ⟨op Z_V⟩).toFunctor.obj idZObj) w) =
          StackPoints.ofObj ((q_tilde_ZV.app ⟨op Z_V⟩).toFunctor.obj idZObj) w
        rw [StackPoints.ofObj_eq_quot_mk, StackPoints.ofObj_eq_quot_mk]
        refine (hfq_eq ⟨Spec (Z_V.residueField w),
          ⟨Z_V.residueField w, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          ((schemeStack Z_V).toSchPseudofunctor.map (Z_V.fromSpecResidueField w).op.toLoc).toFunctor.obj
            ((idZ.app ⟨op Z_V⟩).toFunctor.obj idZObj)⟩).trans ?_
        refine Quot.sound ⟨Spec (Z_V.residueField w),
          ⟨Z_V.residueField w, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
        have hid_eq : (idZ.app ⟨op Z_V⟩).toFunctor.obj idZObj = idZObj := by
          change (⟨⟨𝟙 Z_V ≫ 𝟙 Z_V⟩⟩ : (schemeStack Z_V).toSchPseudofunctor.obj ⟨op Z_V⟩) = idZObj
          rw [Category.id_comp]
        exact (a.source.X.toSchPseudofunctor.map (𝟙 (Spec (Z_V.residueField w))).op.toLoc).toFunctor.mapIso
          (((Cat.Hom.toNatIso (q_tilde_ZV.naturality (Z_V.fromSpecResidueField w).op.toLoc)).app
            ((idZ.app ⟨op Z_V⟩).toFunctor.obj idZObj)) ≪≫
            (a.source.X.toSchPseudofunctor.map (Z_V.fromSpecResidueField w).op.toLoc).toFunctor.mapIso
              ((q_tilde_ZV.app ⟨op Z_V⟩).toFunctor.mapIso (eqToIso hid_eq)))
      rw [← heq]
      exact hfq_cont.comp (points_atlas_and_space_agreement.2 atlasZ).1
    let S_cl : Set Z_V := dmFiniteTypeProperStacks.pointOfScheme a.source.X Z_V q_tilde_ZV ⁻¹'
      Set.range D_s.W.pointsMap
    have hS_cl : IsClosed S_cl := hιDs_emb.isClosed_range.preimage hcont
    suffices hz : z ∈ closure S_cl by rwa [hS_cl.closure_eq] at hz
    rw [mem_closure_iff]
    intro O hO hzO
    have hpZV_open : IsOpenMap (dmFiniteTypeProperStacks.pointOfScheme V_s.W.toStack Z_V p_ZV) := by
      have hfl : IsRepresentableWith (HoldsViaSome (fun {U₁ U₂ : Scheme.{u}} (g : U₁ ⟶ U₂) =>
          Flat g ∧ LocallyOfFinitePresentation g)) p_ZV := by
        refine ⟨hpZV_et.1, hpZV_et.2.1, fun S s => ?_⟩
        obtain ⟨Rs, πs, hπs⟩ := hpZV_et.2.2 S s
        have : Etale (yoneda.preimage (πs.a ≫ Rs.toBase)) := hπs
        exact ⟨Rs, πs, ⟨inferInstance, inferInstance⟩⟩
      exact etaleAtlas_isOpenMap p_ZV hfl
    have hImgO : IsOpen (dmFiniteTypeProperStacks.pointOfScheme V_s.W.toStack Z_V p_ZV '' O) :=
      hpZV_open O hO
    obtain ⟨η_Vs, hη_Vs⟩ : ∃ η_Vs : dmFiniteTypeProperStacks.points V_s.W.toStack,
        V_s.W.pointsMap η_Vs =
          V₀.W.pointsMap (dmFiniteTypeProperStacks.pointOfScheme V₀.W.toStack U_int q_int u_s) :=
      hVs_gen.mem
    obtain ⟨ιVs, hιVs_emb, hιVs_mk⟩ := V_s.W.exists_isClosedEmbedding_points
    have hιVs_eq : ιVs = V_s.W.pointsMap := funext (Quot.ind hιVs_mk)
    rw [hιVs_eq] at hιVs_emb
    have hη_gen_Vs : IsGenericPoint η_Vs Set.univ := by
      rw [isGenericPoint_iff_specializes]
      intro y
      simp only [Set.mem_univ, iff_true]
      have hspec : V_s.W.pointsMap η_Vs ⤳ V_s.W.pointsMap y := by
        rw [hη_Vs]
        exact hVs_gen.specializes ⟨y, rfl⟩
      exact hιVs_emb.isInducing.specializes_iff.mp hspec
    have hη_in : η_Vs ∈ dmFiniteTypeProperStacks.pointOfScheme V_s.W.toStack Z_V p_ZV '' O :=
      (hη_gen_Vs.specializes trivial).mem_open hImgO ⟨z, hzO, rfl⟩
    obtain ⟨w, hwO, hw_eq⟩ := hη_in
    refine ⟨w, hwO, ?_⟩
    let u_tilde_s : U_tilde := (π ⁻¹ᵁ U_s).ι (inv (π ∣_ U_s) ⟨u_s, hu_s⟩)
    have hfu_eq : fPts (dmFiniteTypeProperStacks.pointOfScheme a.source.X U_tilde q_tilde u_tilde_s) =
        dmFiniteTypeProperStacks.pointOfScheme V₀.W.toStack U_int q_int u_s := by
      rw [hfPts_scheme U_tilde q_tilde u_tilde_s]
      obtain ⟨cell_c⟩ := hCart.twoCell
      have h1 : dmFiniteTypeProperStacks.pointOfScheme V₀.W.toStack U_tilde
            (q_tilde.vcomp nuL) u_tilde_s =
          dmFiniteTypeProperStacks.pointOfScheme V₀.W.toStack U_tilde
            ((HodgeAtoms.schemeStackMap π).vcomp q_int) u_tilde_s := by
        let idU : (schemeStack U_tilde).toSchPseudofunctor.obj ⟨op U_tilde⟩ := ⟨⟨𝟙 U_tilde⟩⟩
        change StackPoints.ofObj (((q_tilde.vcomp nuL).app ⟨op U_tilde⟩).toFunctor.obj idU) u_tilde_s =
          StackPoints.ofObj ((((HodgeAtoms.schemeStackMap π).vcomp q_int).app ⟨op U_tilde⟩).toFunctor.obj idU) u_tilde_s
        rw [StackPoints.ofObj_eq_quot_mk, StackPoints.ofObj_eq_quot_mk]
        refine Quot.sound ⟨Spec (U_tilde.residueField u_tilde_s),
          ⟨U_tilde.residueField u_tilde_s, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
        have e1 : ((q_tilde.vcomp nuL).app ⟨op U_tilde⟩).toFunctor.obj idU ≅
            (((HodgeAtoms.schemeStackMap π).vcomp q_int).app ⟨op U_tilde⟩).toFunctor.obj idU :=
          { hom := (cell_c.hom.as.app ⟨op U_tilde⟩).toNatTrans.app idU
            inv := (cell_c.inv.as.app ⟨op U_tilde⟩).toNatTrans.app idU
            hom_inv_id := congrArg (fun m => (m.as.app ⟨op U_tilde⟩).toNatTrans.app idU) cell_c.hom_inv_id
            inv_hom_id := congrArg (fun m => (m.as.app ⟨op U_tilde⟩).toNatTrans.app idU) cell_c.inv_hom_id }
        exact (V₀.W.toStack.toSchPseudofunctor.map
            (𝟙 (Spec (U_tilde.residueField u_tilde_s))).op.toLoc).toFunctor.mapIso
          ((V₀.W.toStack.toSchPseudofunctor.map
            (U_tilde.fromSpecResidueField u_tilde_s).op.toLoc).toFunctor.mapIso e1)
      rw [h1, HodgeAtoms.schemeStackMap_def]
      change dmFiniteTypeProperStacks.pointOfScheme V₀.W.toStack U_tilde
        ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map π)).vcomp q_int) u_tilde_s = _
      rw [pointOfScheme_vcomp_ofPresheafHom]
      have hπu : π u_tilde_s = u_s := by
        change ((π ⁻¹ᵁ U_s).ι ≫ π) (inv (π ∣_ U_s) ⟨u_s, hu_s⟩) = u_s
        rw [← morphismRestrict_ι]
        change U_s.ι ((inv (π ∣_ U_s) ≫ (π ∣_ U_s)) ⟨u_s, hu_s⟩) = u_s
        rw [IsIso.inv_hom_id]; rfl
      rw [hπu]
    have hfw_eq : fPts (dmFiniteTypeProperStacks.pointOfScheme a.source.X Z_V q_tilde_ZV w) =
        dmFiniteTypeProperStacks.pointOfScheme V₀.W.toStack U_int q_int u_s := by
      rw [hfPts_scheme Z_V q_tilde_ZV w]
      obtain ⟨cell_c⟩ := hCart.twoCell
      obtain ⟨cell_ZV⟩ := hCart_ZV_V₀.twoCell
      have hstep1 : dmFiniteTypeProperStacks.pointOfScheme V₀.W.toStack Z_V
            (q_tilde_ZV.vcomp nuL) w =
          dmFiniteTypeProperStacks.pointOfScheme V₀.W.toStack Z_V
            ((HodgeAtoms.schemeStackMap ι_ZV).vcomp q_Us) w := by
        have hcomp : q_tilde_ZV.vcomp nuL =
            (HodgeAtoms.schemeStackMap ι_ZV_tilde).vcomp (q_tilde.vcomp nuL) := by
          rw [HodgeAtoms.schemeStackMap_def]
          exact strongTrans_vcomp_assoc _ _ _
        have hcomp2 : (HodgeAtoms.schemeStackMap ι_ZV_tilde).vcomp
              ((HodgeAtoms.schemeStackMap π).vcomp q_int) =
            (HodgeAtoms.schemeStackMap ι_ZV).vcomp q_Us := by
          have h1 : (HodgeAtoms.schemeStackMap ι_ZV_tilde).vcomp (HodgeAtoms.schemeStackMap π) =
              (HodgeAtoms.schemeStackMap ι_ZV).vcomp (HodgeAtoms.schemeStackMap U_s.ι) := by
            rw [← HodgeAtoms.Stack.schemeStackMap_comp_eq, ← HodgeAtoms.Stack.schemeStackMap_comp_eq,
              hι_ZV_π]
          calc (HodgeAtoms.schemeStackMap ι_ZV_tilde).vcomp ((HodgeAtoms.schemeStackMap π).vcomp q_int)
              = ((HodgeAtoms.schemeStackMap ι_ZV_tilde).vcomp (HodgeAtoms.schemeStackMap π)).vcomp q_int :=
                (strongTrans_vcomp_assoc _ _ _).symm
            _ = ((HodgeAtoms.schemeStackMap ι_ZV).vcomp (HodgeAtoms.schemeStackMap U_s.ι)).vcomp q_int :=
                congrArg (·.vcomp q_int) h1
            _ = (HodgeAtoms.schemeStackMap ι_ZV).vcomp ((HodgeAtoms.schemeStackMap U_s.ι).vcomp q_int) :=
                strongTrans_vcomp_assoc _ _ _
            _ = (HodgeAtoms.schemeStackMap ι_ZV).vcomp q_Us := by
                rw [HodgeAtoms.schemeStackMap_def]; rfl
        let e12 : @Iso _ Pseudofunctor.StrongTrans.homCategory
            (q_tilde_ZV.vcomp nuL) ((HodgeAtoms.schemeStackMap ι_ZV).vcomp q_Us) :=
          @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ hcomp ≪≫
            Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
              (HodgeAtoms.schemeStackMap ι_ZV_tilde) cell_c ≪≫
            @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ hcomp2
        let idZV : (schemeStack Z_V).toSchPseudofunctor.obj ⟨op Z_V⟩ := ⟨⟨𝟙 Z_V⟩⟩
        change StackPoints.ofObj (((q_tilde_ZV.vcomp nuL).app ⟨op Z_V⟩).toFunctor.obj idZV) w =
          StackPoints.ofObj ((((HodgeAtoms.schemeStackMap ι_ZV).vcomp q_Us).app ⟨op Z_V⟩).toFunctor.obj idZV) w
        rw [StackPoints.ofObj_eq_quot_mk, StackPoints.ofObj_eq_quot_mk]
        refine Quot.sound ⟨Spec (Z_V.residueField w),
          ⟨Z_V.residueField w, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
        exact (V₀.W.toStack.toSchPseudofunctor.map
            (𝟙 (Spec (Z_V.residueField w))).op.toLoc).toFunctor.mapIso
          ((V₀.W.toStack.toSchPseudofunctor.map (Z_V.fromSpecResidueField w).op.toLoc).toFunctor.mapIso
            { hom := (e12.hom.as.app ⟨op Z_V⟩).toNatTrans.app idZV
              inv := (e12.inv.as.app ⟨op Z_V⟩).toNatTrans.app idZV
              hom_inv_id := congrArg (fun m => (m.as.app ⟨op Z_V⟩).toNatTrans.app idZV) e12.hom_inv_id
              inv_hom_id := congrArg (fun m => (m.as.app ⟨op Z_V⟩).toNatTrans.app idZV) e12.inv_hom_id })
      have hstep2 : dmFiniteTypeProperStacks.pointOfScheme V₀.W.toStack Z_V
            ((HodgeAtoms.schemeStackMap ι_ZV).vcomp q_Us) w =
          dmFiniteTypeProperStacks.pointOfScheme V₀.W.toStack Z_V (p_ZV.vcomp ιVsV₀) w := by
        let idZV : (schemeStack Z_V).toSchPseudofunctor.obj ⟨op Z_V⟩ := ⟨⟨𝟙 Z_V⟩⟩
        change StackPoints.ofObj ((((HodgeAtoms.schemeStackMap ι_ZV).vcomp q_Us).app ⟨op Z_V⟩).toFunctor.obj idZV) w =
          StackPoints.ofObj (((p_ZV.vcomp ιVsV₀).app ⟨op Z_V⟩).toFunctor.obj idZV) w
        rw [StackPoints.ofObj_eq_quot_mk, StackPoints.ofObj_eq_quot_mk]
        refine Quot.sound ⟨Spec (Z_V.residueField w),
          ⟨Z_V.residueField w, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
        exact (V₀.W.toStack.toSchPseudofunctor.map
            (𝟙 (Spec (Z_V.residueField w))).op.toLoc).toFunctor.mapIso
          ((V₀.W.toStack.toSchPseudofunctor.map (Z_V.fromSpecResidueField w).op.toLoc).toFunctor.mapIso
            { hom := (cell_ZV.inv.as.app ⟨op Z_V⟩).toNatTrans.app idZV
              inv := (cell_ZV.hom.as.app ⟨op Z_V⟩).toNatTrans.app idZV
              hom_inv_id := congrArg (fun m => (m.as.app ⟨op Z_V⟩).toNatTrans.app idZV) cell_ZV.inv_hom_id
              inv_hom_id := congrArg (fun m => (m.as.app ⟨op Z_V⟩).toNatTrans.app idZV) cell_ZV.hom_inv_id })
      rw [hstep1, hstep2]
      obtain ⟨ιV₀, hιV₀_emb, hιV₀_mk⟩ := V₀.W.exists_isClosedEmbedding_points
      have hιV₀_eq : ιV₀ = V₀.W.pointsMap := funext (Quot.ind hιV₀_mk)
      rw [hιV₀_eq] at hιV₀_emb
      apply hιV₀_emb.injective
      have h1 : V₀.W.pointsMap (dmFiniteTypeProperStacks.pointOfScheme V₀.W.toStack Z_V
            (p_ZV.vcomp ιVsV₀) w) =
          V_s.W.pointsMap (dmFiniteTypeProperStacks.pointOfScheme V_s.W.toStack Z_V p_ZV w) := by
        have hcomp : (p_ZV.vcomp ιVsV₀).vcomp incV₀ = p_ZV.vcomp incVs :=
          (strongTrans_vcomp_assoc p_ZV ιVsV₀ incV₀).trans (congrArg (p_ZV.vcomp ·) hιVsV₀_comp)
        have hL : V₀.W.pointsMap (dmFiniteTypeProperStacks.pointOfScheme V₀.W.toStack Z_V
            (p_ZV.vcomp ιVsV₀) w) =
            dmFiniteTypeProperStacks.pointOfScheme X.X Z_V ((p_ZV.vcomp ιVsV₀).vcomp incV₀) w :=
          (congrFun (ClosedSubstack.stackPointsMap_inclusionOver X V₀.W).symm _).trans
            (stackPointsMap_pointOfScheme (p_ZV.vcomp ιVsV₀) incV₀ w)
        have hR : V_s.W.pointsMap (dmFiniteTypeProperStacks.pointOfScheme V_s.W.toStack Z_V p_ZV w) =
            dmFiniteTypeProperStacks.pointOfScheme X.X Z_V (p_ZV.vcomp incVs) w :=
          (congrFun (ClosedSubstack.stackPointsMap_inclusionOver X V_s.W).symm _).trans
            (stackPointsMap_pointOfScheme p_ZV incVs w)
        exact hL.trans ((congrArg (fun φ => dmFiniteTypeProperStacks.pointOfScheme X.X Z_V φ w) hcomp).trans hR.symm)
      rw [h1, hw_eq, hη_Vs]
    have hmem_Ω : fPts (dmFiniteTypeProperStacks.pointOfScheme a.source.X U_tilde q_tilde u_tilde_s) ∈
        Set.range (dmFiniteTypeProperStacks.pointOfScheme V₀.W.toStack U_s.toScheme q_Us) := by
      rw [hfu_eq]
      exact ⟨⟨u_s, hu_s⟩, pointOfScheme_vcomp_ofPresheafHom U_s.ι q_int ⟨u_s, hu_s⟩⟩
    have heq_pts : dmFiniteTypeProperStacks.pointOfScheme a.source.X Z_V q_tilde_ZV w =
        dmFiniteTypeProperStacks.pointOfScheme a.source.X U_tilde q_tilde u_tilde_s :=
      section_case_norm_open_points_inj X V₀ a U_int q_int hq_int U_tilde π q_tilde hCart
        U_s hIsoUs fPts hfPts_scheme (hfw_eq.trans hfu_eq.symm) hmem_Ω
    change dmFiniteTypeProperStacks.pointOfScheme a.source.X Z_V q_tilde_ZV w ∈
      Set.range D_s.W.pointsMap
    rw [heq_pts]
    exact hDs_gen.mem
  -- 5. Since `Z_V` is reduced, `q_tilde_ZV` sends every object of `schemeStack Z_V` into `D_s.W`.
  have hZV_in_Ds : ∀ (S : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (g : (schemeStack Z_V).toSchPseudofunctor.obj S),
      D_s.W.objects.prop S ((q_tilde_ZV.app S).toFunctor.obj g) := by
    refine ClosedSubstack.map_mem_of_isReduced_of_fieldPoints q_tilde_ZV D_s.W ?_
    intro S hS g
    obtain ⟨K0, hK0, ⟨eK0⟩⟩ := id hS
    let : Field K0 := hK0.toField
    let ptS : S := eK0.inv (IsLocalRing.closedPoint K0)
    let g_hom : S ⟶ Z_V := g.down.as
    have hmem : dmFiniteTypeProperStacks.pointOfScheme a.source.X Z_V q_tilde_ZV (g_hom ptS) ∈
        Set.range D_s.W.pointsMap := hZV_in_Ds_pts (g_hom ptS)
    obtain ⟨qD, hqD⟩ := hmem
    induction qD using Quot.ind with
    | mk aD =>
      have hpt_S : (show dmFiniteTypeProperStacks.points a.source.X from
          Quot.mk _ ⟨S, hS, (q_tilde_ZV.app ⟨op S⟩).toFunctor.obj g⟩) =
          dmFiniteTypeProperStacks.pointOfScheme a.source.X Z_V q_tilde_ZV (g_hom ptS) := by
        have hpre := StackPoints.ofScheme_precomp q_tilde_ZV g_hom ptS
        change _ = StackPoints.ofScheme q_tilde_ZV (g_hom ptS)
        rw [← hpre]
        let idS : (schemeStack S).toSchPseudofunctor.obj ⟨op S⟩ := ⟨⟨𝟙 S⟩⟩
        change _ = StackPoints.ofObj
          ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map g_hom)).vcomp q_tilde_ZV).app ⟨op S⟩).toFunctor.obj idS) ptS
        rw [StackPoints.ofObj_eq_quot_mk]
        refine Quot.sound ⟨Spec (S.residueField ptS),
          ⟨S.residueField ptS, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          S.fromSpecResidueField ptS, 𝟙 _, ⟨?_⟩⟩
        have h1 : (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map g_hom)).vcomp q_tilde_ZV).app
            ⟨op S⟩).toFunctor.obj idS = (q_tilde_ZV.app ⟨op S⟩).toFunctor.obj g := by
          change (q_tilde_ZV.app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S ≫ g_hom⟩⟩ = _
          rw [Category.id_comp]; rfl
        exact ((a.source.X.toSchPseudofunctor.map (S.fromSpecResidueField ptS).op.toLoc).toFunctor.mapIso
            (eqToIso h1.symm)) ≪≫
          ((Cat.Hom.toNatIso (a.source.X.toSchPseudofunctor.mapId
            ⟨op (Spec (S.residueField ptS))⟩)).app _).symm
      exact ClosedSubstack.mem_of_points_eq D_s.W
        ⟨S, hS, (q_tilde_ZV.app ⟨op S⟩).toFunctor.obj g⟩
        ⟨aD.S, aD.isSpecOfField, aD.x.obj⟩
        (hpt_S.trans hqD.symm) aD.x.property
  -- 6. Pull back `q_Us` along `y := x ≫ a.nu` to get an étale surjective cover `g_T : T_s ⟶ T`,
  -- lift `T_s ⟶ U_s` to `Z_V`, and descend `D_s.W` along `g_T`.
  let y : StackInGroupoids.Hom (schemeStack T) V₀.W.toStack := x.vcomp nuL
  obtain ⟨R_s, chart_s, hchart_et⟩ := hq_Us_et.2.2 T y
  let T_s : Scheme.{u} := chart_s.U
  let g_T : T_s ⟶ T := yoneda.preimage (chart_s.a ≫ R_s.toBase)
  have : Etale g_T := hchart_et
  have hgT_eq : yoneda.map g_T = chart_s.a ≫ R_s.toBase := yoneda.map_preimage _
  have : Surjective g_T := by
    refine ⟨fun t => ?_⟩
    obtain ⟨u, hu⟩ := hx_in t
    obtain ⟨L, hL, iU, jT, -, hjT, ⟨eLU⟩⟩ :=
      pointedEtaleChartRefinementCommonFieldPoint q_Us y u t hu
    obtain ⟨K, hK, ⟨eK⟩⟩ := hL
    let : Field K := hK.toField
    let ptL : L := eK.inv (IsLocalRing.closedPoint K)
    let cL : CategoricalPullback (q_Us.app ⟨op L⟩).toFunctor (y.app ⟨op L⟩).toFunctor :=
      ⟨⟨⟨iU⟩⟩, ⟨⟨jT⟩⟩, eLU⟩
    have : (R_s.equiv (op L)).IsEquivalence := R_s.isEquivalence (op L)
    let zL := (R_s.equiv (op L)).objPreimage cL
    let ezL := (R_s.equiv (op L)).objObjPreimageIso cL
    have hzL_base : R_s.toBase.app (op L) (pt R_s.space zL) = jT :=
      hom_eq (yoneda.obj T) ezL.hom.snd
    let hsurj_a : MorphismProperty.presheaf (@AlgebraicGeometry.Surjective) chart_s.a :=
      chart_s.isEtaleAtlas.2
    let fzL : yoneda.obj L ⟶ R_s.space := yonedaEquiv.symm (pt R_s.space zL)
    obtain ⟨w, hw⟩ := (hsurj_a.property_snd fzL).surj ptL
    refine ⟨(hsurj_a.rep.fst' fzL) w, ?_⟩
    have hfac : yoneda.map (hsurj_a.rep.fst' fzL) ≫ chart_s.a =
        yoneda.map (hsurj_a.rep.snd fzL) ≫ fzL := by
      rw [hsurj_a.rep.map_fst', hsurj_a.rep.w]
    have hcomp_gT : hsurj_a.rep.fst' fzL ≫ g_T = hsurj_a.rep.snd fzL ≫ jT := by
      apply yoneda.map_injective
      rw [Functor.map_comp, hgT_eq, ← Category.assoc, hfac, Category.assoc]
      ext S m
      change R_s.toBase.app S (R_s.space.map (m ≫ hsurj_a.rep.snd fzL).op (pt R_s.space zL)) =
        m ≫ hsurj_a.rep.snd fzL ≫ jT
      have hnat := congrArg (fun η => η (pt R_s.space zL))
        (R_s.toBase.naturality (m ≫ hsurj_a.rep.snd fzL).op)
      change R_s.toBase.app S (R_s.space.map (m ≫ hsurj_a.rep.snd fzL).op (pt R_s.space zL)) =
        (m ≫ hsurj_a.rep.snd fzL) ≫ R_s.toBase.app (op L) (pt R_s.space zL) at hnat
      rw [hnat, hzL_base, Category.assoc]
    have h1 : g_T ((hsurj_a.rep.fst' fzL) w) = (hsurj_a.rep.fst' fzL ≫ g_T) w := rfl
    rw [h1, hcomp_gT]
    change jT ((hsurj_a.rep.snd fzL) w) = t
    rw [hw]
    exact hjT ptL
  let c0 := (R_s.equiv (op T_s)).obj ⟨⟨chart_s.a.app (op T_s) (𝟙 T_s)⟩⟩
  let f_s : T_s ⟶ U_s.toScheme := pt (yoneda.obj U_s.toScheme) c0.fst
  have hc0_snd : pt (yoneda.obj T) c0.snd = g_T := by
    change R_s.toBase.app (op T_s) (chart_s.a.app (op T_s) (𝟙 T_s)) = g_T
    have h1 := congrArg (fun η => η.app (op T_s) (𝟙 T_s)) hgT_eq.symm
    simpa using h1
  -- Show `f_s` lifts to `f_Z : T_s ⟶ Z_V` because `q_Us(f_s) ≅ y(g_T)` lies in `V_s.W`.
  have hfs_in_Vs : V_s.W.objects.prop ⟨op T_s⟩
      ((q_Us_X.app ⟨op T_s⟩).toFunctor.obj ⟨⟨f_s⟩⟩) := by
    have he1 : (q_Us_X.app ⟨op T_s⟩).toFunctor.obj ⟨⟨f_s⟩⟩ ≅
        ((y.vcomp incV₀).app ⟨op T_s⟩).toFunctor.obj ⟨⟨g_T⟩⟩ :=
      (incV₀.app ⟨op T_s⟩).toFunctor.mapIso
        (c0.iso ≪≫ eqToIso (congrArg (y.app ⟨op T_s⟩).toFunctor.obj
          (congrArg (fun g => (⟨⟨g⟩⟩ : (schemeStack T).toSchPseudofunctor.obj ⟨op T_s⟩)) hc0_snd)))
    have he2 : ((y.vcomp incV₀).app ⟨op T_s⟩).toFunctor.obj ⟨⟨g_T⟩⟩ ≅
        (X.X.toSchPseudofunctor.map g_T.op.toLoc).toFunctor.obj
          (((x.vcomp (nuL.vcomp incV₀)).app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩) := by
      have h1 : (show (schemeStack T).toSchPseudofunctor.obj ⟨op T_s⟩ from ⟨⟨g_T⟩⟩) =
          ((schemeStack T).toSchPseudofunctor.map g_T.op.toLoc).toFunctor.obj ⟨⟨𝟙 T⟩⟩ := by
        change (⟨⟨g_T⟩⟩ : ULift.{u + 1} (Discrete (T_s ⟶ T))) = ⟨⟨g_T ≫ 𝟙 T⟩⟩
        rw [Category.comp_id]
      exact eqToIso (congrArg ((y.vcomp incV₀).app ⟨op T_s⟩).toFunctor.obj h1) ≪≫
        (Cat.Hom.toNatIso ((y.vcomp incV₀).naturality g_T.op.toLoc)).app ⟨⟨𝟙 T⟩⟩ ≪≫
        eqToIso (congrArg (fun φ : StackInGroupoids.Hom (schemeStack T) X.X =>
          (X.X.toSchPseudofunctor.map g_T.op.toLoc).toFunctor.obj ((φ.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩))
          (strongTrans_vcomp_assoc x nuL incV₀))
    have hmem_res : V_s.W.objects.prop ⟨op T_s⟩
        ((X.X.toSchPseudofunctor.map g_T.op.toLoc).toFunctor.obj
          (((x.vcomp (nuL.vcomp incV₀)).app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩)) :=
      V_s.W.isClosedUnderMapObj.map_obj hx_Vs g_T.op.toLoc
    have := V_s.W.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms ⟨op T_s⟩
    exact (V_s.W.objects.prop ⟨op T_s⟩).prop_of_iso (he1 ≪≫ he2).symm hmem_res
  obtain ⟨cell_ZV, hEquiv_ZV⟩ := hCart_ZV.exists_lift_isEquivalence
  let cZV : CategoricalPullback (incVs.app ⟨op T_s⟩).toFunctor (q_Us_X.app ⟨op T_s⟩).toFunctor :=
    ⟨⟨(q_Us_X.app ⟨op T_s⟩).toFunctor.obj ⟨⟨f_s⟩⟩, hfs_in_Vs⟩, ⟨⟨f_s⟩⟩, Iso.refl _⟩
  have : ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} incVs q_Us_X p_ZV
      (HodgeAtoms.schemeStackMap ι_ZV) cell_ZV).app ⟨op T_s⟩).toFunctor.IsEquivalence :=
    hEquiv_ZV (op T_s)
  let fZ_obj := ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} incVs q_Us_X p_ZV
      (HodgeAtoms.schemeStackMap ι_ZV) cell_ZV).app ⟨op T_s⟩).toFunctor.objPreimage cZV
  let efZ := ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} incVs q_Us_X p_ZV
      (HodgeAtoms.schemeStackMap ι_ZV) cell_ZV).app ⟨op T_s⟩).toFunctor.objObjPreimageIso cZV
  let f_Z : T_s ⟶ Z_V := fZ_obj.down.as
  have hfZ_fac : f_Z ≫ ι_ZV = f_s := by
    have h1 := hom_eq (yoneda.obj U_s.toScheme) efZ.hom.snd
    change pt (yoneda.obj U_s.toScheme)
        (((HodgeAtoms.schemeStackMap ι_ZV).app ⟨op T_s⟩).toFunctor.obj fZ_obj) = f_s at h1
    rw [HodgeAtoms.schemeStackMap_def] at h1
    exact h1
  -- Compare `(q_tilde_ZV)(f_Z)` with `(x)(g_T)` in `a.source(T_s)` via `section_case_norm_open_unique_lift`.
  let y_Ts : StackInGroupoids.Hom (schemeStack T_s) V₀.W.toStack :=
    (HodgeAtoms.Stack.ofPresheafHom (yoneda.map g_T)).vcomp y
  have hyTs_in : ∀ t : T_s, dmFiniteTypeProperStacks.pointOfScheme V₀.W.toStack T_s y_Ts t ∈
      Set.range (dmFiniteTypeProperStacks.pointOfScheme V₀.W.toStack U_s.toScheme q_Us) := by
    intro t
    rw [pointOfScheme_vcomp_ofPresheafHom]
    exact hx_in (g_T t)
  let obj1 : a.source.X.toSchPseudofunctor.obj ⟨op T_s⟩ :=
    (q_tilde_ZV.app ⟨op T_s⟩).toFunctor.obj ⟨⟨f_Z⟩⟩
  let obj2 : a.source.X.toSchPseudofunctor.obj ⟨op T_s⟩ :=
    (x.app ⟨op T_s⟩).toFunctor.obj ⟨⟨g_T⟩⟩
  have he2_yTs : (nuL.app ⟨op T_s⟩).toFunctor.obj obj2 ≅
      (y_Ts.app ⟨op T_s⟩).toFunctor.obj ⟨⟨𝟙 T_s⟩⟩ :=
    eqToIso (by
      change (y.app ⟨op T_s⟩).toFunctor.obj ⟨⟨g_T⟩⟩ = (y.app ⟨op T_s⟩).toFunctor.obj ⟨⟨𝟙 T_s ≫ g_T⟩⟩
      rw [Category.id_comp])
  obtain ⟨cell_c⟩ := hCart.twoCell
  have hβ_12 : (nuL.app ⟨op T_s⟩).toFunctor.obj obj1 ≅
      (nuL.app ⟨op T_s⟩).toFunctor.obj obj2 := by
    have h1 : (nuL.app ⟨op T_s⟩).toFunctor.obj obj1 ≅
        (q_int.app ⟨op T_s⟩).toFunctor.obj ⟨⟨(f_Z ≫ ι_ZV_tilde) ≫ π⟩⟩ :=
      TauCeti.Stack.twoFiberProduct.liftIso.{u + 1, u} nuL q_int q_tilde
        (HodgeAtoms.schemeStackMap π) cell_c ⟨op T_s⟩ ⟨⟨f_Z ≫ ι_ZV_tilde⟩⟩
    have h2 : (f_Z ≫ ι_ZV_tilde) ≫ π = f_s ≫ U_s.ι := by
      rw [Category.assoc, hι_ZV_π, ← Category.assoc, hfZ_fac]
    exact h1 ≪≫ eqToIso (congrArg (fun g => (q_int.app ⟨op T_s⟩).toFunctor.obj ⟨⟨g⟩⟩) h2) ≪≫
      c0.iso ≪≫ eqToIso (congrArg (y.app ⟨op T_s⟩).toFunctor.obj
        (congrArg (fun g => (⟨⟨g⟩⟩ : (schemeStack T).toSchPseudofunctor.obj ⟨op T_s⟩)) hc0_snd))
  obtain ⟨α12, -, -⟩ := (section_case_norm_open_unique_lift X V₀ a U_int q_int hq_int U_tilde π q_tilde
    hCart U_s hIsoUs y_Ts hyTs_in).2 obj1 obj2 he2_yTs hβ_12
  have hobj2_Ds : D_s.W.objects.prop ⟨op T_s⟩ obj2 := by
    have := D_s.W.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms ⟨op T_s⟩
    exact (D_s.W.objects.prop ⟨op T_s⟩).prop_of_iso α12 (hZV_in_Ds ⟨op T_s⟩ ⟨⟨f_Z⟩⟩)
  -- Descend `D_s.W.objects.prop` from `T_s` to `T` along the étale surjective (hence fppf) cover `g_T`.
  have hS_cov : Sieve.generate (Presieve.singleton g_T) ∈ Scheme.fppfTopology T :=
    Precoverage.generate_mem_toGrothendieck (Scheme.Hom.singleton_mem_fppfPrecoverage g_T)
  let _ := a.source.X.isStack
  have hloc := (HodgeAtoms.SmoothArtin.fullsubcategory_isStack_iff Scheme.fppfTopology
    (fun S => a.source.X.isGroupoid S.unop) D_s.W.objects).mp D_s.W.isStack
  have h_at_Ts : D_s.W.objects.prop ⟨op T_s⟩
      ((a.source.X.toSchPseudofunctor.map g_T.op.toLoc).toFunctor.obj
        ((x.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩)) := by
    have e_nat : obj2 ≅ (a.source.X.toSchPseudofunctor.map g_T.op.toLoc).toFunctor.obj
        ((x.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩) := by
      have h1 : (show (schemeStack T).toSchPseudofunctor.obj ⟨op T_s⟩ from ⟨⟨g_T⟩⟩) =
          ((schemeStack T).toSchPseudofunctor.map g_T.op.toLoc).toFunctor.obj ⟨⟨𝟙 T⟩⟩ := by
        change (⟨⟨g_T⟩⟩ : ULift.{u + 1} (Discrete (T_s ⟶ T))) = ⟨⟨g_T ≫ 𝟙 T⟩⟩
        rw [Category.comp_id]
      exact eqToIso (congrArg (x.app ⟨op T_s⟩).toFunctor.obj h1) ≪≫
        (Cat.Hom.toNatIso (x.naturality g_T.op.toLoc)).app ⟨⟨𝟙 T⟩⟩
    have := D_s.W.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms ⟨op T_s⟩
    exact (D_s.W.objects.prop ⟨op T_s⟩).prop_of_iso e_nat hobj2_Ds
  refine hloc ((x.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩) (Sieve.generate (Presieve.singleton g_T)) hS_cov ?_
  intro T' k hk
  rcases hk with ⟨Z, l, m, hm, rfl⟩
  cases hm
  have ecomp : (a.source.X.toSchPseudofunctor.map (l ≫ g_T).op.toLoc).toFunctor.obj
        ((x.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩) ≅
      (a.source.X.toSchPseudofunctor.map l.op.toLoc).toFunctor.obj
        ((a.source.X.toSchPseudofunctor.map g_T.op.toLoc).toFunctor.obj
          ((x.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩)) :=
    (Cat.Hom.toNatIso (a.source.X.toSchPseudofunctor.mapComp g_T.op.toLoc l.op.toLoc)).app _
  have := D_s.W.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms ⟨op T'⟩
  exact (D_s.W.objects.prop ⟨op T'⟩).prop_of_iso ecomp.symm
    (D_s.W.isClosedUnderMapObj.map_obj h_at_Ts l.op.toLoc)

end HodgeAtoms.Stack
