module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order_public.genericStabilizerOrder
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.coarse_moduli_space_dm_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import TauCeti.AlgebraicGeometry.Scheme.Normal

import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.«def».chow.stack_points.api
import HodgeAtoms.Nodes.«def».chow.stack_points.api.api
import HodgeAtoms.Nodes.«def».chow.stack_points.eqvGen_rel_iff
import HodgeAtoms.Nodes.«def».chow.stack_points.rel_trans
import HodgeAtoms.Nodes.«def».chow.stack_points.representative.api
import HodgeAtoms.Nodes.«def».chow.stack_points_topology.api
import HodgeAtoms.Nodes.«def».stack_layer.nonempty_modification_of_eq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_modification_ofAlgSpace
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.open_substack_of_open
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_injective
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.lift_comp_inclusion
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.points_map_of_scheme
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.atlas_common_refinement
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_section_cancellation_public.isRepresentableEtale_of_presheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.cycle_basis_t0
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.generic_chart_coarse_factorisation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.generic_chart_fibre_local_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_chart_closure_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.space_rep_baseChange_schemeStackMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.coarse_local_identity.degree_stabilizer.chart_residue_field_tensor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.coarse_local_identity.degree_stabilizer.fiber_stabilizer_rank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.coarse_local_identity.degree_stabilizer.two_cartesian_mod_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_map_of_scheme_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_of_scheme_eq_of_modification
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.Localization.Defs
import Mathlib.RingTheory.TensorProduct.Maps
import StacksFrontier.AlgebraicGeometry.Chow.Vocabulary
import StacksFrontier.AlgebraicGeometry.Descent.SchemeProperty.Reduced
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.GenericFibre.GenericFibreResidueFieldCriterion
import StacksFrontier.AlgebraicGeometry.Pullback.StalkFromSpecStalk
import StacksFrontier.AlgebraicGeometry.Smooth.TildeTransport
import StacksFrontier.AlgebraicGeometry.Spaces.ReducedClosedSubspace
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank
import TauCeti.AlgebraicGeometry.Scheme.LocalSpectrum
import TauCeti.AlgebraicGeometry.Stack.Yoneda
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans TensorProduct

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

private lemma schemeStack_map_eqToHom {T : Scheme.{u}} {W : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom (schemeStack T) W) {b : Scheme.{u}ᵒᵖ}
    {x y : ULift.{u + 1} (Discrete (b.unop ⟶ T))} (h : x = y) :
    (f.app ⟨b⟩).toFunctor.map (eqToHom h) =
      eqToHom (congrArg (f.app ⟨b⟩).toFunctor.obj h) := by
  subst h; exact CategoryTheory.Functor.map_id _ _

private lemma map_comp_self_id {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) {x y : C} {w : D} (a : x ⟶ y) (b : y ⟶ x) (g : F.obj x ⟶ w)
    (hab : a ≫ b = 𝟙 x) :
    F.map a ≫ F.map b ≫ g = g := by
  rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, hab, CategoryTheory.Functor.map_id,
    Category.id_comp]

private lemma map_eqToHom_self_comp {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) {x : C} {z : D} (h : x = x) (g : F.obj x ⟶ z) :
    F.map (eqToHom h) ≫ g = g := by
  simp only [eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp]

private lemma map_eqToHom_comm_eqToIso_trans {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) {x y : C} {a b c : D} (h1 : x = y) (h2 : F.obj y = a) (h3 : F.obj x = a)
    (yi : a ≅ c) (xi : a ≅ b) (k : b ⟶ c) (hw : yi.hom = xi.hom ≫ k) :
    F.map (eqToHom h1) ≫ (eqToIso h2 ≪≫ yi).hom = (eqToIso h3 ≪≫ xi).hom ≫ k := by
  subst h1
  simp only [eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp, Iso.trans_hom,
    Category.assoc, hw]

private lemma map_eqToHom_cancel_eqToIso_id {C C' D : Type*} [Category C] [Category C'] [Category D]
    (F : C ⥤ D) (G : C' ⥤ D) {x y : C} {s : C'} (h1 : x = y) (h2 : F.obj y = F.obj x)
    (e : F.obj x ≅ G.obj s) :
    F.map (eqToHom h1) ≫ (eqToIso h2 ≪≫ e).hom = e.hom ≫ G.map (𝟙 s) := by
  subst h1
  simp only [eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id,
    Iso.trans_hom, eqToIso_refl, Iso.refl_hom]

private lemma map_eqToHom_eq_eqToIso_id {C C' D : Type*} [Category C] [Category C'] [Category D]
    (F : C ⥤ D) (G : C' ⥤ D) {x y : C} {s : C'} (h1 : x = y) (h2 : F.obj x = F.obj y)
    (e : F.obj y ≅ G.obj s) :
    F.map (eqToHom h1) ≫ e.hom = (eqToIso h2 ≪≫ e).hom ≫ G.map (𝟙 s) := by
  subst h1
  simp only [eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id,
    Iso.trans_hom, eqToIso_refl, Iso.refl_hom]

private lemma map_eqToHom_self_symm_mapIso {C C' D E : Type*}
    [Category C] [Category C'] [Category D] [Category E]
    (F : C ⥤ E) (I : D ⥤ E) (G : C' ⥤ D) {x : C} {a : D} {s₁ s₂ : C'}
    (h1 : x = x) (h2 : I.obj a = F.obj x) (yi : a ≅ G.obj s₂) (xi : a ≅ G.obj s₁)
    (k : s₁ ⟶ s₂) (hw : yi.hom = xi.hom ≫ G.map k) :
    F.map (eqToHom h1) ≫ ((eqToIso h2).symm ≪≫ I.mapIso yi).hom =
      ((eqToIso h2).symm ≪≫ I.mapIso xi).hom ≫ I.map (G.map k) := by
  simp only [eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp, Iso.trans_hom,
    Functor.mapIso_hom, Category.assoc, ← CategoryTheory.Functor.map_comp, hw]

private lemma linv_map_w {C D E : Type*} [Category C] [Category D] [Category E]
    (F : C ⥤ D) (I : D ⥤ E) (hff : I.FullyFaithful)
    {x y : C} {a b d₁ : E} {c d₂ : D}
    (h1 : x = y) (h2 : I.obj (F.obj y) = a) (h3 : a = b)
    (h4 : I.obj (F.obj x) = d₁) (h5 : d₁ = b)
    (yi : b ≅ I.obj d₂) (xi : b ≅ I.obj c) (k : c ⟶ d₂) (hw : yi.hom = xi.hom ≫ I.map k) :
    I.map (F.map (eqToHom h1) ≫ (hff.preimageIso (eqToIso h2 ≪≫ eqToIso h3 ≪≫ yi)).hom) =
      I.map (hff.preimageIso (eqToIso h4 ≪≫ eqToIso h5 ≪≫ xi)).hom ≫ I.map k := by
  subst h1
  simp only [eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp,
    Functor.FullyFaithful.preimageIso_hom, Functor.FullyFaithful.map_preimage,
    Iso.trans_hom, eqToIso.hom, Category.assoc, hw]
  simp only [← Category.assoc, eqToHom_trans]

private lemma lequiv_unit_hom_w {C C' D E : Type*} [Category C] [Category C'] [Category D] [Category E]
    (F : C ⥤ D) (I : D ⥤ E) (G : C' ⥤ D) (hff : I.FullyFaithful)
    {x y : C} {a b : E} {s : C'}
    (h1 : x = y) (h2 : I.obj (F.obj y) = a) (h3 : a = b) (h4 : I.obj (F.obj x) = b)
    (e : F.obj x ≅ G.obj s) :
    I.map (F.map (eqToHom h1) ≫
        (hff.preimageIso (eqToIso h2 ≪≫ eqToIso h3 ≪≫ (eqToIso h4).symm ≪≫ I.mapIso e)).hom) =
      I.map (e.hom ≫ G.map (𝟙 s)) := by
  subst h1; subst h2; subst h3
  simp only [eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id,
    Functor.FullyFaithful.preimageIso_hom, Functor.FullyFaithful.map_preimage,
    Iso.trans_hom, Iso.symm_hom, eqToIso_refl, Iso.refl_hom, Iso.refl_inv, Functor.mapIso_hom]

private lemma lequiv_unit_inv_w {C C' D E : Type*} [Category C] [Category C'] [Category D] [Category E]
    (F : C ⥤ D) (I : D ⥤ E) (G : C' ⥤ D) (hff : I.FullyFaithful)
    {x y : C} {a b : E} {s : C'}
    (h1 : x = y) (h2 : I.obj (F.obj x) = a) (h3 : a = b) (h4 : I.obj (F.obj y) = b)
    (e : F.obj y ≅ G.obj s) :
    I.map (F.map (eqToHom h1) ≫ e.hom) =
      I.map ((hff.preimageIso (eqToIso h2 ≪≫ eqToIso h3 ≪≫ (eqToIso h4).symm ≪≫ I.mapIso e)).hom ≫
        G.map (𝟙 s)) := by
  subst h1; subst h2; subst h3
  simp only [eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id,
    Functor.FullyFaithful.preimageIso_hom, Functor.FullyFaithful.map_preimage,
    Iso.trans_hom, Iso.symm_hom, eqToIso_refl, Iso.refl_hom, Iso.refl_inv, Functor.mapIso_hom]

private lemma lequiv_counit_hom_w {C C' D E : Type*} [Category C] [Category C'] [Category D] [Category E]
    (B : C ⥤ E) (I : D ⥤ E) (G : C' ⥤ D) (hff : I.FullyFaithful)
    {x y : C} {a : D} {s : C'}
    (h1 : x = y) (h2 : I.obj a = B.obj x) (h3 : B.obj x = B.obj y)
    (e : B.obj y ≅ I.obj (G.obj s)) :
    B.map (eqToHom h1) ≫ e.hom =
      ((eqToIso h2).symm ≪≫ I.mapIso (hff.preimageIso (eqToIso h2 ≪≫ eqToIso h3 ≪≫ e))).hom ≫
        (G ⋙ I).map (𝟙 s) := by
  subst h1
  simp only [eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp,
    Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.FullyFaithful.preimageIso_hom,
    Functor.FullyFaithful.map_preimage, eqToIso.hom, eqToIso.inv, Category.assoc]
  simp only [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
  exact (Category.comp_id e.hom).symm

private lemma lequiv_counit_inv_w {C C' D E : Type*} [Category C] [Category C'] [Category D] [Category E]
    (B : C ⥤ E) (I : D ⥤ E) (G : C' ⥤ D) (hff : I.FullyFaithful)
    {x y : C} {a : D} {s : C'}
    (h1 : x = y) (h2 : I.obj a = B.obj y) (h3 : B.obj y = B.obj x)
    (e : B.obj x ≅ I.obj (G.obj s)) :
    B.map (eqToHom h1) ≫
        ((eqToIso h2).symm ≪≫ I.mapIso (hff.preimageIso (eqToIso h2 ≪≫ eqToIso h3 ≪≫ e))).hom =
      e.hom ≫ (G ⋙ I).map (𝟙 s) := by
  subst h1
  simp only [eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp,
    Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.FullyFaithful.preimageIso_hom,
    Functor.FullyFaithful.map_preimage, eqToIso.hom, eqToIso.inv]
  simp only [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
  exact (Category.comp_id e.hom).symm

private lemma hjnat_w_aux {E : Type*} [Category E] {a b c d : E}
    (m : a ⟶ b) (n1 : b ⟶ c) (n2 : c ⟶ d) (bnat : a ⟶ c) (id_d : d ⟶ d)
    (hid : id_d = 𝟙 d) (hNat : m ≫ n1 = bnat) :
    m ≫ (n1 ≫ n2) = (bnat ≫ n2) ≫ id_d := by
  rw [hid, Category.comp_id, ← Category.assoc, hNat]

private lemma hlnat_hom_w {E₁ E₂ : Type*} [Category E₁] [Category E₂] (M : E₁ ⥤ E₂)
    {a b c f : E₂} {d e g : E₁}
    (m : a ⟶ b) (e2 : c ≅ b) (e1 : d ≅ g)
    (isoL_E : c ⟶ f) (n1 : c ⟶ M.obj d) (n2 : d ⟶ e) (n3 : M.obj e ⟶ f)
    (hL : isoL_E = n1 ≫ M.map n2 ≫ n3)
    (isoR_E : a ⟶ f) (bnat : a ⟶ M.obj g)
    (hR : isoR_E = bnat ≫ M.map (e1.inv ≫ n2) ≫ n3)
    (id_g : f ⟶ f) (hid : id_g = 𝟙 f)
    (hEqNat : m ≫ e2.inv ≫ n1 ≫ M.map e1.hom = bnat) :
    m ≫ (e2.inv ≫ isoL_E) = isoR_E ≫ id_g := by
  rw [hL, hR, hid, Category.comp_id, CategoryTheory.Functor.map_comp]
  have h1 : (m ≫ e2.inv ≫ n1 ≫ M.map e1.hom) ≫ M.map e1.inv ≫ M.map n2 ≫ n3 =
      bnat ≫ M.map e1.inv ≫ M.map n2 ≫ n3 := congrArg (· ≫ _) hEqNat
  have he1 : M.map e1.hom ≫ M.map e1.inv = 𝟙 (M.obj d) := by
    rw [← CategoryTheory.Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
  simp only [Category.assoc] at h1 ⊢
  rw [← Category.assoc (M.map e1.hom) (M.map e1.inv), he1, Category.id_comp] at h1
  exact h1

private lemma hlnat_inv_w {E₁ E₂ : Type*} [Category E₁] [Category E₂] (M : E₁ ⥤ E₂)
    {a b c f : E₂} {d e g : E₁}
    (m : a ⟶ b) (e2 : c ≅ a) (e1 : d ≅ g)
    (isoL_E : c ⟶ f) (n1 : c ⟶ M.obj d) (n2 : d ⟶ e) (n3 : M.obj e ⟶ f)
    (hL : isoL_E = n1 ≫ M.map n2 ≫ n3)
    (isoR_E : b ⟶ f) (bnat : b ⟶ M.obj g)
    (hR : isoR_E = bnat ≫ M.map (e1.inv ≫ n2) ≫ n3)
    (id_g : f ⟶ f) (hid : id_g = 𝟙 f)
    (hEqNat : m ≫ bnat = e2.inv ≫ n1 ≫ M.map e1.hom) :
    m ≫ isoR_E = (e2.inv ≫ isoL_E) ≫ id_g := by
  rw [hL, hR, hid, Category.comp_id, CategoryTheory.Functor.map_comp]
  have h1 : (m ≫ bnat) ≫ M.map e1.inv ≫ M.map n2 ≫ n3 =
      (e2.inv ≫ n1 ≫ M.map e1.hom) ≫ M.map e1.inv ≫ M.map n2 ≫ n3 := congrArg (· ≫ _) hEqNat
  have he1 : M.map e1.hom ≫ M.map e1.inv = 𝟙 (M.obj d) := by
    rw [← CategoryTheory.Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
  simp only [Category.assoc] at h1 ⊢
  rw [← Category.assoc (M.map e1.hom) (M.map e1.inv), he1, Category.id_comp] at h1
  exact h1

private lemma strongTrans_naturality_eq {F G : SchPseudofunctor.{u}} {η θ : F ⟶ G}
    (h : η = θ) {Z Z' : Scheme.{u}ᵒᵖ} (w : Z ⟶ Z') (x : F.obj ⟨Z⟩) :
    (eqToIso (congrArg (fun k : F ⟶ G =>
        (k.app ⟨Z'⟩).toFunctor.obj ((F.map w.toLoc).toFunctor.obj x)) h)).inv ≫
      (η.naturality w.toLoc).hom.toNatTrans.app x ≫
      (G.map w.toLoc).toFunctor.map
        (eqToIso (congrArg (fun k : F ⟶ G => (k.app ⟨Z⟩).toFunctor.obj x) h)).hom =
    (θ.naturality w.toLoc).hom.toNatTrans.app x := by
  subst h
  simp only [eqToIso_refl, Iso.refl_inv, Iso.refl_hom, CategoryTheory.Functor.map_id,
    Category.id_comp]
  exact Category.comp_id _

private lemma fromSpecStalk_genericPoint_isoSpec (V : Scheme.{u})
    [AlgebraicGeometry.IsIntegral V] [IsAffine V] [Nonempty V] :
    V.fromSpecStalk (genericPoint V) ≫ V.isoSpec.hom =
      Spec.map (V.presheaf.germ ⊤ (genericPoint V) trivial) := by
  have hnat := Scheme.isoSpec_hom_naturality (V.fromSpecStalk (genericPoint V))
  rw [← hnat, Scheme.fromSpecStalk_appTop]
  have hSpecHom : (Spec (V.presheaf.stalk (genericPoint V))).isoSpec.hom =
      Spec.map (Scheme.ΓSpecIso (V.presheaf.stalk (genericPoint V))).hom := by
    apply (cancel_mono (Spec (V.presheaf.stalk (genericPoint V))).isoSpec.inv).mp
    rw [Iso.hom_inv_id, Scheme.isoSpec_Spec_inv, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id]
  rw [hSpecHom, ← Spec.map_comp]
  congr 1
  have htop : (Spec (V.presheaf.stalk (genericPoint V))).presheaf.map (homOfLE le_top).op = 𝟙 _ := by
    convert (Spec (V.presheaf.stalk (genericPoint V))).presheaf.map_id (op ⊤)
  rw [Category.assoc, Category.assoc, htop, Category.id_comp, Iso.inv_hom_id, Category.comp_id]

private lemma hnatU0_aux {Wloc : StackInGroupoids.{u}} {U0 : Scheme.{u}}
    (w0 : StackInGroupoids.Hom Wloc (schemeStack U0))
    {S T : Scheme.{u}} (f : StackInGroupoids.Hom (schemeStack T) Wloc)
    (g : S ⟶ T) :
    pt (yoneda.obj U0) (((w0.app ⟨op S⟩).toFunctor.obj ((f.app ⟨op S⟩).toFunctor.obj ⟨⟨g⟩⟩))) =
      g ≫ yoneda.preimage (homOfStrongTrans (f.vcomp w0)) := by
  have hn := hom_eq (yoneda.obj U0)
    (((Cat.Hom.toNatIso ((f.vcomp w0).naturality g.op.toLoc)).app
      (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)).hom)
  have hcid : ((schemeStack T).toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
      (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩) = ⟨⟨g⟩⟩ := by
    change (⟨⟨g ≫ 𝟙 T⟩⟩ : ULift.{u + 1} (Discrete (S ⟶ T))) = ⟨⟨g⟩⟩
    rw [Category.comp_id]
  have hptf : pt (yoneda.obj U0)
      (((w0.app ⟨op T⟩).toFunctor.obj ((f.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩))) =
      yoneda.preimage (homOfStrongTrans (f.vcomp w0)) := by
    have hy := yoneda.map_preimage (homOfStrongTrans (f.vcomp w0))
    have hc := congrArg (fun k : yoneda.obj T ⟶ yoneda.obj U0 => k.app (op T) (𝟙 T)) hy
    exact hc.symm.trans (show 𝟙 T ≫ _ = _ from Category.id_comp _)
  change pt (yoneda.obj U0)
      (((w0.app ⟨op S⟩).toFunctor.obj ((f.app ⟨op S⟩).toFunctor.obj
        (((schemeStack T).toSchPseudofunctor.map g.op.toLoc).toFunctor.obj ⟨⟨𝟙 T⟩⟩)))) =
      g ≫ pt (yoneda.obj U0)
        (((w0.app ⟨op T⟩).toFunctor.obj ((f.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩))) at hn
  rw [hcid, hptf] at hn
  exact hn

private lemma hD_to_M_aux
    {K : Type u} [Field K] {X : StackOver (Spec (CommRingCat.of K))}
    {W : IntegralClosedSubstack X} (ν : normalizationDatum X W)
    (M : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (π : StackOver.Hom ν.source (StackOver.ofAlgSpace M))
    (D : IntegralClosedSubstack ν.source)
    (V₁ : IntegralClosedSubstack (StackOver.ofAlgSpace M))
    (r : StackOver.Hom (D.W.toStackOver ν.source)
      (V₁.W.toStackOver (StackOver.ofAlgSpace M)))
    (hmod₁ : Nonempty (((show D.W.toStack.toSchPseudofunctor ⟶
        V₁.W.toStack.toSchPseudofunctor from r.left) ≫
        (show V₁.W.toStack.toSchPseudofunctor ⟶
          (StackOver.ofAlgSpace M).X.toSchPseudofunctor from
          (V₁.W.inclusionOver (StackOver.ofAlgSpace M)).left)) ≅
      (show D.W.toStack.toSchPseudofunctor ⟶ ν.source.X.toSchPseudofunctor from
        (D.W.inclusionOver ν.source).left) ≫
        (show ν.source.X.toSchPseudofunctor ⟶
          (StackOver.ofAlgSpace M).X.toSchPseudofunctor from π.left)))
    {Wloc : StackInGroupoids.{u}} {U0 : Scheme.{u}}
    (gC : StackInGroupoids.Hom Wloc ν.source.X)
    (w0 : StackInGroupoids.Hom Wloc (schemeStack U0))
    (NC : AlgSpace.{u})
    (πC : StackInGroupoids.Hom ν.source.X (ofAlgSpace NC))
    (eM : NC ≅ M.left)
    (heM : πC.vcomp (ofPresheafHom eM.hom.hom) = π.left)
    (fC : AlgSpace.ofScheme.obj U0 ⟶ NC)
    (hcommC : Nonempty (Pseudofunctor.StrongTrans.Modification
      (gC.vcomp πC) (w0.vcomp (ofPresheafHom fC.hom))))
    (M_D M_V : AlgSpace.{u})
    (π_D : StackInGroupoids.Hom D.W.toStack (ofAlgSpace M_D))
    (π_V : StackInGroupoids.Hom V₁.W.toStack (ofAlgSpace M_V))
    (f_DV : M_D.obj ⟶ M_V.obj)
    (ιV_MV : M_V.obj ⟶ M.left.obj)
    (hπV_eq : π_V.vcomp (ofPresheafHom ιV_MV) =
      (V₁.W.inclusionOver (StackOver.ofAlgSpace M)).left)
    (hf_mod : Nonempty (Pseudofunctor.StrongTrans.Modification
      (π_D.vcomp (ofPresheafHom f_DV)) (r.left.vcomp π_V)))
    {T : Scheme.{u}}
    (t : StackInGroupoids.Hom (schemeStack T) D.W.toStack)
    (u : StackInGroupoids.Hom (schemeStack T) Wloc)
    (htu : t.vcomp (D.W.inclusionOver ν.source).left = u.vcomp gC) :
    homOfStrongTrans (t.vcomp π_D) ≫ f_DV ≫ ιV_MV =
      homOfStrongTrans (u.vcomp w0) ≫ (fC.hom ≫ eM.hom.hom) := by
  have hcommEq : gC.vcomp πC = w0.vcomp (ofPresheafHom fC.hom) :=
    strongTrans_eq_of_modification_ofAlgSpace hcommC
  have hfEq : π_D.vcomp (ofPresheafHom f_DV) = r.left.vcomp π_V :=
    strongTrans_eq_of_modification_ofAlgSpace hf_mod
  obtain ⟨μ₁⟩ := hmod₁
  have h1 : (t.vcomp π_D).vcomp (ofPresheafHom (f_DV ≫ ιV_MV)) =
      (u.vcomp w0).vcomp (ofPresheafHom (fC.hom ≫ eM.hom.hom)) := by
    apply strongTrans_eq_of_pt
    intro S x
    have hA : pt M.left.obj ((((t.vcomp π_D).vcomp
          (ofPresheafHom (f_DV ≫ ιV_MV))).app ⟨op S⟩).toFunctor.obj x) =
        ιV_MV.app (op S) (pt M_V.obj ((((π_D.vcomp (ofPresheafHom f_DV)).app
          ⟨op S⟩).toFunctor.obj ((t.app ⟨op S⟩).toFunctor.obj x)))) := rfl
    have hB : ιV_MV.app (op S) (pt M_V.obj ((((r.left.vcomp π_V).app ⟨op S⟩).toFunctor.obj
          ((t.app ⟨op S⟩).toFunctor.obj x)))) =
        pt M.left.obj ((((show D.W.toStack.toSchPseudofunctor ⟶
            V₁.W.toStack.toSchPseudofunctor from r.left) ≫
          (show V₁.W.toStack.toSchPseudofunctor ⟶
            (StackOver.ofAlgSpace M).X.toSchPseudofunctor from
            (V₁.W.inclusionOver (StackOver.ofAlgSpace M)).left)).app
          ⟨op S⟩).toFunctor.obj ((t.app ⟨op S⟩).toFunctor.obj x)) := by
      rw [← hπV_eq]; rfl
    have hC := hom_eq M.left.obj ((μ₁.hom.as.app ⟨op S⟩).toNatTrans.app
      ((t.app ⟨op S⟩).toFunctor.obj x))
    have hD : pt M.left.obj ((((show D.W.toStack.toSchPseudofunctor ⟶
            ν.source.X.toSchPseudofunctor from (D.W.inclusionOver ν.source).left) ≫
          (show ν.source.X.toSchPseudofunctor ⟶
            (StackOver.ofAlgSpace M).X.toSchPseudofunctor from π.left)).app
          ⟨op S⟩).toFunctor.obj ((t.app ⟨op S⟩).toFunctor.obj x)) =
        pt M.left.obj (((((t.vcomp (D.W.inclusionOver ν.source).left).vcomp π.left).app
          ⟨op S⟩).toFunctor.obj x)) := rfl
    have hE : pt M.left.obj (((((t.vcomp (D.W.inclusionOver ν.source).left).vcomp π.left).app
          ⟨op S⟩).toFunctor.obj x)) =
        pt M.left.obj ((((u.vcomp w0).vcomp (ofPresheafHom (fC.hom ≫ eM.hom.hom))).app
          ⟨op S⟩).toFunctor.obj x) := by
      rw [htu, ← heM]
      change eM.hom.hom.app (op S) (pt NC.obj (((gC.vcomp πC).app ⟨op S⟩).toFunctor.obj
          ((u.app ⟨op S⟩).toFunctor.obj x))) = _
      rw [hcommEq]; rfl
    exact hA.trans ((congrArg (fun k => ιV_MV.app (op S) (pt M_V.obj
      ((k.app ⟨op S⟩).toFunctor.obj ((t.app ⟨op S⟩).toFunctor.obj x)))) hfEq).trans
      (hB.trans (hC.trans (hD.trans hE))))
  ext S x
  cases S with | op S =>
  exact congrArg (fun k : StackInGroupoids.Hom (schemeStack T) (ofAlgSpace M.left) =>
    pt M.left.obj ((k.app ⟨op S⟩).toFunctor.obj ⟨⟨x⟩⟩)) h1

/-- Step B1: Construct `t_ZD : Z_D ⟶ D.W`, factor `t_ZD ≫ π_D` through `jA : A_D ⟶ M_D` to get
`h_ZD : Z_D ⟶ A_D` sending every point to `genericPoint A_D`, and prove `hιDqR`. -/
private theorem chart_divisor_zd_to_ad
    {K : Type u} [Field K] {X : StackOver (Spec (CommRingCat.of K))}
    {W : IntegralClosedSubstack X} (ν : normalizationDatum X W)
    (D : IntegralClosedSubstack ν.source)
    (ηD : StackPoints ν.source.X)
    (hηD_gen : IsGenericPoint ηD (Set.range D.W.pointsMap))
    (Wloc : StackInGroupoids.{u})
    (gC : StackInGroupoids.Hom Wloc ν.source.X)
    (U0 V0 : Scheme.{u}) (v0 : StackInGroupoids.Hom (schemeStack V0) Wloc)
    (q0 : V0 ⟶ U0) [IsFinite q0]
    (πAU : Scheme.{u})
    (bA : StackInGroupoids.Hom (schemeStack πAU) Wloc)
    (cA : πAU ⟶ U0)
    (πVU : Scheme.{u}) (α : πVU ⟶ V0) (β : πVU ⟶ πAU)
    [Surjective α]
    (hαq0 : α ≫ q0 = β ≫ cA)
    (hmodV : Nonempty (Pseudofunctor.StrongTrans.Modification
      ((HodgeAtoms.schemeStackMap β).vcomp bA)
      ((HodgeAtoms.schemeStackMap α).vcomp v0)))
    (u0 : U0)
    [IsDomain (U0.presheaf.stalk u0)] [IsDiscreteValuationRing (U0.presheaf.stalk u0)]
    (hx_eq_ηD : ∀ x : πAU, cA x = u0 → StackPoints.ofScheme (bA.vcomp gC) x = ηD)
    (Z_D : Scheme.{u}) [IsAffine Z_D]
    (ιD : Z_D ⟶ Limits.pullback q0 (U0.fromSpecStalk u0))
    [AlgebraicGeometry.IsClosedImmersion ιD]
    (hZD_mem : ∀ (T : Scheme.{u}) (u : T ⟶ Limits.pullback q0 (U0.fromSpecStalk u0)),
      (∃ v : T ⟶ Z_D, v ≫ ιD = u) ↔
        D.W.objects.prop ⟨op T⟩
          (((v0.vcomp gC).app ⟨op T⟩).toFunctor.obj
            ⟨⟨u ≫ Limits.pullback.fst q0 (U0.fromSpecStalk u0)⟩⟩))
    (hMaxKer : IsLocalRing.maximalIdeal (U0.presheaf.stalk u0) ≤
      RingHom.ker (((Scheme.ΓSpecIso (U0.presheaf.stalk u0)).inv ≫
        (Limits.pullback.snd q0 (U0.fromSpecStalk u0)).appTop ≫ ιD.appTop).hom))
    (A_D : Scheme.{u})
    [AlgebraicGeometry.IsIntegral A_D] [IsAffine A_D] [Nonempty A_D]
    (jA : yoneda.obj A_D ⟶ (selectedCoarseDenseAffineOpen ν.source D).1.left.obj)
    (hjA_open : MorphismProperty.presheaf @IsOpenImmersion jA)
    (hjA_dense : DenseRange (Points.map jA)) :
    let R := U0.presheaf.stalk u0
    let qR : Limits.pullback q0 (U0.fromSpecStalk u0) ⟶ Spec R :=
      Limits.pullback.snd q0 (U0.fromSpecStalk u0)
    let pVR : Limits.pullback q0 (U0.fromSpecStalk u0) ⟶ V0 :=
      Limits.pullback.fst q0 (U0.fromSpecStalk u0)
    let φD : R ⟶ Γ(Z_D, ⊤) := (Scheme.ΓSpecIso R).inv ≫ qR.appTop ≫ ιD.appTop
    ∃ (t_ZD : StackInGroupoids.Hom (schemeStack Z_D) D.W.toStack)
      (h_ZD : Z_D ⟶ A_D),
      t_ZD.vcomp (D.W.inclusionOver ν.source).left =
        ((HodgeAtoms.schemeStackMap (ιD ≫ pVR)).vcomp v0).vcomp gC ∧
      yoneda.map h_ZD ≫ jA =
        homOfStrongTrans (t_ZD.vcomp (selectedCoarseDenseAffineOpen ν.source D).2.1.left) ∧
      (∀ w : Z_D, h_ZD w = genericPoint A_D) ∧
      ιD ≫ qR = Z_D.isoSpec.hom ≫ Spec.map φD := by
  classical
  let R : CommRingCat.{u} := U0.presheaf.stalk u0
  let ρR : Spec R ⟶ U0 := U0.fromSpecStalk u0
  let s₀ : PrimeSpectrum R := IsLocalRing.closedPoint R
  let VR : Scheme.{u} := Limits.pullback q0 ρR
  let qR : VR ⟶ Spec R := Limits.pullback.snd q0 ρR
  let pVR : VR ⟶ V0 := Limits.pullback.fst q0 ρR
  let φD : R ⟶ Γ(Z_D, ⊤) := (Scheme.ΓSpecIso R).inv ≫ qR.appTop ≫ ιD.appTop
  have : IsAffineHom qR := inferInstance
  have : IsAffine VR := isAffine_of_isAffineHom qR
  let M_D : AlgSpace.{u} := (selectedCoarseDenseAffineOpen ν.source D).1.left
  let π_D : StackInGroupoids.Hom D.W.toStack (ofAlgSpace M_D) :=
    (selectedCoarseDenseAffineOpen ν.source D).2.1.left
  let ιD_stack : StackInGroupoids.Hom D.W.toStack ν.source.X := (D.W.inclusionOver ν.source).left
  have hηD_mem : ηD ∈ Set.range D.W.pointsMap := by
    have hcl : @closure (StackPoints ν.source.X)
        (dmFiniteTypeProperStacks.pointsTopology ν.source.X) {ηD} = Set.range D.W.pointsMap :=
      hηD_gen
    rw [← hcl]; exact subset_closure (Set.mem_singleton ηD)
  obtain ⟨ηD', hηD'⟩ := hηD_mem
  have hηD'_gen : @closure (dmFiniteTypeProperStacks.points D.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology D.W.toStack) {ηD'} = Set.univ := by
    let _ : TopologicalSpace (dmFiniteTypeProperStacks.points D.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology _
    let _ : TopologicalSpace (dmFiniteTypeProperStacks.points ν.source.X) :=
      dmFiniteTypeProperStacks.pointsTopology _
    have hemb := ClosedSubstack.pointsMap_embedding D.W
    ext z
    simp only [Set.mem_univ, iff_true]
    rw [hemb.closure_eq_preimage_closure_image, Set.image_singleton, hηD']
    have hcl : @closure (StackPoints ν.source.X)
        (dmFiniteTypeProperStacks.pointsTopology ν.source.X) {ηD} = Set.range D.W.pointsMap :=
      hηD_gen
    change z ∈ D.W.pointsMap ⁻¹' (@closure (StackPoints ν.source.X)
      (dmFiniteTypeProperStacks.pointsTopology ν.source.X) {ηD})
    rw [hcl]
    exact ⟨z, rfl⟩
  let a_ZD : StackInGroupoids.Hom (schemeStack Z_D) Wloc :=
    (HodgeAtoms.schemeStackMap (ιD ≫ pVR)).vcomp v0
  have hZD_lift_cond : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (w : (schemeStack Z_D).toSchPseudofunctor.obj T),
      D.W.objects.prop T (((a_ZD.vcomp gC).app T).toFunctor.obj w) := by
    intro T w
    cases T with | mk T =>
    cases T with | op T =>
    change D.W.objects.prop ⟨op T⟩
      (((v0.vcomp gC).app ⟨op T⟩).toFunctor.obj ⟨⟨(w.down.as ≫ ιD) ≫ pVR⟩⟩)
    exact (hZD_mem T (w.down.as ≫ ιD)).mp ⟨w.down.as, rfl⟩
  let t_ZD : StackInGroupoids.Hom (schemeStack Z_D) D.W.toStack :=
    D.W.lift (a_ZD.vcomp gC) hZD_lift_cond
  have ht_ZD_comp : t_ZD.vcomp ιD_stack = a_ZD.vcomp gC :=
    D.W.lift_comp_inclusion (a_ZD.vcomp gC) hZD_lift_cond
  let m_ZD : yoneda.obj Z_D ⟶ M_D.obj := homOfStrongTrans (t_ZD.vcomp π_D)
  have ht_ZD_πD : t_ZD.vcomp π_D = ofPresheafHom m_ZD := by
    apply strongTrans_eq_of_pt; intro T x; rfl
  let φR : R ⟶ Γ(VR, ⊤) := (Scheme.ΓSpecIso R).inv ≫ qR.appTop
  have hqReq : qR = VR.isoSpec.hom ≫ Spec.map φR := by
    calc qR = qR ≫ (Spec R).isoSpec.hom ≫ (Spec R).isoSpec.inv := by
          rw [Iso.hom_inv_id, Category.comp_id]
      _ = (VR.isoSpec.hom ≫ Spec.map qR.appTop) ≫ (Spec R).isoSpec.inv := by
          rw [← Category.assoc, ← Scheme.isoSpec_hom_naturality]
      _ = VR.isoSpec.hom ≫ Spec.map φR := by
          rw [Category.assoc, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
  have hιDqR : ιD ≫ qR = Z_D.isoSpec.hom ≫ Spec.map φD := by
    calc ιD ≫ qR = ιD ≫ VR.isoSpec.hom ≫ Spec.map φR := by rw [hqReq]
      _ = (Z_D.isoSpec.hom ≫ Spec.map ιD.appTop) ≫ Spec.map φR := by
          rw [← Category.assoc, ← Scheme.isoSpec_hom_naturality]
      _ = Z_D.isoSpec.hom ≫ Spec.map φD := by
          rw [Category.assoc, ← Spec.map_comp]
          congr 1
  have hqR_ZD : ∀ w : Z_D, qR (ιD w) = s₀ := by
    intro w
    have hval : qR (ιD w) = Spec.map φD (Z_D.isoSpec.hom w) :=
      congrArg (fun f : Z_D ⟶ Spec R => f w) hιDqR
    rw [hval, Spec.map_apply]
    apply PrimeSpectrum.ext
    have hle : IsLocalRing.maximalIdeal R ≤ (PrimeSpectrum.comap φD.hom (Z_D.isoSpec.hom w)).asIdeal :=
      hMaxKer.trans (Ideal.ker_le_comap _)
    exact ((IsLocalRing.maximalIdeal.isMaximal R).eq_of_le
      (PrimeSpectrum.comap φD.hom (Z_D.isoSpec.hom w)).isPrime.ne_top hle).symm
  have ht_ZD_pt : ∀ w : Z_D, StackPoints.ofScheme t_ZD w = ηD' := by
    intro w
    apply ClosedSubstack.pointsMap_injective D.W
    rw [ClosedSubstack.pointsMap_ofScheme ν.source D.W Z_D t_ZD w, hηD']
    have ht_ZD_comp' : t_ZD.vcomp (ClosedSubstack.inclusionOver ν.source D.W).left = a_ZD.vcomp gC :=
      ht_ZD_comp
    rw [ht_ZD_comp']
    have hstep : StackPoints.ofScheme (a_ZD.vcomp gC) w =
        StackPoints.ofScheme (v0.vcomp gC) (pVR (ιD w)) := by
      have ha_eq : a_ZD = (Pseudofunctor.ofPresheafMap (yoneda.map (ιD ≫ pVR))).vcomp v0 := rfl
      rw [← stackPointsMap_ofScheme_comp a_ZD gC w, ha_eq, StackPoints.ofScheme_precomp,
        stackPointsMap_ofScheme_comp]
      rfl
    refine hstep.trans ?_
    let ZR : Scheme.{u} := Limits.pullback α pVR
    let αR : ZR ⟶ VR := Limits.pullback.snd α pVR
    have : Surjective αR := inferInstance
    obtain ⟨z, hz⟩ := Surjective.surj (f := αR) (ιD w)
    let p_πV : ZR ⟶ πVU := Limits.pullback.fst α pVR
    have hαz : α (p_πV z) = pVR (ιD w) := by
      have h := congrArg (fun f : ZR ⟶ V0 => f z) (Limits.pullback.condition (f := α) (g := pVR))
      change α (p_πV z) = pVR (αR z) at h
      rw [h, hz]
    have hcA_z : cA (β (p_πV z)) = u0 := by
      have h1 : q0 (α (p_πV z)) = cA (β (p_πV z)) :=
        congrArg (fun f : πVU ⟶ U0 => f (p_πV z)) hαq0
      have h2 : q0 (pVR (ιD w)) = ρR (qR (ιD w)) :=
        congrArg (fun f : VR ⟶ U0 => f (ιD w)) (Limits.pullback.condition (f := q0) (g := ρR))
      rw [← h1, hαz, h2, hqR_ZD w, Scheme.fromSpecStalk_closedPoint]
    obtain ⟨mV⟩ := hmodV
    have hpt_eq : StackPoints.ofScheme (bA.vcomp gC) (β (p_πV z)) =
        StackPoints.ofScheme (v0.vcomp gC) (α (p_πV z)) := by
      rw [← stackPointsMap_ofScheme_comp bA gC (β (p_πV z)),
        ← stackPointsMap_ofScheme_comp v0 gC (α (p_πV z))]
      congr 1
      have hL : StackPoints.ofScheme bA (β (p_πV z)) =
          StackPoints.ofScheme ((HodgeAtoms.schemeStackMap β).vcomp bA) (p_πV z) :=
        (StackPoints.ofScheme_precomp bA β (p_πV z)).symm
      have hR : StackPoints.ofScheme v0 (α (p_πV z)) =
          StackPoints.ofScheme ((HodgeAtoms.schemeStackMap α).vcomp v0) (p_πV z) :=
        (StackPoints.ofScheme_precomp v0 α (p_πV z)).symm
      exact hL.trans ((StackPoints.ofScheme_eq_of_modification mV (p_πV z)).trans hR.symm)
    rw [← hαz, ← hpt_eq]
    exact hx_eq_ηD (β (p_πV z)) hcA_z
  -- Lift `m_ZD : yoneda.obj Z_D ⟶ M_D.obj` through `jA : A_D ⟶ M_D` to `h_ZD : Z_D ⟶ A_D`.
  let U_ZD : Scheme.{u} := hjA_open.rep.pullback m_ZD
  let ι_UZD : U_ZD ⟶ Z_D := hjA_open.rep.snd m_ZD
  let f_UZD : U_ZD ⟶ A_D := yoneda.preimage (hjA_open.rep.fst m_ZD)
  have hι_UZD_open : IsOpenImmersion ι_UZD := hjA_open.property_snd m_ZD
  have hpb_UZD : IsPullback (yoneda.map f_UZD) (yoneda.map ι_UZD) jA m_ZD := by
    have h := hjA_open.rep.isPullback m_ZD
    rwa [← yoneda.map_preimage (hjA_open.rep.fst m_ZD)] at h
  have hι_UZD_pt_lift : ∀ w : Z_D,
      ∃ (φ_w : Spec (Z_D.residueField w) ⟶ A_D) (u_w : Spec (Z_D.residueField w) ⟶ U_ZD),
        φ_w (IsLocalRing.closedPoint (Z_D.residueField w)) = genericPoint A_D ∧
        u_w ≫ ι_UZD = Z_D.fromSpecResidueField w ∧
        u_w ≫ f_UZD = φ_w := by
    intro w
    let r_w : StackInGroupoids.Hom (schemeStack (Spec (Z_D.residueField w))) D.W.toStack :=
      (HodgeAtoms.schemeStackMap (Z_D.fromSpecResidueField w)).vcomp t_ZD
    let xw : Spec (Z_D.residueField w) := IsLocalRing.closedPoint (Z_D.residueField w)
    have hrw_gen : @closure (dmFiniteTypeProperStacks.points D.W.toStack)
        (dmFiniteTypeProperStacks.pointsTopology D.W.toStack)
        {StackPoints.ofScheme r_w xw} = Set.univ := by
      have h1 : StackPoints.ofScheme r_w xw = StackPoints.ofScheme t_ZD w := by
        have hdef : r_w = (Pseudofunctor.ofPresheafMap
            (yoneda.map (Z_D.fromSpecResidueField w))).vcomp t_ZD := rfl
        rw [hdef, StackPoints.ofScheme_precomp]
        exact congrArg (StackPoints.ofScheme t_ZD) (Scheme.fromSpecResidueField_apply w xw)
      rw [h1, ht_ZD_pt w]
      exact hηD'_gen
    obtain ⟨φ_w, hφ_w_pt, hφ_w_mod⟩ :=
      genericChart_coarse_factorisation D A_D jA hjA_open hjA_dense inferInstance
        (Z_D.residueField w) r_w hrw_gen
    have hφ_w_eq : yoneda.map φ_w ≫ jA = yoneda.map (Z_D.fromSpecResidueField w) ≫ m_ZD := by
      have h1 := strongTrans_eq_of_modification_ofAlgSpace hφ_w_mod
      have h2 : r_w.vcomp π_D = ofPresheafHom (yoneda.map (Z_D.fromSpecResidueField w) ≫ m_ZD) := by
        apply strongTrans_eq_of_pt; intro T x
        have hdef : r_w = (Pseudofunctor.ofPresheafMap
            (yoneda.map (Z_D.fromSpecResidueField w))).vcomp t_ZD := rfl
        have hA : pt M_D.obj (((r_w.vcomp π_D).app ⟨op T⟩).toFunctor.obj x) =
            pt M_D.obj (((t_ZD.vcomp π_D).app ⟨op T⟩).toFunctor.obj
              ⟨⟨x.down.as ≫ Z_D.fromSpecResidueField w⟩⟩) := by
          rw [hdef]; rfl
        change pt M_D.obj (((r_w.vcomp π_D).app ⟨op T⟩).toFunctor.obj x) = _
        rw [hA, ht_ZD_πD]; rfl
      have h3 := h1.symm.trans h2
      ext T t
      cases T with | op T =>
      exact congrArg (fun k : StackInGroupoids.Hom (schemeStack (Spec (Z_D.residueField w)))
          (ofAlgSpace M_D) => pt M_D.obj ((k.app ⟨op T⟩).toFunctor.obj ⟨⟨t⟩⟩)) h3
    let u_w : Spec (Z_D.residueField w) ⟶ U_ZD :=
      yoneda.preimage (hpb_UZD.lift (yoneda.map φ_w) (yoneda.map (Z_D.fromSpecResidueField w)) hφ_w_eq)
    refine ⟨φ_w, u_w, hφ_w_pt, ?_, ?_⟩
    · apply yoneda.map_injective; rw [Functor.map_comp, yoneda.map_preimage]; exact hpb_UZD.lift_snd _ _ _
    · apply yoneda.map_injective; rw [Functor.map_comp, yoneda.map_preimage]; exact hpb_UZD.lift_fst _ _ _
  have hι_UZD_surj : Surjective ι_UZD := ⟨fun w => by
    obtain ⟨_, u_w, _, hu_w_ι, _⟩ := hι_UZD_pt_lift w
    refine ⟨u_w (IsLocalRing.closedPoint (Z_D.residueField w)), ?_⟩
    have h := congrArg (fun f : Spec (Z_D.residueField w) ⟶ Z_D =>
      f (IsLocalRing.closedPoint (Z_D.residueField w))) hu_w_ι
    exact h.trans (Scheme.fromSpecResidueField_apply w _)⟩
  have : IsIso ι_UZD :=
    (AlgebraicGeometry.isIso_iff_isOpenImmersion_and_surjective ι_UZD).mpr ⟨hι_UZD_open, hι_UZD_surj⟩
  let h_ZD : Z_D ⟶ A_D := inv ι_UZD ≫ f_UZD
  have hh_ZD_jA : yoneda.map h_ZD ≫ jA = m_ZD := by
    dsimp [h_ZD]
    rw [Functor.map_comp, Category.assoc, hpb_UZD.w, ← Category.assoc, ← Functor.map_comp,
      IsIso.inv_hom_id, yoneda.map_id, Category.id_comp]
  have hh_ZD_pt : ∀ w : Z_D, h_ZD w = genericPoint A_D := by
    intro w
    obtain ⟨φ_w, u_w, hφ_w_pt, hu_w_ι, hu_w_f⟩ := hι_UZD_pt_lift w
    have hcomp : Z_D.fromSpecResidueField w ≫ h_ZD = φ_w := by
      rw [← hu_w_ι, Category.assoc, show ι_UZD ≫ h_ZD = f_UZD from by
        dsimp [h_ZD]; rw [IsIso.hom_inv_id_assoc]]
      exact hu_w_f
    have h1 : h_ZD (Z_D.fromSpecResidueField w (IsLocalRing.closedPoint (Z_D.residueField w))) =
        φ_w (IsLocalRing.closedPoint (Z_D.residueField w)) :=
      congrArg (fun f : Spec (Z_D.residueField w) ⟶ A_D =>
        f (IsLocalRing.closedPoint (Z_D.residueField w))) hcomp
    have h2 : Z_D.fromSpecResidueField w (IsLocalRing.closedPoint (Z_D.residueField w)) = w :=
      Scheme.fromSpecResidueField_apply w _
    rw [h2, hφ_w_pt] at h1
    exact h1
  exact ⟨t_ZD, h_ZD, ht_ZD_comp, hh_ZD_jA, hh_ZD_pt, hιDqR⟩

/-- Step B2: Lift `h_ZD : Z_D ⟶ A_D` to `ψ₂ : K₂ →+* Γ(Z_D, ⊤)` and build the
`L = κ ⊗_{K₁} K₂`-algebra structure `φL_ZD` on `Γ(Z_D, ⊤)` with `dim_κ Γ(Z_D, ⊤) = d * dim_L Γ(Z_D, ⊤)`. -/
private theorem chart_divisor_zd_l_algebra
    {K : Type u} [Field K] {X : StackOver (Spec (CommRingCat.of K))}
    {W : IntegralClosedSubstack X} (ν : normalizationDatum X W)
    (M : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (π : StackOver.Hom ν.source (StackOver.ofAlgSpace M))
    (D : IntegralClosedSubstack ν.source)
    (V₁ : IntegralClosedSubstack (StackOver.ofAlgSpace M))
    (r : StackOver.Hom (D.W.toStackOver ν.source)
      (V₁.W.toStackOver (StackOver.ofAlgSpace M)))
    (d : ℕ)
    (hmod₁ : Nonempty (((show D.W.toStack.toSchPseudofunctor ⟶
        V₁.W.toStack.toSchPseudofunctor from r.left) ≫
        (show V₁.W.toStack.toSchPseudofunctor ⟶
          (StackOver.ofAlgSpace M).X.toSchPseudofunctor from
          (V₁.W.inclusionOver (StackOver.ofAlgSpace M)).left)) ≅
      (show D.W.toStack.toSchPseudofunctor ⟶ ν.source.X.toSchPseudofunctor from
        (D.W.inclusionOver ν.source).left) ≫
        (show ν.source.X.toSchPseudofunctor ⟶
          (StackOver.ofAlgSpace M).X.toSchPseudofunctor from π.left)))
    (Wloc : StackInGroupoids.{u})
    (gC : StackInGroupoids.Hom Wloc ν.source.X)
    (U0 V0 : Scheme.{u}) (v0 : StackInGroupoids.Hom (schemeStack V0) Wloc)
    (w0 : StackInGroupoids.Hom Wloc (schemeStack U0))
    (NC : AlgSpace.{u})
    (πC : StackInGroupoids.Hom ν.source.X (ofAlgSpace NC))
    (eM : NC ≅ M.left)
    (heM : πC.vcomp (ofPresheafHom eM.hom.hom) = π.left)
    (fC : AlgSpace.ofScheme.obj U0 ⟶ NC)
    (hcommC : Nonempty (Pseudofunctor.StrongTrans.Modification
      (gC.vcomp πC) (w0.vcomp (ofPresheafHom fC.hom))))
    (q0 : V0 ⟶ U0) (hq0 : q0 = yoneda.preimage (homOfStrongTrans (v0.vcomp w0)))
    [IsFinite q0]
    (u0 : U0)
    [IsDomain (U0.presheaf.stalk u0)] [IsDiscreteValuationRing (U0.presheaf.stalk u0)]
    (Z_D : Scheme.{u}) [IsAffine Z_D]
    (ιD : Z_D ⟶ Limits.pullback q0 (U0.fromSpecStalk u0))
    [AlgebraicGeometry.IsClosedImmersion ιD]
    (hMaxKer : IsLocalRing.maximalIdeal (U0.presheaf.stalk u0) ≤
      RingHom.ker (((Scheme.ΓSpecIso (U0.presheaf.stalk u0)).inv ≫
        (Limits.pullback.snd q0 (U0.fromSpecStalk u0)).appTop ≫ ιD.appTop).hom))
    (A_D B_V : Scheme.{u}) (g_DV : A_D ⟶ B_V)
    [AlgebraicGeometry.IsIntegral A_D] [AlgebraicGeometry.IsIntegral B_V]
    [IsDominant g_DV] [IsAffine A_D] [Nonempty A_D] [IsAffine B_V] [Nonempty B_V]
    (f_DV : (selectedCoarseDenseAffineOpen ν.source D).1.left.obj ⟶
      (selectedCoarseDenseAffineOpen (StackOver.ofAlgSpace M) V₁).1.left.obj)
    (jA : yoneda.obj A_D ⟶ (selectedCoarseDenseAffineOpen ν.source D).1.left.obj)
    (jB : yoneda.obj B_V ⟶ (selectedCoarseDenseAffineOpen (StackOver.ofAlgSpace M) V₁).1.left.obj)
    (ιV_MV : (selectedCoarseDenseAffineOpen (StackOver.ofAlgSpace M) V₁).1.left.obj ⟶ M.left.obj)
    (ψ : B_V.functionField →+* IsLocalRing.ResidueField (U0.presheaf.stalk u0))
    (hMono_MV : Mono ιV_MV)
    (hπV_eq : (selectedCoarseDenseAffineOpen (StackOver.ofAlgSpace M) V₁).2.1.left.vcomp
        (ofPresheafHom ιV_MV) = (V₁.W.inclusionOver (StackOver.ofAlgSpace M)).left)
    (hf_mod : Nonempty (Pseudofunctor.StrongTrans.Modification
      ((selectedCoarseDenseAffineOpen ν.source D).2.1.left.vcomp (ofPresheafHom f_DV))
      (r.left.vcomp (selectedCoarseDenseAffineOpen (StackOver.ofAlgSpace M) V₁).2.1.left)))
    (hjB_open : MorphismProperty.presheaf @IsOpenImmersion jB)
    (hg_compat : yoneda.map g_DV ≫ jB = jA ≫ f_DV)
    (hψ_compat : yoneda.map (Spec.map (CommRingCat.ofHom ψ) ≫
        B_V.fromSpecStalk (genericPoint B_V)) ≫ jB ≫ ιV_MV =
      yoneda.map (Spec.map (CommRingCat.ofHom (IsLocalRing.residue (U0.presheaf.stalk u0))) ≫
        U0.fromSpecStalk u0) ≫ (fC.hom ≫ eM.hom.hom))
    (hFieldL :
      letI : Algebra B_V.functionField A_D.functionField :=
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap g_DV).hom.toAlgebra
      letI : Algebra B_V.functionField (IsLocalRing.ResidueField (U0.presheaf.stalk u0)) :=
        ψ.toAlgebra
      IsField (TensorProduct B_V.functionField (IsLocalRing.ResidueField (U0.presheaf.stalk u0))
        A_D.functionField))
    (hDimL :
      letI : Algebra B_V.functionField A_D.functionField :=
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap g_DV).hom.toAlgebra
      letI : Algebra B_V.functionField (IsLocalRing.ResidueField (U0.presheaf.stalk u0)) :=
        ψ.toAlgebra
      Module.finrank (IsLocalRing.ResidueField (U0.presheaf.stalk u0))
        (TensorProduct B_V.functionField (IsLocalRing.ResidueField (U0.presheaf.stalk u0))
          A_D.functionField) = d)
    (t_ZD : StackInGroupoids.Hom (schemeStack Z_D) D.W.toStack)
    (h_ZD : Z_D ⟶ A_D)
    (ht_ZD_comp : t_ZD.vcomp (D.W.inclusionOver ν.source).left =
      ((HodgeAtoms.schemeStackMap (ιD ≫ Limits.pullback.fst q0 (U0.fromSpecStalk u0))).vcomp v0).vcomp gC)
    (hh_ZD_jA : yoneda.map h_ZD ≫ jA =
      homOfStrongTrans (t_ZD.vcomp (selectedCoarseDenseAffineOpen ν.source D).2.1.left))
    (hh_ZD_pt : ∀ w : Z_D, h_ZD w = genericPoint A_D)
    (hιDqR : ιD ≫ Limits.pullback.snd q0 (U0.fromSpecStalk u0) =
      Z_D.isoSpec.hom ≫ Spec.map ((Scheme.ΓSpecIso (U0.presheaf.stalk u0)).inv ≫
        (Limits.pullback.snd q0 (U0.fromSpecStalk u0)).appTop ≫ ιD.appTop)) :
    let R := U0.presheaf.stalk u0
    let κ := IsLocalRing.ResidueField R
    let qR : Limits.pullback q0 (U0.fromSpecStalk u0) ⟶ Spec R :=
      Limits.pullback.snd q0 (U0.fromSpecStalk u0)
    let φD : R ⟶ Γ(Z_D, ⊤) := (Scheme.ΓSpecIso R).inv ≫ qR.appTop ≫ ιD.appTop
    let φκ_hom : κ →+* Γ(Z_D, ⊤) :=
      Ideal.Quotient.lift (IsLocalRing.maximalIdeal R) φD.hom
        (fun r hr => RingHom.mem_ker.mp (hMaxKer hr))
    letI : Algebra κ Γ(Z_D, ⊤) := φκ_hom.toAlgebra
    letI : Algebra B_V.functionField A_D.functionField :=
      (AlgebraicGeometry.Scheme.Hom.functionFieldMap g_DV).hom.toAlgebra
    letI : Algebra B_V.functionField κ := ψ.toAlgebra
    let L := TensorProduct B_V.functionField κ A_D.functionField
    letI : Field L := hFieldL.toField
    ∃ (ψ₂ : A_D.functionField →+* Γ(Z_D, ⊤))
      (φL_ZD : L →ₐ[κ] Γ(Z_D, ⊤)),
      ψ₂.comp (algebraMap Γ(A_D, ⊤) A_D.functionField) = h_ZD.appTop.hom ∧
      Spec.map (CommRingCat.ofHom ψ₂) ≫ A_D.fromSpecStalk (genericPoint A_D) =
        Z_D.isoSpec.inv ≫ h_ZD ∧
      (∀ (x : κ) (y : A_D.functionField),
        φL_ZD (x ⊗ₜ[B_V.functionField] y) = φκ_hom x * ψ₂ y) ∧
      (letI : Algebra L Γ(Z_D, ⊤) := φL_ZD.toRingHom.toAlgebra
       Module.Finite L Γ(Z_D, ⊤) ∧
       Module.finrank κ Γ(Z_D, ⊤) = d * Module.finrank L Γ(Z_D, ⊤)) := by
  classical
  let R : CommRingCat.{u} := U0.presheaf.stalk u0
  let κ : Type u := IsLocalRing.ResidueField R
  let ρR : Spec R ⟶ U0 := U0.fromSpecStalk u0
  let VR : Scheme.{u} := Limits.pullback q0 ρR
  let qR : VR ⟶ Spec R := Limits.pullback.snd q0 ρR
  let pVR : VR ⟶ V0 := Limits.pullback.fst q0 ρR
  let φD : R ⟶ Γ(Z_D, ⊤) := (Scheme.ΓSpecIso R).inv ≫ qR.appTop ≫ ιD.appTop
  let φκ_hom : κ →+* Γ(Z_D, ⊤) :=
    Ideal.Quotient.lift (IsLocalRing.maximalIdeal R) φD.hom
      (fun r hr => RingHom.mem_ker.mp (hMaxKer hr))
  let _ : Algebra κ Γ(Z_D, ⊤) := φκ_hom.toAlgebra
  have hφκ_comp : φκ_hom.comp (IsLocalRing.residue R) = φD.hom := by ext r; rfl
  have : IsAffineHom qR := inferInstance
  have : IsAffine VR := isAffine_of_isAffineHom qR
  let m0 : yoneda.obj U0 ⟶ M.left.obj := fC.hom ≫ eM.hom.hom
  let M_D : AlgSpace.{u} := (selectedCoarseDenseAffineOpen ν.source D).1.left
  let π_D : StackInGroupoids.Hom D.W.toStack (ofAlgSpace M_D) :=
    (selectedCoarseDenseAffineOpen ν.source D).2.1.left
  let M_V : AlgSpace.{u} := (selectedCoarseDenseAffineOpen (StackOver.ofAlgSpace M) V₁).1.left
  let π_V : StackInGroupoids.Hom V₁.W.toStack (ofAlgSpace M_V) :=
    (selectedCoarseDenseAffineOpen (StackOver.ofAlgSpace M) V₁).2.1.left
  let K₁ : CommRingCat.{u} := B_V.functionField
  let K₂ : CommRingCat.{u} := A_D.functionField
  let _ : Algebra K₁ K₂ := (AlgebraicGeometry.Scheme.Hom.functionFieldMap g_DV).hom.toAlgebra
  let _ : Algebra K₁ κ := ψ.toAlgebra
  let L : Type u := TensorProduct K₁ κ K₂
  let _ : Field L := hFieldL.toField
  let a_ZD : StackInGroupoids.Hom (schemeStack Z_D) Wloc :=
    (HodgeAtoms.schemeStackMap (ιD ≫ pVR)).vcomp v0
  let m_ZD : yoneda.obj Z_D ⟶ M_D.obj := homOfStrongTrans (t_ZD.vcomp π_D)
  let φR : R ⟶ Γ(VR, ⊤) := (Scheme.ΓSpecIso R).inv ≫ qR.appTop
  have hqReq : qR = VR.isoSpec.hom ≫ Spec.map φR := by
    calc qR = qR ≫ (Spec R).isoSpec.hom ≫ (Spec R).isoSpec.inv := by
          rw [Iso.hom_inv_id, Category.comp_id]
      _ = (VR.isoSpec.hom ≫ Spec.map qR.appTop) ≫ (Spec R).isoSpec.inv := by
          rw [← Category.assoc, ← Scheme.isoSpec_hom_naturality]
      _ = VR.isoSpec.hom ≫ Spec.map φR := by
          rw [Category.assoc, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
  -- Lift `h_ZD.appTop : Γ(A_D, ⊤) →+* Γ(Z_D, ⊤)` to `ψ₂ : K₂ →+* Γ(Z_D, ⊤)`.
  have : IsFractionRing Γ(A_D, ⊤) K₂ :=
    AlgebraicGeometry.functionField_isFractionRing_of_isAffineOpen A_D ⊤ (isAffineOpen_top A_D)
  have : IsFractionRing Γ(B_V, ⊤) K₁ :=
    AlgebraicGeometry.functionField_isFractionRing_of_isAffineOpen B_V ⊤ (isAffineOpen_top B_V)
  have hZD_unit : ∀ a : nonZeroDivisors Γ(A_D, ⊤), IsUnit (h_ZD.appTop.hom a.1) := by
    intro a
    by_contra hnu
    obtain ⟨m, hm_max, ha_mem⟩ := Ideal.exists_le_maximal (Ideal.span {h_ZD.appTop.hom a.1})
      (Ideal.span_singleton_ne_top hnu)
    have ha_m : h_ZD.appTop.hom a.1 ∈ m := ha_mem (Ideal.subset_span rfl)
    let pt_m : PrimeSpectrum Γ(Z_D, ⊤) := ⟨m, hm_max.isPrime⟩
    let w : Z_D := Z_D.isoSpec.inv pt_m
    have hcomap : Spec.map h_ZD.appTop pt_m = A_D.isoSpec.hom (h_ZD w) := by
      have h := congrArg (fun f : Z_D ⟶ Spec Γ(A_D, ⊤) => f w) (Scheme.isoSpec_hom_naturality h_ZD)
      have hw : Z_D.isoSpec.hom w = pt_m := by
        dsimp [w]; exact congrArg (fun f : Spec Γ(Z_D, ⊤) ⟶ Spec Γ(Z_D, ⊤) => f pt_m)
          Z_D.isoSpec.inv_hom_id
      change Spec.map h_ZD.appTop (Z_D.isoSpec.hom w) = A_D.isoSpec.hom (h_ZD w) at h
      rw [hw] at h; exact h
    have ha_zero : a.1 = 0 := by
      have h1 : a.1 ∈ (Spec.map h_ZD.appTop pt_m).asIdeal := ha_m
      rw [hcomap, hh_ZD_pt w, Stacks.AlgebraicGeometry.isoSpec_genericPoint A_D,
        AlgebraicGeometry.genericPoint_eq_bot_of_affine, PrimeSpectrum.asIdeal_bot] at h1
      exact Ideal.mem_bot.mp h1
    exact (nonZeroDivisors.ne_zero a.2) ha_zero
  let ψ₂ : K₂ →+* Γ(Z_D, ⊤) := IsLocalization.lift (M := nonZeroDivisors Γ(A_D, ⊤)) hZD_unit
  let ψ₂Hom : K₂ ⟶ Γ(Z_D, ⊤) := CommRingCat.ofHom ψ₂
  let φκHom : CommRingCat.of κ ⟶ Γ(Z_D, ⊤) := CommRingCat.ofHom φκ_hom
  have hψ₂_comp : ψ₂.comp (algebraMap Γ(A_D, ⊤) K₂) = h_ZD.appTop.hom := by
    ext a; exact IsLocalization.lift_eq hZD_unit a
  have hSpec_compat : Spec.map ψ₂Hom ≫ A_D.fromSpecStalk (genericPoint A_D) =
      Z_D.isoSpec.inv ≫ h_ZD := by
    apply (cancel_mono A_D.isoSpec.hom).mp
    rw [Category.assoc, fromSpecStalk_genericPoint_isoSpec A_D, ← Spec.map_comp, Category.assoc,
      ← Scheme.isoSpec_hom_naturality h_ZD, Iso.inv_hom_id_assoc]
    congr 1
    exact CommRingCat.hom_ext hψ₂_comp
  have : Mono jB :=
    MorphismProperty.presheaf_mono_of_le IsOpenImmersion.le_monomorphisms hjB_open
  have : Mono (jB ≫ ιV_MV) := mono_comp jB ιV_MV
  have hψ₂_K1 : ψ₂.comp (AlgebraicGeometry.Scheme.Hom.functionFieldMap g_DV).hom =
      φκ_hom.comp ψ := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors Γ(B_V, ⊤))
    let fL_hom : K₁ ⟶ Γ(Z_D, ⊤) := AlgebraicGeometry.Scheme.Hom.functionFieldMap g_DV ≫ ψ₂Hom
    let fR_hom : K₁ ⟶ Γ(Z_D, ⊤) := CommRingCat.ofHom ψ ≫ φκHom
    have hSpec_eq : Spec.map fL_hom ≫ B_V.fromSpecStalk (genericPoint B_V) =
        Spec.map fR_hom ≫ B_V.fromSpecStalk (genericPoint B_V) := by
      apply yoneda.map_injective
      apply (cancel_mono (jB ≫ ιV_MV)).mp
      have haZD_w0 : homOfStrongTrans (a_ZD.vcomp w0) = yoneda.map (ιD ≫ pVR ≫ q0) := by
        ext T x; cases T with | op T =>
        change pt (yoneda.obj U0) ((w0.app ⟨op T⟩).toFunctor.obj
          ((v0.app ⟨op T⟩).toFunctor.obj ⟨⟨x ≫ ιD ≫ pVR⟩⟩)) = _
        rw [hnatU0_aux w0 v0 _, ← hq0]; simp only [Category.assoc]; rfl
      have hL : yoneda.map (Spec.map fL_hom ≫ B_V.fromSpecStalk (genericPoint B_V)) ≫ jB ≫ ιV_MV =
          yoneda.map (Spec.map φκHom ≫ Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)) ≫ ρR) ≫ m0 := by
        calc yoneda.map (Spec.map fL_hom ≫ B_V.fromSpecStalk (genericPoint B_V)) ≫ jB ≫ ιV_MV
            = yoneda.map (Spec.map ψ₂Hom ≫
                (Spec.map (AlgebraicGeometry.Scheme.Hom.functionFieldMap g_DV) ≫
                  B_V.fromSpecStalk (genericPoint B_V))) ≫ jB ≫ ιV_MV := by
              rw [show Spec.map fL_hom = Spec.map ψ₂Hom ≫
                Spec.map (AlgebraicGeometry.Scheme.Hom.functionFieldMap g_DV) from Spec.map_comp _ _,
                Category.assoc]
          _ = yoneda.map ((Spec.map ψ₂Hom ≫
                A_D.fromSpecStalk (genericPoint A_D)) ≫ g_DV) ≫ jB ≫ ιV_MV := by
              rw [Scheme.Hom.SpecMap_functionFieldMap_fromSpecStalk g_DV, Category.assoc]
          _ = yoneda.map (Z_D.isoSpec.inv ≫ h_ZD) ≫ (yoneda.map g_DV ≫ jB) ≫ ιV_MV := by
              rw [hSpec_compat, Functor.map_comp, Category.assoc, Category.assoc]
          _ = yoneda.map Z_D.isoSpec.inv ≫ (yoneda.map h_ZD ≫ jA) ≫ f_DV ≫ ιV_MV := by
              rw [hg_compat, Functor.map_comp]; simp only [Category.assoc]
          _ = yoneda.map Z_D.isoSpec.inv ≫ (m_ZD ≫ f_DV ≫ ιV_MV) := by rw [hh_ZD_jA]
          _ = yoneda.map Z_D.isoSpec.inv ≫ homOfStrongTrans (a_ZD.vcomp w0) ≫ m0 := by
              rw [hD_to_M_aux ν M π D V₁ r hmod₁ gC w0 NC πC eM heM fC hcommC M_D M_V π_D π_V
                f_DV ιV_MV hπV_eq hf_mod t_ZD a_ZD ht_ZD_comp]
          _ = yoneda.map (Z_D.isoSpec.inv ≫ ιD ≫ pVR ≫ q0) ≫ m0 := by
              rw [haZD_w0, ← Category.assoc, ← Functor.map_comp]
          _ = yoneda.map (Z_D.isoSpec.inv ≫ (ιD ≫ qR) ≫ ρR) ≫ m0 := by
              have hpb : pVR ≫ q0 = qR ≫ ρR := Limits.pullback.condition
              rw [hpb]; simp only [Category.assoc]
          _ = yoneda.map (Spec.map φD ≫ ρR) ≫ m0 := by
              rw [hιDqR]; simp only [Category.assoc, Iso.inv_hom_id_assoc]; rfl
          _ = yoneda.map (Spec.map φκHom ≫
                Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)) ≫ ρR) ≫ m0 := by
              rw [← Category.assoc, ← Spec.map_comp]
              congr 3
      have hR : yoneda.map (Spec.map fR_hom ≫ B_V.fromSpecStalk (genericPoint B_V)) ≫ jB ≫ ιV_MV =
          yoneda.map (Spec.map φκHom ≫ Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)) ≫ ρR) ≫ m0 := by
        calc yoneda.map (Spec.map fR_hom ≫ B_V.fromSpecStalk (genericPoint B_V)) ≫ jB ≫ ιV_MV
            = yoneda.map (Spec.map φκHom) ≫
                (yoneda.map (Spec.map (CommRingCat.ofHom ψ) ≫
                  B_V.fromSpecStalk (genericPoint B_V)) ≫ jB ≫ ιV_MV) := by
              rw [show Spec.map fR_hom = Spec.map φκHom ≫ Spec.map (CommRingCat.ofHom ψ) from
                Spec.map_comp _ _, Category.assoc, Functor.map_comp, Category.assoc]
          _ = yoneda.map (Spec.map φκHom) ≫
                yoneda.map (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)) ≫ ρR) ≫ m0 := by
              rw [hψ_compat]
          _ = yoneda.map (Spec.map φκHom ≫
                Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)) ≫ ρR) ≫ m0 := by
              rw [← Category.assoc, ← Functor.map_comp]
      exact hL.trans hR.symm
    have hSpec_top : Spec.map (B_V.presheaf.germ ⊤ (genericPoint B_V) trivial ≫ fL_hom) =
        Spec.map (B_V.presheaf.germ ⊤ (genericPoint B_V) trivial ≫ fR_hom) := by
      have h := congrArg (fun f : Spec Γ(Z_D, ⊤) ⟶ B_V => f ≫ B_V.isoSpec.hom) hSpec_eq
      simpa only [Category.assoc, fromSpecStalk_genericPoint_isoSpec B_V, ← Spec.map_comp] using h
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective hSpec_top)
  let _ : Algebra K₁ Γ(Z_D, ⊤) := (φκ_hom.comp ψ).toAlgebra
  have : IsScalarTower K₁ κ Γ(Z_D, ⊤) := IsScalarTower.of_algebraMap_eq' rfl
  let f_κ_ZD : κ →ₐ[κ] Γ(Z_D, ⊤) := Algebra.ofId κ Γ(Z_D, ⊤)
  let g_K2_ZD : K₂ →ₐ[K₁] Γ(Z_D, ⊤) :=
    { toRingHom := ψ₂
      commutes' := fun x => RingHom.congr_fun hψ₂_K1 x }
  let φL_ZD : L →ₐ[κ] Γ(Z_D, ⊤) :=
    Algebra.TensorProduct.lift f_κ_ZD g_K2_ZD (fun _ _ => Commute.all _ _)
  let _ : Algebra L Γ(Z_D, ⊤) := φL_ZD.toRingHom.toAlgebra
  have : IsScalarTower κ L Γ(Z_D, ⊤) :=
    IsScalarTower.of_algebraMap_eq fun x => by
      change φκ_hom x = φL_ZD (x ⊗ₜ[K₁] (1 : K₂))
      rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]; rfl
  let _ : Algebra R Γ(VR, ⊤) := φR.hom.toAlgebra
  have hSpecFinVR : IsFinite (Spec.map φR) := by
    have h2 : Spec.map φR = VR.isoSpec.inv ≫ qR := by rw [hqReq, Iso.inv_hom_id_assoc]
    rw [h2]; infer_instance
  have : Module.Finite R Γ(VR, ⊤) := (IsFinite.SpecMap_iff φR).mp hSpecFinVR
  have hsurj_ιD : Function.Surjective ιD.appTop.hom :=
    Scheme.Hom.app_surjective ιD ⊤ (isAffineOpen_top VR)
  have : Module.Finite κ Γ(Z_D, ⊤) := by
    let _ : Algebra R Γ(Z_D, ⊤) := φD.hom.toAlgebra
    have : IsScalarTower R κ Γ(Z_D, ⊤) := IsScalarTower.of_algebraMap_eq' hφκ_comp.symm
    have hFinR : Module.Finite R Γ(Z_D, ⊤) := by
      let f_lin : Γ(VR, ⊤) →ₗ[R] Γ(Z_D, ⊤) :=
        { toFun := ιD.appTop.hom
          map_add' := map_add _
          map_smul' := fun r x => by
            change ιD.appTop.hom (φR.hom r * x) = φD.hom r * ιD.appTop.hom x
            rw [map_mul]; rfl }
      exact Module.Finite.of_surjective f_lin hsurj_ιD
    exact Module.Finite.of_restrictScalars_finite R κ Γ(Z_D, ⊤)
  have hFinL : Module.Finite L Γ(Z_D, ⊤) :=
    Module.Finite.of_restrictScalars_finite κ L Γ(Z_D, ⊤)
  have hDim_κ_ZD : Module.finrank κ Γ(Z_D, ⊤) = d * Module.finrank L Γ(Z_D, ⊤) := by
    have h := Module.finrank_mul_finrank κ L Γ(Z_D, ⊤)
    rw [hDimL] at h
    exact h.symm
  refine ⟨ψ₂, φL_ZD, hψ₂_comp, hSpec_compat, fun x y => ?_, hFinL, hDim_κ_ZD⟩
  change φL_ZD (x ⊗ₜ[K₁] y) = φκ_hom x * ψ₂ y
  rw [Algebra.TensorProduct.lift_tmul]; rfl

/-- Step C1a: Pull back `D.W` along `bA ≫ gC : πAU ⟶ ν.source.X` to get reduced `ιA : Z_A ↪ πAU`,
lift `p0` to `p0_A`, and construct `t_ZA`, `u_F0_ZA`, and `rD : Spec F₀ ⟶ D.W.toStack`. -/
private theorem chart_divisor_za_scheme
    {K : Type u} [Field K] {X : StackOver (Spec (CommRingCat.of K))}
    {W : IntegralClosedSubstack X} (ν : normalizationDatum X W)
    (D : IntegralClosedSubstack ν.source)
    (ηD : StackPoints ν.source.X)
    (hηD_gen : IsGenericPoint ηD (Set.range D.W.pointsMap))
    (Wloc : StackInGroupoids.{u})
    (gC : StackInGroupoids.Hom Wloc ν.source.X)
    (U0 : Scheme.{u})
    (πAU : Scheme.{u})
    (bA : StackInGroupoids.Hom (schemeStack πAU) Wloc)
    (hbAgC_et : IsRepresentableWith (HoldsViaSome @Etale) (bA.vcomp gC))
    (cA : πAU ⟶ U0)
    (u0 : U0)
    (hx_eq_ηD : ∀ x : πAU, cA x = u0 → StackPoints.ofScheme (bA.vcomp gC) x = ηD)
    (p0 : πAU) (hcAp0 : cA p0 = u0) :
    let A := πAU.presheaf.stalk p0
    let F₀ := IsLocalRing.ResidueField A
    let ρA : Spec A ⟶ πAU := πAU.fromSpecStalk p0
    let κ₀ : Spec (CommRingCat.of F₀) ⟶ Spec A :=
      Spec.map (CommRingCat.ofHom (IsLocalRing.residue A))
    let r₀ : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F₀))) Wloc :=
      (HodgeAtoms.schemeStackMap κ₀).vcomp ((HodgeAtoms.schemeStackMap ρA).vcomp bA)
    ∃ (Z_A : Scheme.{u}) (ιA : Z_A ⟶ πAU)
      (_ : AlgebraicGeometry.IsClosedImmersion ιA)
      (_ : AlgebraicGeometry.IsReduced Z_A)
      (t_ZA : StackInGroupoids.Hom (schemeStack Z_A) D.W.toStack)
      (u_F0_ZA : Spec (CommRingCat.of F₀) ⟶ Z_A)
      (rD : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F₀))) D.W.toStack),
      (∀ (T : Scheme.{u}) (u : T ⟶ πAU),
        (∃ v : T ⟶ Z_A, v ≫ ιA = u) ↔
          D.W.objects.prop ⟨op T⟩ (((bA.vcomp gC).app ⟨op T⟩).toFunctor.obj ⟨⟨u⟩⟩)) ∧
      t_ZA.vcomp (D.W.inclusionOver ν.source).left =
        (ofPresheafHom (yoneda.map ιA)).vcomp (bA.vcomp gC) ∧
      u_F0_ZA ≫ ιA = κ₀ ≫ ρA ∧
      (∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
          (w : (schemeStack (Spec (CommRingCat.of F₀))).toSchPseudofunctor.obj T),
        D.W.objects.prop T (((r₀.vcomp gC).app T).toFunctor.obj w)) ∧
      rD.vcomp (D.W.inclusionOver ν.source).left = r₀.vcomp gC ∧
      @closure (dmFiniteTypeProperStacks.points D.W.toStack)
        (dmFiniteTypeProperStacks.pointsTopology D.W.toStack)
        {StackPoints.ofScheme rD (IsLocalRing.closedPoint F₀)} = Set.univ := by
  classical
  let A : CommRingCat.{u} := πAU.presheaf.stalk p0
  let F₀ : Type u := IsLocalRing.ResidueField A
  let ρA : Spec A ⟶ πAU := πAU.fromSpecStalk p0
  let κ₀ : Spec (CommRingCat.of F₀) ⟶ Spec A :=
    Spec.map (CommRingCat.ofHom (IsLocalRing.residue A))
  let xF : Spec (CommRingCat.of F₀) := IsLocalRing.closedPoint F₀
  let tA : StackInGroupoids.Hom (schemeStack (Spec A)) Wloc :=
    (HodgeAtoms.schemeStackMap ρA).vcomp bA
  let r₀ : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F₀))) Wloc :=
    (HodgeAtoms.schemeStackMap κ₀).vcomp tA
  let _ : D.W.objects.IsClosedUnderIsomorphisms := D.W.isClosedUnderIsomorphisms
  let _ : D.W.objects.IsClosedUnderMapObj := D.W.isClosedUnderMapObj
  let ιD_stack : StackInGroupoids.Hom D.W.toStack ν.source.X := (D.W.inclusionOver ν.source).left
  have hηD_mem : ηD ∈ Set.range D.W.pointsMap := by
    have hcl : @closure (StackPoints ν.source.X)
        (dmFiniteTypeProperStacks.pointsTopology ν.source.X) {ηD} = Set.range D.W.pointsMap :=
      hηD_gen
    rw [← hcl]; exact subset_closure (Set.mem_singleton ηD)
  obtain ⟨ηD', hηD'⟩ := hηD_mem
  have hηD'_gen : @closure (dmFiniteTypeProperStacks.points D.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology D.W.toStack) {ηD'} = Set.univ := by
    let _ : TopologicalSpace (dmFiniteTypeProperStacks.points D.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology _
    let _ : TopologicalSpace (dmFiniteTypeProperStacks.points ν.source.X) :=
      dmFiniteTypeProperStacks.pointsTopology _
    have hemb := ClosedSubstack.pointsMap_embedding D.W
    ext z
    simp only [Set.mem_univ, iff_true]
    rw [hemb.closure_eq_preimage_closure_image, Set.image_singleton, hηD']
    have hcl : @closure (StackPoints ν.source.X)
        (dmFiniteTypeProperStacks.pointsTopology ν.source.X) {ηD} = Set.range D.W.pointsMap :=
      hηD_gen
    change z ∈ D.W.pointsMap ⁻¹' (@closure (StackPoints ν.source.X)
      (dmFiniteTypeProperStacks.pointsTopology ν.source.X) {ηD})
    rw [hcl]; exact ⟨z, rfl⟩
  obtain ⟨RA_D, hRA_D⟩ := D.W.isClosedImmersion.exists_spaceRep πAU (bA.vcomp gC)
  let Z_A : Scheme.{u} := hRA_D.rep.pullback (𝟙 (yoneda.obj πAU))
  let ιA : Z_A ⟶ πAU := hRA_D.rep.snd (𝟙 (yoneda.obj πAU))
  have : AlgebraicGeometry.IsClosedImmersion ιA := hRA_D.property_snd (𝟙 (yoneda.obj πAU))
  have hpb_ZA : IsPullback (hRA_D.rep.fst (𝟙 (yoneda.obj πAU))) (yoneda.map ιA)
      RA_D.toBase (𝟙 (yoneda.obj πAU)) := hRA_D.rep.isPullback (𝟙 (yoneda.obj πAU))
  let eZA_D : yoneda.obj Z_A ≅ RA_D.space :=
    IsPullback.isoIsPullback RA_D.space (yoneda.obj πAU) hpb_ZA
      (IsPullback.of_id_fst (f := RA_D.toBase))
  have heZA_D : eZA_D.hom ≫ RA_D.toBase = yoneda.map ιA :=
    IsPullback.isoIsPullback_hom_snd RA_D.space (yoneda.obj πAU) hpb_ZA
      (IsPullback.of_id_fst (f := RA_D.toBase))
  have hZA_mem : ∀ (T : Scheme.{u}) (u : T ⟶ πAU),
      (∃ v : T ⟶ Z_A, v ≫ ιA = u) ↔
        D.W.objects.prop ⟨op T⟩ (((bA.vcomp gC).app ⟨op T⟩).toFunctor.obj ⟨⟨u⟩⟩) := by
    intro T u
    constructor
    · rintro ⟨v, rfl⟩
      let w : RA_D.space.obj (op T) := eZA_D.hom.app (op T) v
      let obj := RA_D.objOf w
      have hw : RA_D.toBase.app (op T) w = v ≫ ιA := by
        have h1 := congrArg (fun k : yoneda.obj Z_A ⟶ yoneda.obj πAU => k.app (op T) v) heZA_D
        simpa [w] using h1
      have hsnd : pt (yoneda.obj πAU) obj.snd = v ≫ ιA :=
        (RA_D.toBase_app (op T) w).symm.trans hw
      have hobj_eq : obj.snd = ⟨⟨v ≫ ιA⟩⟩ := ULift.ext (Discrete.ext hsnd)
      have hiso : obj.fst.obj ≅ ((bA.vcomp gC).app ⟨op T⟩).toFunctor.obj ⟨⟨v ≫ ιA⟩⟩ :=
        obj.iso ≪≫ eqToIso (congrArg ((bA.vcomp gC).app ⟨op T⟩).toFunctor.obj hobj_eq)
      have := D.W.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms ⟨op T⟩
      exact ((D.W.objects.prop ⟨op T⟩).prop_iff_of_iso hiso).mp obj.fst.property
    · intro hprop
      let obj : CategoricalPullback (D.W.objects.ι.app ⟨op T⟩).toFunctor
          ((bA.vcomp gC).app ⟨op T⟩).toFunctor :=
        { fst := ⟨((bA.vcomp gC).app ⟨op T⟩).toFunctor.obj ⟨⟨u⟩⟩, hprop⟩
          snd := ⟨⟨u⟩⟩
          iso := Iso.refl _ }
      let w : RA_D.space.obj (op T) := RA_D.pointOf obj
      have hw : RA_D.toBase.app (op T) w = u := by
        have h1 := RA_D.toBase_app (op T) w
        obtain ⟨eIso⟩ := (RA_D.pointOf_eq_iff).mp (SpaceRep.pointOf_objOf RA_D w)
        exact h1.trans (hom_eq (yoneda.obj πAU) eIso.hom.snd)
      let v : T ⟶ Z_A := eZA_D.inv.app (op T) w
      refine ⟨v, ?_⟩
      have h1 := congrArg (fun k : RA_D.space ⟶ yoneda.obj πAU => k.app (op T) w)
        (show eZA_D.inv ≫ yoneda.map ιA = RA_D.toBase by rw [← heZA_D, Iso.inv_hom_id_assoc])
      exact h1.trans hw
  have hZA_red : AlgebraicGeometry.IsReduced Z_A := by
    obtain ⟨bZA, -, hbZA⟩ := IntegralSubstack.fullSubstack_pullback_atlas
      (Z := ν.source) D.W.objects D.W.isStack (bA.vcomp gC) ιA RA_D eZA_D.symm heZA_D
    have hbZA_et : IsRepresentableWith (HoldsViaSome @Etale) bZA :=
      hbZA (HoldsViaSome @Etale) hbAgC_et
    obtain ⟨UD, pD, hpDE, hpDS⟩ := D.etaleAtlas_exists
    have : AlgebraicGeometry.IsReduced UD := D.etaleAtlases_reduced UD pD hpDE hpDS
    obtain ⟨RS, πS, hπSE⟩ := hpDE.2.2 Z_A bZA
    obtain ⟨RS₂, hRS₂S⟩ := hpDS.2.2 Z_A bZA
    have hS_surj : HoldsViaSome @Surjective RS.toBase :=
      (representation_invariance (P := HoldsViaSome @Surjective) (Or.inr (Or.inl rfl))
        RS₂ RS).mp hRS₂S
    have hπSS : Surjective (yoneda.preimage (πS.a ≫ RS.toBase)) :=
      (holdsViaSome_iff_holdsViaEvery (Or.inr (Or.inl rfl))
        RS.isAlgebraicSpace RS.toBase).mp hS_surj πS
    obtain ⟨RS', hRS'⟩ := hbZA_et.2.2 UD pD
    have hRS'Smooth : HoldsViaSome @Smooth RS'.toBase := by
      obtain ⟨π', hπ'⟩ := hRS'; refine ⟨π', ?_⟩; have := hπ'; infer_instance
    obtain ⟨O', hspace, -⟩ :=
      atlas_pair_common_smooth_refinement_chart_projection_swapped_representation pD bZA RS
    have hO'Smooth : HoldsViaSome @Smooth O'.toBase :=
      (representation_invariance (Or.inl rfl) RS' O').mp hRS'Smooth
    let eO : RS.space ≅ O'.space := eqToIso hspace.symm
    let π' : EtalePresentation O'.space :=
      ⟨πS.U, πS.a ≫ eO.hom, πS.isEtaleAtlas.comp_iso eO⟩
    have hπ'Smooth : Smooth (yoneda.preimage (π'.a ≫ O'.toBase)) :=
      (holdsViaSome_iff_holdsViaEvery (Or.inl rfl)
        O'.isAlgebraicSpace O'.toBase).mp hO'Smooth π'
    have : Etale (yoneda.preimage (πS.a ≫ RS.toBase)) := hπSE
    have : Surjective (yoneda.preimage (πS.a ≫ RS.toBase)) := hπSS
    have : AlgebraicGeometry.IsReduced πS.U :=
      Stacks.AlgebraicGeometry.isReduced_of_smooth (yoneda.preimage (π'.a ≫ O'.toBase))
    exact Stacks.AlgebraicGeometry.isReduced_of_flat_of_surjective
      (yoneda.preimage (πS.a ≫ RS.toBase))
  have hp0_mem : ∃ p0_A : Z_A, ιA p0_A = p0 := by
    have hpt : StackPoints.ofScheme (bA.vcomp gC) p0 = ηD := hx_eq_ηD p0 hcAp0
    have hmem : StackPoints.ofScheme (bA.vcomp gC) p0 ∈ Set.range D.W.pointsMap := by
      rw [hpt]; exact ⟨ηD', hηD'⟩
    obtain ⟨ξ, hξ⟩ := hmem
    obtain ⟨a_ξ, ha_ξ⟩ := StackPoints.exists_rep ξ
    let aA : StackFieldPoint ν.source.X.toSchPseudofunctor :=
      ⟨Spec (πAU.residueField p0), ⟨πAU.residueField p0, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        ((bA.vcomp gC).app ⟨op (Spec (πAU.residueField p0))⟩).toFunctor.obj
          ⟨⟨πAU.fromSpecResidueField p0⟩⟩⟩
    have hmk_aA : StackPoints.mk aA = StackPoints.ofScheme (bA.vcomp gC) p0 := by
      rw [StackPoints.ofScheme_eq_ofObj, StackPoints.ofObj_eq_quot_mk]
      refine (StackPoints.mk_eq_of_pullback_iso aA.isSpecOfField
        ⟨πAU.residueField p0, Field.toIsField _, ⟨Iso.refl _⟩⟩ aA.isSpecOfField
        (𝟙 _) (𝟙 _) ?_).trans (StackPoints.mk_eq_quot_mk _)
      exact (Cat.Hom.toNatIso (ν.source.X.toSchPseudofunctor.mapId _)).app _ ≪≫
        eqToIso (congrArg ((bA.vcomp gC).app ⟨op (Spec (πAU.residueField p0))⟩).toFunctor.obj
          (ULift.ext (Discrete.ext (Category.comp_id _).symm))) ≪≫
        (@asIso _ _ _ _
          (((bA.vcomp gC).naturality (πAU.fromSpecResidueField p0).op.toLoc).hom.toNatTrans.app
            (show ULift.{u + 1} (Discrete (πAU ⟶ πAU)) from ⟨⟨𝟙 πAU⟩⟩))
          (ν.source.X.isGroupoid _ |>.all_isIso _)) ≪≫
        (Cat.Hom.toNatIso (ν.source.X.toSchPseudofunctor.mapId _)).symm.app _
    have hmk_aξ : StackPoints.mk ⟨a_ξ.S, a_ξ.isSpecOfField, a_ξ.x.obj⟩ = D.W.pointsMap ξ := by
      rw [← ha_ξ, StackPoints.mk_eq_quot_mk, StackPoints.mk_eq_quot_mk]; rfl
    have hrel_eqv : Relation.EqvGen StackPoints.Rel
        aA ⟨a_ξ.S, a_ξ.isSpecOfField, a_ξ.x.obj⟩ :=
      StackPoints.mk_eq_mk.mp (hmk_aA.trans (hξ.symm.trans hmk_aξ.symm))
    obtain ⟨L_f, hLf, iL, jL, ⟨eL⟩⟩ := StackPoints.rel_iff.mp (StackPoints.eqvGen_rel_iff.mp hrel_eqv)
    have hobj_L : D.W.objects.prop ⟨op L_f⟩
        (((bA.vcomp gC).app ⟨op L_f⟩).toFunctor.obj ⟨⟨iL ≫ πAU.fromSpecResidueField p0⟩⟩) := by
      have hnat := ((bA.vcomp gC).naturality iL.op.toLoc).hom.toNatTrans.app
        (show ULift.{u + 1} (Discrete (Spec (πAU.residueField p0) ⟶ πAU)) from
          ⟨⟨πAU.fromSpecResidueField p0⟩⟩)
      have hiso1 : ((bA.vcomp gC).app ⟨op L_f⟩).toFunctor.obj
            ⟨⟨iL ≫ πAU.fromSpecResidueField p0⟩⟩ ≅
          (ν.source.X.toSchPseudofunctor.map iL.op.toLoc).toFunctor.obj aA.x :=
        @asIso _ _ _ _ hnat (ν.source.X.isGroupoid L_f |>.all_isIso _)
      have hiso2 : ((D.W.toStack.toSchPseudofunctor.map jL.op.toLoc).toFunctor.obj a_ξ.x).obj ≅
          ((bA.vcomp gC).app ⟨op L_f⟩).toFunctor.obj ⟨⟨iL ≫ πAU.fromSpecResidueField p0⟩⟩ :=
        eL.symm ≪≫ hiso1.symm
      have := D.W.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms ⟨op L_f⟩
      exact ((D.W.objects.prop ⟨op L_f⟩).prop_iff_of_iso hiso2).mp
        ((D.W.toStack.toSchPseudofunctor.map jL.op.toLoc).toFunctor.obj a_ξ.x).property
    obtain ⟨vL, hvL⟩ := (hZA_mem L_f (iL ≫ πAU.fromSpecResidueField p0)).mpr hobj_L
    obtain ⟨K_L, hKL, ⟨eLf⟩⟩ := hLf
    obtain ⟨I_L, hIL⟩ := @Ideal.exists_maximal K_L _ hKL.nontrivial
    let xL : L_f := eLf.inv.base ⟨I_L, hIL.isPrime⟩
    refine ⟨vL xL, ?_⟩
    have h1 : ιA (vL xL) = πAU.fromSpecResidueField p0 (iL xL) :=
      congrArg (fun f : L_f ⟶ πAU => f xL) hvL
    exact h1.trans (Scheme.fromSpecResidueField_apply p0 (iL xL))
  obtain ⟨p0_A, hp0_A⟩ := hp0_mem
  let ιASt : StackInGroupoids.Hom (schemeStack Z_A) (schemeStack πAU) :=
    ofPresheafHom (yoneda.map ιA)
  have hliftZA : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (w : (schemeStack Z_A).toSchPseudofunctor.obj T),
      D.W.objects.prop T (((ιASt.vcomp (bA.vcomp gC)).app T).toFunctor.obj w) := by
    intro T w; cases T with | mk T => cases T with | op T =>
    exact (hZA_mem T (w.down.as ≫ ιA)).mp ⟨w.down.as, rfl⟩
  let t_ZA : StackInGroupoids.Hom (schemeStack Z_A) D.W.toStack :=
    D.W.lift (ιASt.vcomp (bA.vcomp gC)) hliftZA
  have ht_ZA_comp : t_ZA.vcomp ιD_stack = ιASt.vcomp (bA.vcomp gC) :=
    D.W.lift_comp_inclusion _ hliftZA
  have : IsIso (ιA.residueFieldMap p0_A) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    refine ⟨(ιA.residueFieldMap p0_A).hom.injective, ?_⟩
    intro y
    obtain ⟨s, rfl⟩ := IsLocalRing.residue_surjective y
    obtain ⟨r, hr⟩ := AlgebraicGeometry.SurjectiveOnStalks.stalkMap_surjective ιA p0_A s
    refine ⟨IsLocalRing.residue _ r, ?_⟩
    change IsLocalRing.ResidueField.map (ιA.stalkMap p0_A).hom (IsLocalRing.residue _ r) = _
    rw [IsLocalRing.ResidueField.map_residue, hr]
  let e_πA_res : πAU.residueField (ιA p0_A) ≅ πAU.residueField p0 :=
    Scheme.residueFieldCongr hp0_A
  let u_F0_ZA : Spec (CommRingCat.of F₀) ⟶ Z_A :=
    Spec.map e_πA_res.hom ≫ Spec.map (asIso (ιA.residueFieldMap p0_A)).inv ≫
      Z_A.fromSpecResidueField p0_A
  have hu_F0_ZA_ιA : u_F0_ZA ≫ ιA = κ₀ ≫ ρA := by
    have hstep1 : Spec.map (asIso (ιA.residueFieldMap p0_A)).inv ≫
          Z_A.fromSpecResidueField p0_A ≫ ιA =
        πAU.fromSpecResidueField (ιA p0_A) := by
      rw [← ιA.SpecMap_residueFieldMap_fromSpecResidueField p0_A, ← Category.assoc,
        ← Spec.map_comp,
        show ιA.residueFieldMap p0_A ≫ (asIso (ιA.residueFieldMap p0_A)).inv = 𝟙 _ from
          IsIso.hom_inv_id _,
        Spec.map_id, Category.id_comp]
    have hstep2 : Spec.map e_πA_res.hom ≫ πAU.fromSpecResidueField (ιA p0_A) =
        πAU.fromSpecResidueField p0 :=
      Scheme.residueFieldCongr_fromSpecResidueField hp0_A
    change Spec.map e_πA_res.hom ≫ Spec.map (asIso (ιA.residueFieldMap p0_A)).inv ≫
        Z_A.fromSpecResidueField p0_A ≫ ιA = πAU.fromSpecResidueField p0
    rw [hstep1, hstep2]
  have hr₀_lift_cond : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (w : (schemeStack (Spec (CommRingCat.of F₀))).toSchPseudofunctor.obj T),
      D.W.objects.prop T (((r₀.vcomp gC).app T).toFunctor.obj w) := by
    intro T w; cases T with | mk T => cases T with | op T =>
    change D.W.objects.prop ⟨op T⟩
      (((bA.vcomp gC).app ⟨op T⟩).toFunctor.obj ⟨⟨(w.down.as ≫ κ₀) ≫ ρA⟩⟩)
    rw [Category.assoc]
    exact (hZA_mem T (w.down.as ≫ κ₀ ≫ ρA)).mp ⟨w.down.as ≫ u_F0_ZA, by
      rw [Category.assoc, hu_F0_ZA_ιA]⟩
  let rD : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F₀))) D.W.toStack :=
    D.W.lift (r₀.vcomp gC) hr₀_lift_cond
  have hrD_comp : rD.vcomp ιD_stack = r₀.vcomp gC :=
    D.W.lift_comp_inclusion _ hr₀_lift_cond
  have hrD_gen : @closure (dmFiniteTypeProperStacks.points D.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology D.W.toStack)
      {StackPoints.ofScheme rD xF} = Set.univ := by
    have hpt : StackPoints.ofScheme rD xF = ηD' := by
      apply ClosedSubstack.pointsMap_injective D.W
      rw [hηD', ClosedSubstack.pointsMap_ofScheme ν.source D.W _ rD xF]
      have hrD_comp' : rD.vcomp (ClosedSubstack.inclusionOver ν.source D.W).left = r₀.vcomp gC :=
        hrD_comp
      rw [hrD_comp']
      have hr0_def : r₀ = (Pseudofunctor.ofPresheafMap (yoneda.map κ₀)).vcomp tA := rfl
      have htA_def : tA = (Pseudofunctor.ofPresheafMap (yoneda.map ρA)).vcomp bA := rfl
      have hstep : StackPoints.ofScheme (r₀.vcomp gC) xF =
          StackPoints.ofScheme (bA.vcomp gC) p0 := by
        rw [← stackPointsMap_ofScheme_comp r₀ gC xF, hr0_def, StackPoints.ofScheme_precomp,
          htA_def, StackPoints.ofScheme_precomp, stackPointsMap_ofScheme_comp]
        have h2 : ρA (κ₀ xF) = p0 := by
          change πAU.fromSpecResidueField p0 xF = p0
          exact Scheme.fromSpecResidueField_apply p0 xF
        rw [h2]
      exact hstep.trans (hx_eq_ηD p0 hcAp0)
    rw [hpt]; exact hηD'_gen
  exact ⟨Z_A, ιA, inferInstance, hZA_red, t_ZA, u_F0_ZA, rD, hZA_mem, ht_ZA_comp, hu_F0_ZA_ιA,
    hr₀_lift_cond, hrD_comp, hrD_gen⟩

/-- Step C1b: Factor `rD : Spec F₀ ⟶ D.W.toStack` through `A_D` and build `φ_A, cA_stalk, φ_κF,
ψ_A, φ_LF` with all compatibility identities over `K₁`. -/
private theorem chart_divisor_za_factor
    {K : Type u} [Field K] {X : StackOver (Spec (CommRingCat.of K))}
    {W : IntegralClosedSubstack X} (ν : normalizationDatum X W)
    (M : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (π : StackOver.Hom ν.source (StackOver.ofAlgSpace M))
    (D : IntegralClosedSubstack ν.source)
    (V₁ : IntegralClosedSubstack (StackOver.ofAlgSpace M))
    (r : StackOver.Hom (D.W.toStackOver ν.source)
      (V₁.W.toStackOver (StackOver.ofAlgSpace M)))
    (hmod₁ : Nonempty (((show D.W.toStack.toSchPseudofunctor ⟶
        V₁.W.toStack.toSchPseudofunctor from r.left) ≫
        (show V₁.W.toStack.toSchPseudofunctor ⟶
          (StackOver.ofAlgSpace M).X.toSchPseudofunctor from
          (V₁.W.inclusionOver (StackOver.ofAlgSpace M)).left)) ≅
      (show D.W.toStack.toSchPseudofunctor ⟶ ν.source.X.toSchPseudofunctor from
        (D.W.inclusionOver ν.source).left) ≫
        (show ν.source.X.toSchPseudofunctor ⟶
          (StackOver.ofAlgSpace M).X.toSchPseudofunctor from π.left)))
    (Wloc : StackInGroupoids.{u})
    (gC : StackInGroupoids.Hom Wloc ν.source.X)
    (U0 : Scheme.{u}) (w0 : StackInGroupoids.Hom Wloc (schemeStack U0))
    (NC : AlgSpace.{u})
    (πC : StackInGroupoids.Hom ν.source.X (ofAlgSpace NC))
    (eM : NC ≅ M.left)
    (heM : πC.vcomp (ofPresheafHom eM.hom.hom) = π.left)
    (fC : AlgSpace.ofScheme.obj U0 ⟶ NC)
    (hcommC : Nonempty (Pseudofunctor.StrongTrans.Modification
      (gC.vcomp πC) (w0.vcomp (ofPresheafHom fC.hom))))
    (πAU : Scheme.{u})
    (bA : StackInGroupoids.Hom (schemeStack πAU) Wloc)
    (cA : πAU ⟶ U0) (hcA : cA = yoneda.preimage (homOfStrongTrans (bA.vcomp w0)))
    (u0 : U0)
    [IsDomain (U0.presheaf.stalk u0)] [IsDiscreteValuationRing (U0.presheaf.stalk u0)]
    (p0 : πAU) (hcAp0 : cA p0 = u0)
    [IsDomain (πAU.presheaf.stalk p0)] [IsDiscreteValuationRing (πAU.presheaf.stalk p0)]
    (A_D B_V : Scheme.{u}) (g_DV : A_D ⟶ B_V)
    [AlgebraicGeometry.IsIntegral A_D] [AlgebraicGeometry.IsIntegral B_V]
    [IsDominant g_DV] [IsAffine A_D] [Nonempty A_D] [IsAffine B_V] [Nonempty B_V]
    (f_DV : (selectedCoarseDenseAffineOpen ν.source D).1.left.obj ⟶
      (selectedCoarseDenseAffineOpen (StackOver.ofAlgSpace M) V₁).1.left.obj)
    (jA : yoneda.obj A_D ⟶ (selectedCoarseDenseAffineOpen ν.source D).1.left.obj)
    (jB : yoneda.obj B_V ⟶ (selectedCoarseDenseAffineOpen (StackOver.ofAlgSpace M) V₁).1.left.obj)
    (ιV_MV : (selectedCoarseDenseAffineOpen (StackOver.ofAlgSpace M) V₁).1.left.obj ⟶ M.left.obj)
    (ψ : B_V.functionField →+* IsLocalRing.ResidueField (U0.presheaf.stalk u0))
    (hMono_MV : Mono ιV_MV)
    (hπV_eq : (selectedCoarseDenseAffineOpen (StackOver.ofAlgSpace M) V₁).2.1.left.vcomp
        (ofPresheafHom ιV_MV) = (V₁.W.inclusionOver (StackOver.ofAlgSpace M)).left)
    (hf_mod : Nonempty (Pseudofunctor.StrongTrans.Modification
      ((selectedCoarseDenseAffineOpen ν.source D).2.1.left.vcomp (ofPresheafHom f_DV))
      (r.left.vcomp (selectedCoarseDenseAffineOpen (StackOver.ofAlgSpace M) V₁).2.1.left)))
    (hjA_open : MorphismProperty.presheaf @IsOpenImmersion jA)
    (hjA_dense : DenseRange (Points.map jA))
    (hjB_open : MorphismProperty.presheaf @IsOpenImmersion jB)
    (hg_compat : yoneda.map g_DV ≫ jB = jA ≫ f_DV)
    (hψ_compat : yoneda.map (Spec.map (CommRingCat.ofHom ψ) ≫
        B_V.fromSpecStalk (genericPoint B_V)) ≫ jB ≫ ιV_MV =
      yoneda.map (Spec.map (CommRingCat.ofHom (IsLocalRing.residue (U0.presheaf.stalk u0))) ≫
        U0.fromSpecStalk u0) ≫ (fC.hom ≫ eM.hom.hom))
    (rD : StackInGroupoids.Hom
      (schemeStack (Spec (CommRingCat.of (IsLocalRing.ResidueField (πAU.presheaf.stalk p0)))))
      D.W.toStack)
    (hrD_comp :
      let A := πAU.presheaf.stalk p0
      let F₀ := IsLocalRing.ResidueField A
      let κ₀ : Spec (CommRingCat.of F₀) ⟶ Spec A :=
        Spec.map (CommRingCat.ofHom (IsLocalRing.residue A))
      let r₀ : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F₀))) Wloc :=
        (HodgeAtoms.schemeStackMap κ₀).vcomp
          ((HodgeAtoms.schemeStackMap (πAU.fromSpecStalk p0)).vcomp bA)
      rD.vcomp (D.W.inclusionOver ν.source).left = r₀.vcomp gC)
    (hrD_gen : @closure (dmFiniteTypeProperStacks.points D.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology D.W.toStack)
      {StackPoints.ofScheme rD (IsLocalRing.closedPoint (IsLocalRing.ResidueField (πAU.presheaf.stalk p0)))} =
        Set.univ) :
    let R := U0.presheaf.stalk u0
    let κ := IsLocalRing.ResidueField R
    let A := πAU.presheaf.stalk p0
    let F₀ := IsLocalRing.ResidueField A
    let ρA : Spec A ⟶ πAU := πAU.fromSpecStalk p0
    let κ₀ : Spec (CommRingCat.of F₀) ⟶ Spec A :=
      Spec.map (CommRingCat.ofHom (IsLocalRing.residue A))
    letI : Algebra B_V.functionField A_D.functionField :=
      (AlgebraicGeometry.Scheme.Hom.functionFieldMap g_DV).hom.toAlgebra
    letI : Algebra B_V.functionField κ := ψ.toAlgebra
    let L := TensorProduct B_V.functionField κ A_D.functionField
    ∃ (φ_A : Spec (CommRingCat.of F₀) ⟶ A_D)
      (cA_stalk : R ⟶ A)
      (φ_κF : κ →+* F₀)
      (ψ_A : A_D.functionField →+* F₀)
      (φ_LF : L →+* F₀),
      φ_A (IsLocalRing.closedPoint F₀) = genericPoint A_D ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (rD.vcomp (selectedCoarseDenseAffineOpen ν.source D).2.1.left)
        (ofPresheafHom (yoneda.map φ_A ≫ jA))) ∧
      yoneda.map φ_A ≫ jA =
        homOfStrongTrans (rD.vcomp (selectedCoarseDenseAffineOpen ν.source D).2.1.left) ∧
      ψ_A.comp (algebraMap Γ(A_D, ⊤) A_D.functionField) =
        (Scheme.ΓSpecIso (CommRingCat.of F₀)).hom.hom.comp φ_A.appTop.hom ∧
      Spec.map (CommRingCat.ofHom ψ_A) ≫ A_D.fromSpecStalk (genericPoint A_D) = φ_A ∧
      ρA ≫ cA = Spec.map cA_stalk ≫ U0.fromSpecStalk u0 ∧
      Spec.map (CommRingCat.ofHom φ_κF) ≫
        Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)) ≫ U0.fromSpecStalk u0 =
        κ₀ ≫ ρA ≫ cA ∧
      (∀ r : R, φ_κF (IsLocalRing.residue R r) = IsLocalRing.residue A (cA_stalk.hom r)) ∧
      (∀ (x : κ) (y : A_D.functionField),
        φ_LF (x ⊗ₜ[B_V.functionField] y) = φ_κF x * ψ_A y) := by
  classical
  let R : CommRingCat.{u} := U0.presheaf.stalk u0
  let κ : Type u := IsLocalRing.ResidueField R
  let ρR : Spec R ⟶ U0 := U0.fromSpecStalk u0
  let A : CommRingCat.{u} := πAU.presheaf.stalk p0
  let F₀ : Type u := IsLocalRing.ResidueField A
  let ρA : Spec A ⟶ πAU := πAU.fromSpecStalk p0
  let κ₀ : Spec (CommRingCat.of F₀) ⟶ Spec A :=
    Spec.map (CommRingCat.ofHom (IsLocalRing.residue A))
  let xF : Spec (CommRingCat.of F₀) := IsLocalRing.closedPoint F₀
  let r₀ : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F₀))) Wloc :=
    (HodgeAtoms.schemeStackMap κ₀).vcomp ((HodgeAtoms.schemeStackMap ρA).vcomp bA)
  let m0 : yoneda.obj U0 ⟶ M.left.obj := fC.hom ≫ eM.hom.hom
  let M_D : AlgSpace.{u} := (selectedCoarseDenseAffineOpen ν.source D).1.left
  let π_D : StackInGroupoids.Hom D.W.toStack (ofAlgSpace M_D) :=
    (selectedCoarseDenseAffineOpen ν.source D).2.1.left
  let M_V : AlgSpace.{u} := (selectedCoarseDenseAffineOpen (StackOver.ofAlgSpace M) V₁).1.left
  let π_V : StackInGroupoids.Hom V₁.W.toStack (ofAlgSpace M_V) :=
    (selectedCoarseDenseAffineOpen (StackOver.ofAlgSpace M) V₁).2.1.left
  let K₁ : CommRingCat.{u} := B_V.functionField
  let K₂ : CommRingCat.{u} := A_D.functionField
  let _ : Algebra K₁ K₂ := (AlgebraicGeometry.Scheme.Hom.functionFieldMap g_DV).hom.toAlgebra
  let _ : Algebra K₁ κ := ψ.toAlgebra
  let L : Type u := TensorProduct K₁ κ K₂
  obtain ⟨φ_A, hφ_A_pt, hφ_A_mod⟩ :=
    genericChart_coarse_factorisation D A_D jA hjA_open hjA_dense inferInstance F₀ rD hrD_gen
  have hφ_A_eq : yoneda.map φ_A ≫ jA = homOfStrongTrans (rD.vcomp π_D) := by
    have h1 := strongTrans_eq_of_modification_ofAlgSpace hφ_A_mod
    ext T t; cases T with | op T =>
    exact congrArg (fun k : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F₀)))
        (ofAlgSpace M_D) => pt M_D.obj ((k.app ⟨op T⟩).toFunctor.obj ⟨⟨t⟩⟩)) h1.symm
  have : IsFractionRing Γ(A_D, ⊤) K₂ :=
    AlgebraicGeometry.functionField_isFractionRing_of_isAffineOpen A_D ⊤ (isAffineOpen_top A_D)
  have : IsFractionRing Γ(B_V, ⊤) K₁ :=
    AlgebraicGeometry.functionField_isFractionRing_of_isAffineOpen B_V ⊤ (isAffineOpen_top B_V)
  let gA : Γ(A_D, ⊤) →+* F₀ :=
    (Scheme.ΓSpecIso (CommRingCat.of F₀)).hom.hom.comp φ_A.appTop.hom
  have hφA_unit : ∀ a : nonZeroDivisors Γ(A_D, ⊤), IsUnit (gA a.1) := by
    intro a
    rw [isUnit_iff_ne_zero]
    intro h0
    have hpt : Spec.map φ_A.appTop ((Spec (CommRingCat.of F₀)).isoSpec.hom xF) =
        A_D.isoSpec.hom (φ_A xF) :=
      congrArg (fun f : Spec (CommRingCat.of F₀) ⟶ Spec Γ(A_D, ⊤) => f xF)
        (Scheme.isoSpec_hom_naturality φ_A)
    have ha_zero : a.1 = 0 := by
      have hmem : a.1 ∈ (Spec.map φ_A.appTop ((Spec (CommRingCat.of F₀)).isoSpec.hom xF)).asIdeal := by
        change φ_A.appTop.hom a.1 ∈ ((Spec (CommRingCat.of F₀)).isoSpec.hom xF).asIdeal
        have hEq0 : φ_A.appTop.hom a.1 = 0 :=
          ((ConcreteCategory.isIso_iff_bijective (Scheme.ΓSpecIso (CommRingCat.of F₀)).hom).mp
            inferInstance).1 (h0.trans (map_zero _).symm)
        rw [hEq0]; exact Ideal.zero_mem _
      rw [hpt, hφ_A_pt, Stacks.AlgebraicGeometry.isoSpec_genericPoint A_D,
        AlgebraicGeometry.genericPoint_eq_bot_of_affine, PrimeSpectrum.asIdeal_bot] at hmem
      exact Ideal.mem_bot.mp hmem
    exact (nonZeroDivisors.ne_zero a.2) ha_zero
  let ψ_A : K₂ →+* F₀ := IsLocalization.lift (S := K₂) hφA_unit
  let ψ_AHom : K₂ ⟶ CommRingCat.of F₀ := CommRingCat.ofHom ψ_A
  have hψ_A_comp : ψ_A.comp (algebraMap Γ(A_D, ⊤) K₂) = gA :=
    IsLocalization.lift_comp hφA_unit
  have hSpec_φA : Spec.map ψ_AHom ≫ A_D.fromSpecStalk (genericPoint A_D) = φ_A := by
    apply (cancel_mono A_D.isoSpec.hom).mp
    rw [Category.assoc, fromSpecStalk_genericPoint_isoSpec A_D, ← Spec.map_comp,
      ← Scheme.isoSpec_hom_naturality φ_A]
    have hSpecHom : (Spec (CommRingCat.of F₀)).isoSpec.hom =
        Spec.map (Scheme.ΓSpecIso (CommRingCat.of F₀)).hom := by
      apply (cancel_mono (Spec (CommRingCat.of F₀)).isoSpec.inv).mp
      rw [Iso.hom_inv_id, Scheme.isoSpec_Spec_inv, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id]
    rw [hSpecHom, ← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext hψ_A_comp
  let cA_stalk : R ⟶ A :=
    (U0.presheaf.stalkCongr (Inseparable.of_eq hcAp0.symm)).hom ≫ cA.stalkMap p0
  have : IsLocalHom cA_stalk.hom := by
    have : IsLocalHom (cA.stalkMap p0).hom := cA.toLRSHom.prop p0
    have : IsLocalHom (U0.presheaf.stalkCongr (Inseparable.of_eq hcAp0.symm)).hom.hom := by
      refine ⟨fun a ha => ?_⟩
      have h1 : (U0.presheaf.stalkCongr (Inseparable.of_eq hcAp0.symm)).inv.hom
          ((U0.presheaf.stalkCongr (Inseparable.of_eq hcAp0.symm)).hom.hom a) = a :=
        congrArg (fun k : R ⟶ R => k.hom a)
          (U0.presheaf.stalkCongr (Inseparable.of_eq hcAp0.symm)).hom_inv_id
      obtain ⟨u, hu⟩ := ha
      let fInv := (U0.presheaf.stalkCongr (Inseparable.of_eq hcAp0.symm)).inv.hom
      refine ⟨⟨fInv u.1, fInv u.2, by rw [← map_mul, u.3, map_one],
        by rw [← map_mul, u.4, map_one]⟩, ?_⟩
      change fInv u.1 = a
      rw [hu]; exact h1
    exact ⟨fun a ha => isUnit_of_map_unit
      (U0.presheaf.stalkCongr (Inseparable.of_eq hcAp0.symm)).hom.hom a
      (isUnit_of_map_unit (cA.stalkMap p0).hom _ ha)⟩
  let φ_κF : κ →+* F₀ := IsLocalRing.ResidueField.map cA_stalk.hom
  have hSpec_cA : ρA ≫ cA = Spec.map cA_stalk ≫ ρR := by
    have h1 := Scheme.SpecMap_stalkMap_fromSpecStalk (f := cA) (x := p0)
    have h2 : Spec.map (U0.presheaf.stalkCongr (Inseparable.of_eq hcAp0.symm)).hom ≫
        U0.fromSpecStalk u0 = U0.fromSpecStalk (cA p0) := by
      rw [TopCat.Presheaf.stalkCongr_hom]
      exact Scheme.SpecMap_stalkSpecializes_fromSpecStalk (Inseparable.of_eq hcAp0).specializes
    rw [Spec.map_comp, Category.assoc, h2, h1]
  have hSpec_κF : Spec.map (CommRingCat.ofHom φ_κF) ≫
        Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)) ≫ ρR =
      κ₀ ≫ ρA ≫ cA := by
    rw [hSpec_cA, ← Category.assoc, ← Category.assoc, ← Spec.map_comp]
    change Spec.map _ ≫ ρR = (Spec.map (CommRingCat.ofHom (IsLocalRing.residue A)) ≫
      Spec.map cA_stalk) ≫ ρR
    rw [← Spec.map_comp]
    exact congrArg (Spec.map · ≫ ρR)
      (CommRingCat.hom_ext (RingHom.ext fun r => IsLocalRing.ResidueField.map_residue cA_stalk.hom r))
  have hr₀_w0 : homOfStrongTrans (r₀.vcomp w0) = yoneda.map (κ₀ ≫ ρA ≫ cA) := by
    ext T x; cases T with | op T =>
    change pt (yoneda.obj U0) ((w0.app ⟨op T⟩).toFunctor.obj
      ((bA.app ⟨op T⟩).toFunctor.obj ⟨⟨(x ≫ κ₀) ≫ ρA⟩⟩)) = _
    rw [hnatU0_aux w0 bA _, ← hcA]; simp only [Category.assoc]; rfl
  have : Mono jB :=
    MorphismProperty.presheaf_mono_of_le IsOpenImmersion.le_monomorphisms hjB_open
  have : Mono (jB ≫ ιV_MV) := mono_comp jB ιV_MV
  have hψ_A_K1 : ψ_A.comp (AlgebraicGeometry.Scheme.Hom.functionFieldMap g_DV).hom =
      φ_κF.comp ψ := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors Γ(B_V, ⊤))
    let fLA_hom : K₁ ⟶ CommRingCat.of F₀ := AlgebraicGeometry.Scheme.Hom.functionFieldMap g_DV ≫ ψ_AHom
    let fRA_hom : K₁ ⟶ CommRingCat.of F₀ := CommRingCat.ofHom ψ ≫ CommRingCat.ofHom φ_κF
    have hSpec_eq : Spec.map fLA_hom ≫ B_V.fromSpecStalk (genericPoint B_V) =
        Spec.map fRA_hom ≫ B_V.fromSpecStalk (genericPoint B_V) := by
      apply yoneda.map_injective
      apply (cancel_mono (jB ≫ ιV_MV)).mp
      have hL : yoneda.map (Spec.map fLA_hom ≫ B_V.fromSpecStalk (genericPoint B_V)) ≫ jB ≫ ιV_MV =
          yoneda.map (κ₀ ≫ ρA ≫ cA) ≫ m0 := by
        calc yoneda.map (Spec.map fLA_hom ≫ B_V.fromSpecStalk (genericPoint B_V)) ≫ jB ≫ ιV_MV
            = yoneda.map (Spec.map ψ_AHom ≫
                (Spec.map (AlgebraicGeometry.Scheme.Hom.functionFieldMap g_DV) ≫
                  B_V.fromSpecStalk (genericPoint B_V))) ≫ jB ≫ ιV_MV := by
              rw [show Spec.map fLA_hom = Spec.map ψ_AHom ≫
                Spec.map (AlgebraicGeometry.Scheme.Hom.functionFieldMap g_DV) from Spec.map_comp _ _,
                Category.assoc]
          _ = yoneda.map (φ_A ≫ g_DV) ≫ jB ≫ ιV_MV := by
              rw [Scheme.Hom.SpecMap_functionFieldMap_fromSpecStalk g_DV,
                ← Category.assoc (Spec.map ψ_AHom), hSpec_φA]
          _ = (yoneda.map φ_A ≫ jA) ≫ f_DV ≫ ιV_MV := by
              rw [Functor.map_comp, Category.assoc, ← Category.assoc (yoneda.map g_DV), hg_compat]
              simp only [Category.assoc]
          _ = homOfStrongTrans (rD.vcomp π_D) ≫ f_DV ≫ ιV_MV := by rw [hφ_A_eq]
          _ = homOfStrongTrans (r₀.vcomp w0) ≫ m0 :=
              hD_to_M_aux ν M π D V₁ r hmod₁ gC w0 NC πC eM heM fC hcommC M_D M_V π_D π_V
                f_DV ιV_MV hπV_eq hf_mod rD r₀ hrD_comp
          _ = yoneda.map (κ₀ ≫ ρA ≫ cA) ≫ m0 := by rw [hr₀_w0]
      have hR : yoneda.map (Spec.map fRA_hom ≫ B_V.fromSpecStalk (genericPoint B_V)) ≫ jB ≫ ιV_MV =
          yoneda.map (κ₀ ≫ ρA ≫ cA) ≫ m0 := by
        calc yoneda.map (Spec.map fRA_hom ≫ B_V.fromSpecStalk (genericPoint B_V)) ≫ jB ≫ ιV_MV
            = yoneda.map (Spec.map (CommRingCat.ofHom φ_κF)) ≫
                (yoneda.map (Spec.map (CommRingCat.ofHom ψ) ≫
                  B_V.fromSpecStalk (genericPoint B_V)) ≫ jB ≫ ιV_MV) := by
              rw [show Spec.map fRA_hom = Spec.map (CommRingCat.ofHom φ_κF) ≫
                Spec.map (CommRingCat.ofHom ψ) from Spec.map_comp _ _,
                Category.assoc, Functor.map_comp, Category.assoc]
          _ = yoneda.map (Spec.map (CommRingCat.ofHom φ_κF) ≫
                Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)) ≫ ρR) ≫ m0 := by
              rw [hψ_compat, ← Category.assoc, ← Functor.map_comp]
          _ = yoneda.map (κ₀ ≫ ρA ≫ cA) ≫ m0 := by rw [hSpec_κF]
      exact hL.trans hR.symm
    have hSpec_top : Spec.map (B_V.presheaf.germ ⊤ (genericPoint B_V) trivial ≫ fLA_hom) =
        Spec.map (B_V.presheaf.germ ⊤ (genericPoint B_V) trivial ≫ fRA_hom) := by
      have h := congrArg (fun f : Spec (CommRingCat.of F₀) ⟶ B_V => f ≫ B_V.isoSpec.hom) hSpec_eq
      simpa only [Category.assoc, fromSpecStalk_genericPoint_isoSpec B_V, ← Spec.map_comp] using h
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective hSpec_top)
  let _ : Algebra κ F₀ := φ_κF.toAlgebra
  let _ : Algebra K₁ F₀ := (φ_κF.comp ψ).toAlgebra
  have : IsScalarTower K₁ κ F₀ := IsScalarTower.of_algebraMap_eq' rfl
  let f_κ_F0 : κ →ₐ[κ] F₀ := Algebra.ofId κ F₀
  let g_K2_F0 : K₂ →ₐ[K₁] F₀ :=
    { toRingHom := ψ_A
      commutes' := fun x => RingHom.congr_fun hψ_A_K1 x }
  let φ_LF_alg : L →ₐ[κ] F₀ :=
    Algebra.TensorProduct.lift f_κ_F0 g_K2_F0 (fun _ _ => Commute.all _ _)
  refine ⟨φ_A, cA_stalk, φ_κF, ψ_A, φ_LF_alg.toRingHom,
    hφ_A_pt, hφ_A_mod, hφ_A_eq, hψ_A_comp, hSpec_φA, hSpec_cA, hSpec_κF,
    fun r => IsLocalRing.ResidueField.map_residue cA_stalk.hom r, fun x y => ?_⟩
  change φ_LF_alg (x ⊗ₜ[K₁] y) = φ_κF x * ψ_A y
  rw [Algebra.TensorProduct.lift_tmul]; rfl

/-- Step C2: Base-change `RA_fib` to `Spec F₀`, upgrade to `R_ZD : SpaceRep a_ZD r₀`, and
construct `k_L : T₀ ⟶ Limits.pullback s_ZD φ_L` with its finrank identities. -/
private theorem chart_divisor_spaceRep_zd
    {K : Type u} [Field K] {X : StackOver (Spec (CommRingCat.of K))}
    {W : IntegralClosedSubstack X} (ν : normalizationDatum X W)
    (D : IntegralClosedSubstack ν.source)
    (Wloc : StackInGroupoids.{u})
    (gC : StackInGroupoids.Hom Wloc ν.source.X)
    (U0 V0 : Scheme.{u}) (v0 : StackInGroupoids.Hom (schemeStack V0) Wloc)
    (w0 : StackInGroupoids.Hom Wloc (schemeStack U0))
    (q0 : V0 ⟶ U0) (hq0 : q0 = yoneda.preimage (homOfStrongTrans (v0.vcomp w0)))
    [IsFinite q0]
    (πAU : Scheme.{u})
    (bA : StackInGroupoids.Hom (schemeStack πAU) Wloc)
    (cA : πAU ⟶ U0) (hcA : cA = yoneda.preimage (homOfStrongTrans (bA.vcomp w0)))
    (u0 : U0)
    [IsDomain (U0.presheaf.stalk u0)] [IsDiscreteValuationRing (U0.presheaf.stalk u0)]
    (Z_D : Scheme.{u}) [IsAffine Z_D]
    (ιD : Z_D ⟶ Limits.pullback q0 (U0.fromSpecStalk u0))
    [AlgebraicGeometry.IsClosedImmersion ιD]
    (hZD_mem : ∀ (T : Scheme.{u}) (u : T ⟶ Limits.pullback q0 (U0.fromSpecStalk u0)),
      (∃ v : T ⟶ Z_D, v ≫ ιD = u) ↔
        D.W.objects.prop ⟨op T⟩
          (((v0.vcomp gC).app ⟨op T⟩).toFunctor.obj
            ⟨⟨u ≫ Limits.pullback.fst q0 (U0.fromSpecStalk u0)⟩⟩))
    (hMaxKer : IsLocalRing.maximalIdeal (U0.presheaf.stalk u0) ≤
      RingHom.ker (((Scheme.ΓSpecIso (U0.presheaf.stalk u0)).inv ≫
        (Limits.pullback.snd q0 (U0.fromSpecStalk u0)).appTop ≫ ιD.appTop).hom))
    (p0 : πAU)
    [IsDomain (πAU.presheaf.stalk p0)] [IsDiscreteValuationRing (πAU.presheaf.stalk p0)]
    (RA_fib : SpaceRep v0 ((HodgeAtoms.schemeStackMap (πAU.fromSpecStalk p0)).vcomp bA))
    (ZA : Scheme.{u}) (eZA : yoneda.obj ZA ≅ RA_fib.space)
    (pA : ZA ⟶ Spec (πAU.presheaf.stalk p0))
    (hpA : eZA.hom ≫ RA_fib.toBase = yoneda.map pA)
    [IsFinite pA] [Flat pA]
    (A_D B_V : Scheme.{u}) (g_DV : A_D ⟶ B_V)
    [AlgebraicGeometry.IsIntegral A_D] [AlgebraicGeometry.IsIntegral B_V]
    [IsDominant g_DV] [IsAffine A_D] [Nonempty A_D] [IsAffine B_V] [Nonempty B_V]
    (jA : yoneda.obj A_D ⟶ (selectedCoarseDenseAffineOpen ν.source D).1.left.obj)
    (hjA_open : MorphismProperty.presheaf @IsOpenImmersion jA)
    (ψ : B_V.functionField →+* IsLocalRing.ResidueField (U0.presheaf.stalk u0))
    (hFieldL :
      letI : Algebra B_V.functionField A_D.functionField :=
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap g_DV).hom.toAlgebra
      letI : Algebra B_V.functionField (IsLocalRing.ResidueField (U0.presheaf.stalk u0)) :=
        ψ.toAlgebra
      IsField (TensorProduct B_V.functionField (IsLocalRing.ResidueField (U0.presheaf.stalk u0))
        A_D.functionField))
    (t_ZD : StackInGroupoids.Hom (schemeStack Z_D) D.W.toStack)
    (h_ZD : Z_D ⟶ A_D)
    (ψ₂ : A_D.functionField →+* Γ(Z_D, ⊤))
    (φL_ZD :
      letI : Algebra B_V.functionField A_D.functionField :=
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap g_DV).hom.toAlgebra
      letI : Algebra B_V.functionField (IsLocalRing.ResidueField (U0.presheaf.stalk u0)) :=
        ψ.toAlgebra
      TensorProduct B_V.functionField (IsLocalRing.ResidueField (U0.presheaf.stalk u0))
        A_D.functionField →+* Γ(Z_D, ⊤))
    (ht_ZD_comp : t_ZD.vcomp (D.W.inclusionOver ν.source).left =
      ((HodgeAtoms.schemeStackMap (ιD ≫ Limits.pullback.fst q0 (U0.fromSpecStalk u0))).vcomp v0).vcomp gC)
    (hh_ZD_jA : yoneda.map h_ZD ≫ jA =
      homOfStrongTrans (t_ZD.vcomp (selectedCoarseDenseAffineOpen ν.source D).2.1.left))
    (hψ₂_comp : ψ₂.comp (algebraMap Γ(A_D, ⊤) A_D.functionField) = h_ZD.appTop.hom)
    (hφL_ZD_tmul :
      letI : Algebra B_V.functionField A_D.functionField :=
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap g_DV).hom.toAlgebra
      letI : Algebra B_V.functionField (IsLocalRing.ResidueField (U0.presheaf.stalk u0)) :=
        ψ.toAlgebra
      ∀ (x : IsLocalRing.ResidueField (U0.presheaf.stalk u0)) (y : A_D.functionField),
        φL_ZD (x ⊗ₜ[B_V.functionField] y) =
          Ideal.Quotient.lift (IsLocalRing.maximalIdeal (U0.presheaf.stalk u0))
            ((Scheme.ΓSpecIso (U0.presheaf.stalk u0)).inv ≫
              (Limits.pullback.snd q0 (U0.fromSpecStalk u0)).appTop ≫ ιD.appTop).hom
            (fun r hr => RingHom.mem_ker.mp (hMaxKer hr)) x * ψ₂ y)
    (hFinL :
      letI : Algebra B_V.functionField A_D.functionField :=
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap g_DV).hom.toAlgebra
      letI : Algebra B_V.functionField (IsLocalRing.ResidueField (U0.presheaf.stalk u0)) :=
        ψ.toAlgebra
      letI : Algebra (TensorProduct B_V.functionField
          (IsLocalRing.ResidueField (U0.presheaf.stalk u0)) A_D.functionField) Γ(Z_D, ⊤) :=
        φL_ZD.toAlgebra
      Module.Finite (TensorProduct B_V.functionField
        (IsLocalRing.ResidueField (U0.presheaf.stalk u0)) A_D.functionField) Γ(Z_D, ⊤))
    (rD : StackInGroupoids.Hom
      (schemeStack (Spec (CommRingCat.of (IsLocalRing.ResidueField (πAU.presheaf.stalk p0)))))
      D.W.toStack)
    (φ_A : Spec (CommRingCat.of (IsLocalRing.ResidueField (πAU.presheaf.stalk p0))) ⟶ A_D)
    (cA_stalk : U0.presheaf.stalk u0 ⟶ πAU.presheaf.stalk p0)
    (φ_κF : IsLocalRing.ResidueField (U0.presheaf.stalk u0) →+*
      IsLocalRing.ResidueField (πAU.presheaf.stalk p0))
    (ψ_A : A_D.functionField →+* IsLocalRing.ResidueField (πAU.presheaf.stalk p0))
    (φ_LF :
      letI : Algebra B_V.functionField A_D.functionField :=
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap g_DV).hom.toAlgebra
      letI : Algebra B_V.functionField (IsLocalRing.ResidueField (U0.presheaf.stalk u0)) :=
        ψ.toAlgebra
      TensorProduct B_V.functionField (IsLocalRing.ResidueField (U0.presheaf.stalk u0))
        A_D.functionField →+* IsLocalRing.ResidueField (πAU.presheaf.stalk p0))
    (hr₀_lift_cond :
      let A := πAU.presheaf.stalk p0
      let F₀ := IsLocalRing.ResidueField A
      let κ₀ : Spec (CommRingCat.of F₀) ⟶ Spec A :=
        Spec.map (CommRingCat.ofHom (IsLocalRing.residue A))
      let r₀ : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F₀))) Wloc :=
        (HodgeAtoms.schemeStackMap κ₀).vcomp
          ((HodgeAtoms.schemeStackMap (πAU.fromSpecStalk p0)).vcomp bA)
      ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
        (w : (schemeStack (Spec (CommRingCat.of F₀))).toSchPseudofunctor.obj T),
        D.W.objects.prop T (((r₀.vcomp gC).app T).toFunctor.obj w))
    (hrD_comp :
      let A := πAU.presheaf.stalk p0
      let F₀ := IsLocalRing.ResidueField A
      let κ₀ : Spec (CommRingCat.of F₀) ⟶ Spec A :=
        Spec.map (CommRingCat.ofHom (IsLocalRing.residue A))
      let r₀ : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F₀))) Wloc :=
        (HodgeAtoms.schemeStackMap κ₀).vcomp
          ((HodgeAtoms.schemeStackMap (πAU.fromSpecStalk p0)).vcomp bA)
      rD.vcomp (D.W.inclusionOver ν.source).left = r₀.vcomp gC)
    (hφ_A_eq : yoneda.map φ_A ≫ jA =
      homOfStrongTrans (rD.vcomp (selectedCoarseDenseAffineOpen ν.source D).2.1.left))
    (hψ_A_comp : ψ_A.comp (algebraMap Γ(A_D, ⊤) A_D.functionField) =
      (Scheme.ΓSpecIso (CommRingCat.of (IsLocalRing.ResidueField (πAU.presheaf.stalk p0)))).hom.hom.comp
        φ_A.appTop.hom)
    (hSpec_cA : πAU.fromSpecStalk p0 ≫ cA = Spec.map cA_stalk ≫ U0.fromSpecStalk u0)
    (hφ_κF_res : ∀ r : U0.presheaf.stalk u0,
      φ_κF (IsLocalRing.residue (U0.presheaf.stalk u0) r) =
        IsLocalRing.residue (πAU.presheaf.stalk p0) (cA_stalk.hom r))
    (hφ_LF_tmul :
      letI : Algebra B_V.functionField A_D.functionField :=
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap g_DV).hom.toAlgebra
      letI : Algebra B_V.functionField (IsLocalRing.ResidueField (U0.presheaf.stalk u0)) :=
        ψ.toAlgebra
      ∀ (x : IsLocalRing.ResidueField (U0.presheaf.stalk u0)) (y : A_D.functionField),
        φ_LF (x ⊗ₜ[B_V.functionField] y) = φ_κF x * ψ_A y) :
    let R := U0.presheaf.stalk u0
    let κ := IsLocalRing.ResidueField R
    let A := πAU.presheaf.stalk p0
    let F₀ := IsLocalRing.ResidueField A
    let κ₀ : Spec (CommRingCat.of F₀) ⟶ Spec A :=
      Spec.map (CommRingCat.ofHom (IsLocalRing.residue A))
    let pVR : Limits.pullback q0 (U0.fromSpecStalk u0) ⟶ V0 :=
      Limits.pullback.fst q0 (U0.fromSpecStalk u0)
    let a_ZD : StackInGroupoids.Hom (schemeStack Z_D) Wloc :=
      (HodgeAtoms.schemeStackMap (ιD ≫ pVR)).vcomp v0
    let r₀ : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F₀))) Wloc :=
      (HodgeAtoms.schemeStackMap κ₀).vcomp
        ((HodgeAtoms.schemeStackMap (πAU.fromSpecStalk p0)).vcomp bA)
    letI : Algebra B_V.functionField A_D.functionField :=
      (AlgebraicGeometry.Scheme.Hom.functionFieldMap g_DV).hom.toAlgebra
    letI : Algebra B_V.functionField κ := ψ.toAlgebra
    let L := TensorProduct B_V.functionField κ A_D.functionField
    letI : Field L := hFieldL.toField
    letI : Algebra L Γ(Z_D, ⊤) := φL_ZD.toAlgebra
    let s_ZD : Z_D ⟶ Spec (CommRingCat.of L) :=
      Z_D.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom φL_ZD)
    let φ_L : Spec (CommRingCat.of F₀) ⟶ Spec (CommRingCat.of L) :=
      Spec.map (CommRingCat.ofHom φ_LF)
    let T₀ : Scheme.{u} := Limits.pullback pA κ₀
    ∃ (R_ZD : SpaceRep a_ZD r₀)
      (eT₀ : yoneda.obj T₀ ≅ R_ZD.space)
      (k_L : T₀ ⟶ Limits.pullback s_ZD φ_L),
      IsFinite s_ZD ∧ Flat s_ZD ∧
      IsFinite (k_L ≫ Limits.pullback.snd s_ZD φ_L) ∧
      yoneda.preimage (eT₀.hom ≫ R_ZD.toSource) = k_L ≫ Limits.pullback.fst s_ZD φ_L ∧
      yoneda.preimage (eT₀.hom ≫ R_ZD.toBase) = k_L ≫ Limits.pullback.snd s_ZD φ_L ∧
      (k_L ≫ Limits.pullback.snd s_ZD φ_L).finrank (IsLocalRing.closedPoint F₀) =
        pA.finrank (IsLocalRing.closedPoint A) ∧
      (Limits.pullback.snd s_ZD φ_L).finrank (IsLocalRing.closedPoint F₀) =
        Module.finrank L Γ(Z_D, ⊤) := by
  classical
  let R : CommRingCat.{u} := U0.presheaf.stalk u0
  let κ : Type u := IsLocalRing.ResidueField R
  let ρR : Spec R ⟶ U0 := U0.fromSpecStalk u0
  let VR : Scheme.{u} := Limits.pullback q0 ρR
  let qR : VR ⟶ Spec R := Limits.pullback.snd q0 ρR
  let pVR : VR ⟶ V0 := Limits.pullback.fst q0 ρR
  let φD : R ⟶ Γ(Z_D, ⊤) := (Scheme.ΓSpecIso R).inv ≫ qR.appTop ≫ ιD.appTop
  let φκ_hom : κ →+* Γ(Z_D, ⊤) :=
    Ideal.Quotient.lift (IsLocalRing.maximalIdeal R) φD.hom
      (fun r hr => RingHom.mem_ker.mp (hMaxKer hr))
  let A : CommRingCat.{u} := πAU.presheaf.stalk p0
  let a₀ : PrimeSpectrum A := IsLocalRing.closedPoint A
  let F₀ : Type u := IsLocalRing.ResidueField A
  let ρA : Spec A ⟶ πAU := πAU.fromSpecStalk p0
  let κ₀ : Spec (CommRingCat.of F₀) ⟶ Spec A :=
    Spec.map (CommRingCat.ofHom (IsLocalRing.residue A))
  let xF : Spec (CommRingCat.of F₀) := IsLocalRing.closedPoint F₀
  let tA : StackInGroupoids.Hom (schemeStack (Spec A)) Wloc :=
    (HodgeAtoms.schemeStackMap ρA).vcomp bA
  let r₀ : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F₀))) Wloc :=
    (HodgeAtoms.schemeStackMap κ₀).vcomp tA
  let a_ZD : StackInGroupoids.Hom (schemeStack Z_D) Wloc :=
    (HodgeAtoms.schemeStackMap (ιD ≫ pVR)).vcomp v0
  let M_D : AlgSpace.{u} := (selectedCoarseDenseAffineOpen ν.source D).1.left
  let π_D : StackInGroupoids.Hom D.W.toStack (ofAlgSpace M_D) :=
    (selectedCoarseDenseAffineOpen ν.source D).2.1.left
  let m_ZD : yoneda.obj Z_D ⟶ M_D.obj := homOfStrongTrans (t_ZD.vcomp π_D)
  let ιD_stack : StackInGroupoids.Hom D.W.toStack ν.source.X := (D.W.inclusionOver ν.source).left
  let K₁ : CommRingCat.{u} := B_V.functionField
  let K₂ : CommRingCat.{u} := A_D.functionField
  let _ : Algebra K₁ K₂ := (AlgebraicGeometry.Scheme.Hom.functionFieldMap g_DV).hom.toAlgebra
  let _ : Algebra K₁ κ := ψ.toAlgebra
  let L : Type u := TensorProduct K₁ κ K₂
  let _ : Field L := hFieldL.toField
  let _ : Algebra L Γ(Z_D, ⊤) := φL_ZD.toAlgebra
  have : Module.Finite L Γ(Z_D, ⊤) := hFinL
  have : IsAffineHom qR := inferInstance
  have : IsAffine VR := isAffine_of_isAffineHom qR
  have : IsFractionRing Γ(A_D, ⊤) K₂ :=
    AlgebraicGeometry.functionField_isFractionRing_of_isAffineOpen A_D ⊤ (isAffineOpen_top A_D)
  have : Mono jA :=
    MorphismProperty.presheaf_mono_of_le IsOpenImmersion.le_monomorphisms hjA_open
  let s_ZD : Z_D ⟶ Spec (CommRingCat.of L) :=
    Z_D.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom φL_ZD)
  let φ_L : Spec (CommRingCat.of F₀) ⟶ Spec (CommRingCat.of L) :=
    Spec.map (CommRingCat.ofHom φ_LF)
  have hs_ZD_fin : IsFinite s_ZD :=
    MorphismProperty.comp_mem (@IsFinite) Z_D.isoSpec.hom (Spec.map (CommRingCat.ofHom φL_ZD))
      inferInstance ((IsFinite.SpecMap_iff (CommRingCat.ofHom φL_ZD)).mpr hFinL)
  have hs_ZD_flat : Flat s_ZD :=
    MorphismProperty.comp_mem (@Flat) Z_D.isoSpec.hom (Spec.map (CommRingCat.ofHom φL_ZD))
      inferInstance ((HasRingHomProperty.Spec_iff (P := @Flat)).mpr
        (RingHom.flat_algebraMap_iff.mpr inferInstance))
  have : IsFinite s_ZD := hs_ZD_fin
  have : Flat s_ZD := hs_ZD_flat
  have : IsFinite (Spec.map (CommRingCat.ofHom φL_ZD)) :=
    (IsFinite.SpecMap_iff (CommRingCat.ofHom φL_ZD)).mpr hFinL
  have hS_L_finrank : (Limits.pullback.snd s_ZD φ_L).finrank xF = Module.finrank L Γ(Z_D, ⊤) := by
    rw [Scheme.Hom.finrank_pullback_snd s_ZD φ_L xF,
      Scheme.Hom.finrank_comp_left_of_isIso]
    change Scheme.Hom.finrank (Spec.map (CommRingCat.ofHom (algebraMap L Γ(Z_D, ⊤)))) (φ_L xF) = _
    rw [Scheme.Hom.finrank_SpecMap_algebraMap L Γ(Z_D, ⊤) (φ_L xF)]
    exact congrFun (Module.rankAtStalk_eq_finrank_of_free (R := L) (M := Γ(Z_D, ⊤))) (φ_L xF)
  have hr₀_w0 : homOfStrongTrans (r₀.vcomp w0) = yoneda.map (κ₀ ≫ ρA ≫ cA) := by
    ext T x; cases T with | op T =>
    change pt (yoneda.obj U0) ((w0.app ⟨op T⟩).toFunctor.obj
      ((bA.app ⟨op T⟩).toFunctor.obj ⟨⟨(x ≫ κ₀) ≫ ρA⟩⟩)) = _
    rw [hnatU0_aux w0 bA _, ← hcA]; simp only [Category.assoc]; rfl
  -- Base-change `RA_fib` along `κ₀ : Spec F₀ ⟶ Spec A` and upgrade to `R_ZD : SpaceRep a_ZD r₀`.
  have hpA_pre : yoneda.preimage (eZA.hom ≫ RA_fib.toBase) = pA := by
    rw [hpA]; exact yoneda.preimage_map pA
  have hFin_raw : IsFinite (yoneda.preimage (eZA.hom ≫ RA_fib.toBase)) := by
    rw [hpA_pre]; infer_instance
  obtain ⟨R₀, eT₀_raw, hbase_raw⟩ :=
    spaceRep_baseChange_schemeStackMap v0 κ₀ tA RA_fib ZA eZA hFin_raw
  let T₀ : Scheme.{u} := Limits.pullback pA κ₀
  let ePbA : T₀ ≅ Limits.pullback (yoneda.preimage (eZA.hom ≫ RA_fib.toBase)) κ₀ :=
    Limits.pullback.congrHom hpA_pre.symm rfl
  let eT₀ : yoneda.obj T₀ ≅ R₀.space := yoneda.mapIso ePbA ≪≫ eT₀_raw
  have hT₀_base : yoneda.preimage (eT₀.hom ≫ R₀.toBase) = Limits.pullback.snd pA κ₀ := by
    apply yoneda.map_injective; rw [yoneda.map_preimage]
    calc (yoneda.mapIso ePbA ≪≫ eT₀_raw).hom ≫ R₀.toBase
        = yoneda.map ePbA.hom ≫ (eT₀_raw.hom ≫ R₀.toBase) := by
          simp only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
      _ = yoneda.map ePbA.hom ≫ yoneda.map (yoneda.preimage (eT₀_raw.hom ≫ R₀.toBase)) := by
          rw [yoneda.map_preimage]
      _ = yoneda.map (ePbA.hom ≫ Limits.pullback.snd _ κ₀) := by
          rw [hbase_raw, ← Functor.map_comp]
      _ = yoneda.map (Limits.pullback.snd pA κ₀) := by congr 1; simp [ePbA]
  have : Mono (ιD ≫ pVR) := by
    have : AlgebraicGeometry.IsPreimmersion pVR :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback
        (IsPullback.of_hasPullback q0 ρR).flip inferInstance
    exact mono_comp ιD pVR
  have hLift_to_ZD : ∀ (T : Scheme.{u}) (uV : T ⟶ V0) (uF : T ⟶ Spec (CommRingCat.of F₀))
      (iso : (v0.app ⟨op T⟩).toFunctor.obj ⟨⟨uV⟩⟩ ≅ (r₀.app ⟨op T⟩).toFunctor.obj ⟨⟨uF⟩⟩),
      ∃! uZD : T ⟶ Z_D, uZD ≫ ιD ≫ pVR = uV := by
    intro T uV uF iso
    have huVq0 : uV ≫ q0 = (uF ≫ κ₀ ≫ Spec.map cA_stalk) ≫ ρR := by
      have hiso := hom_eq (yoneda.obj U0) ((w0.app ⟨op T⟩).toFunctor.map iso.hom)
      have hL : pt (yoneda.obj U0) ((w0.app ⟨op T⟩).toFunctor.obj
          ((v0.app ⟨op T⟩).toFunctor.obj ⟨⟨uV⟩⟩)) = uV ≫ q0 := by
        rw [hnatU0_aux w0 v0 uV, ← hq0]
      have hR : pt (yoneda.obj U0) ((w0.app ⟨op T⟩).toFunctor.obj
          ((r₀.app ⟨op T⟩).toFunctor.obj ⟨⟨uF⟩⟩)) = (uF ≫ κ₀ ≫ Spec.map cA_stalk) ≫ ρR := by
        have h1 : pt (yoneda.obj U0) ((w0.app ⟨op T⟩).toFunctor.obj
            ((r₀.app ⟨op T⟩).toFunctor.obj ⟨⟨uF⟩⟩)) = uF ≫ κ₀ ≫ ρA ≫ cA :=
          congrArg (fun k : yoneda.obj (Spec (CommRingCat.of F₀)) ⟶ yoneda.obj U0 =>
            k.app (op T) uF) hr₀_w0
        rw [h1, hSpec_cA]; simp only [Category.assoc]; rfl
      exact hL.symm.trans (hiso.trans hR)
    let uVR : T ⟶ VR := Limits.pullback.lift uV (uF ≫ κ₀ ≫ Spec.map cA_stalk) huVq0
    have hprop : D.W.objects.prop ⟨op T⟩ (((v0.vcomp gC).app ⟨op T⟩).toFunctor.obj
        ⟨⟨uVR ≫ pVR⟩⟩) := by
      rw [Limits.pullback.lift_fst]
      have hisoX : ((r₀.vcomp gC).app ⟨op T⟩).toFunctor.obj ⟨⟨uF⟩⟩ ≅
          ((v0.vcomp gC).app ⟨op T⟩).toFunctor.obj ⟨⟨uV⟩⟩ :=
        (gC.app ⟨op T⟩).toFunctor.mapIso iso.symm
      have := D.W.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms ⟨op T⟩
      exact ((D.W.objects.prop ⟨op T⟩).prop_iff_of_iso hisoX).mp (hr₀_lift_cond ⟨op T⟩ ⟨⟨uF⟩⟩)
    obtain ⟨uZD, huZD⟩ := (hZD_mem T uVR).mpr hprop
    have huZD' : uZD ≫ ιD ≫ pVR = uV := by
      rw [← Category.assoc, huZD, Limits.pullback.lift_fst]
    exact ⟨uZD, huZD', fun u' hu' => (cancel_mono (ιD ≫ pVR)).mp (hu'.trans huZD'.symm)⟩
  -- Construct `R_ZD : SpaceRep a_ZD r₀` with the same space `R₀.space`.
  let J : ∀ b : Scheme.{u}ᵒᵖ,
      CategoricalPullback (a_ZD.app ⟨b⟩).toFunctor (r₀.app ⟨b⟩).toFunctor ⥤
      CategoricalPullback (v0.app ⟨b⟩).toFunctor (r₀.app ⟨b⟩).toFunctor := fun b =>
    { obj := fun X =>
        { fst := ⟨⟨X.fst.down.as ≫ ιD ≫ pVR⟩⟩
          snd := X.snd
          iso := X.iso }
      map := fun {X Y} f =>
        { fst := eqToHom (congrArg (fun g : b.unop ⟶ V0 =>
            (⟨⟨g⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ V0))))
            (congrArg (· ≫ ιD ≫ pVR) (Discrete.eq_of_hom f.fst)))
          snd := f.snd
          w := by
            have hf : X.fst.down.as = Y.fst.down.as := Discrete.eq_of_hom f.fst
            cases X with | mk xf xs xi =>
            cases Y with | mk yf ys yi =>
            cases xf with | up xf => cases xf with | mk xf =>
            cases yf with | up yf => cases yf with | mk yf =>
            dsimp at hf; subst hf
            have hf1 : f.fst = 𝟙 _ := CategoryTheory.Discrete.hom_eq
            have hw := f.w
            rw [hf1, CategoryTheory.Functor.map_id, Category.id_comp] at hw
            exact (map_eqToHom_self_comp (v0.app ⟨b⟩).toFunctor _ yi.hom).trans hw }
      map_id := fun _ => by ext <;> exact CategoryTheory.Discrete.hom_eq
      map_comp := fun _ _ => by ext <;> exact CategoryTheory.Discrete.hom_eq }
  let Jinv : ∀ b : Scheme.{u}ᵒᵖ,
      CategoricalPullback (v0.app ⟨b⟩).toFunctor (r₀.app ⟨b⟩).toFunctor ⥤
      CategoricalPullback (a_ZD.app ⟨b⟩).toFunctor (r₀.app ⟨b⟩).toFunctor := fun b =>
    { obj := fun X =>
        let h := hLift_to_ZD b.unop X.fst.down.as X.snd.down.as X.iso
        { fst := ⟨⟨h.choose⟩⟩
          snd := X.snd
          iso := eqToIso (congrArg ((v0.app ⟨b⟩).toFunctor.obj)
            (congrArg (fun g => (⟨⟨g⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ V0))))
              h.choose_spec.1)) ≪≫ X.iso }
      map := fun {X Y} f =>
        let hX := hLift_to_ZD b.unop X.fst.down.as X.snd.down.as X.iso
        let hY := hLift_to_ZD b.unop Y.fst.down.as Y.snd.down.as Y.iso
        have hfst_eq : hX.choose = hY.choose := by
          apply (cancel_mono (ιD ≫ pVR)).mp
          exact hX.choose_spec.1.trans ((Discrete.eq_of_hom f.fst).trans
            hY.choose_spec.1.symm)
        { fst := eqToHom (congrArg (fun g => (⟨⟨g⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ Z_D))))
            hfst_eq)
          snd := f.snd
          w := by
            have h1 : X.fst = Y.fst := ULift.ext (Discrete.ext (Discrete.eq_of_hom f.fst))
            cases X with | mk xf xs xi =>
            cases Y with | mk yf ys yi =>
            dsimp at h1; subst h1
            have h2 : f.fst = 𝟙 _ := CategoryTheory.Discrete.hom_eq
            have hw := f.w
            simp only [h2, CategoryTheory.Functor.map_id, Category.id_comp] at hw
            exact map_eqToHom_comm_eqToIso_trans (a_ZD.app ⟨b⟩).toFunctor _ _ _ yi xi _ hw }
      map_id := fun _ => by ext <;> exact CategoryTheory.Discrete.hom_eq
      map_comp := fun _ _ => by ext <;> exact CategoryTheory.Discrete.hom_eq }
  let Jequiv : ∀ b : Scheme.{u}ᵒᵖ,
      CategoricalPullback (a_ZD.app ⟨b⟩).toFunctor (r₀.app ⟨b⟩).toFunctor ≌
      CategoricalPullback (v0.app ⟨b⟩).toFunctor (r₀.app ⟨b⟩).toFunctor := fun b =>
    { functor := J b
      inverse := Jinv b
      unitIso := NatIso.ofComponents (fun X =>
        let h := hLift_to_ZD b.unop (X.fst.down.as ≫ ιD ≫ pVR) X.snd.down.as X.iso
        have heq : X.fst.down.as = h.choose := (cancel_mono (ιD ≫ pVR)).mp h.choose_spec.1.symm
        { hom :=
            { fst := eqToHom (congrArg (fun g =>
                (⟨⟨g⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ Z_D)))) heq)
              snd := 𝟙 _
              w := map_eqToHom_cancel_eqToIso_id (a_ZD.app ⟨b⟩).toFunctor (r₀.app ⟨b⟩).toFunctor
                _ _ X.iso }
          inv :=
            { fst := eqToHom (congrArg (fun g =>
                (⟨⟨g⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ Z_D)))) heq.symm)
              snd := 𝟙 _
              w := map_eqToHom_eq_eqToIso_id (a_ZD.app ⟨b⟩).toFunctor (r₀.app ⟨b⟩).toFunctor
                _ _ X.iso }
          hom_inv_id := by ext <;> exact CategoryTheory.Discrete.hom_eq
          inv_hom_id := by ext <;> exact CategoryTheory.Discrete.hom_eq })
        (fun _ => by ext <;> exact CategoryTheory.Discrete.hom_eq)
      counitIso := NatIso.ofComponents (fun X =>
        let h := hLift_to_ZD b.unop X.fst.down.as X.snd.down.as X.iso
        { hom :=
            { fst := eqToHom (congrArg (fun g =>
                (⟨⟨g⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ V0)))) h.choose_spec.1)
              snd := 𝟙 _
              w := map_eqToHom_eq_eqToIso_id (v0.app ⟨b⟩).toFunctor (r₀.app ⟨b⟩).toFunctor
                _ _ X.iso }
          inv :=
            { fst := eqToHom (congrArg (fun g =>
                (⟨⟨g⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ V0)))) h.choose_spec.1.symm)
              snd := 𝟙 _
              w := map_eqToHom_cancel_eqToIso_id (v0.app ⟨b⟩).toFunctor (r₀.app ⟨b⟩).toFunctor
                _ _ X.iso }
          hom_inv_id := by ext <;> exact CategoryTheory.Discrete.hom_eq
          inv_hom_id := by ext <;> exact CategoryTheory.Discrete.hom_eq })
        (fun _ => by ext <;> exact CategoryTheory.Discrete.hom_eq) }
  let R_ZD : SpaceRep a_ZD r₀ :=
    { space := R₀.space
      isAlgebraicSpace := R₀.isAlgebraicSpace
      equiv := fun b => R₀.equiv b ⋙ (Jequiv b).inverse
      isEquivalence := fun b => by
        let _ := R₀.isEquivalence b
        exact ((R₀.equiv b).asEquivalence.trans (Jequiv b).symm).isEquivalence_functor
      naturality := fun {b b'} u =>
        let hJnat : J b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} v0 r₀ u ≅
            TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a_ZD r₀ u ⋙ J b' :=
          NatIso.ofComponents (fun X =>
            { hom :=
                { fst := eqToHom (congrArg (fun g =>
                    (⟨⟨g⟩⟩ : ULift.{u + 1} (Discrete (b'.unop ⟶ V0))))
                    (Category.assoc u.unop X.fst.down.as (ιD ≫ pVR)).symm)
                  snd := 𝟙 _
                  w := by
                    have hNatEq : (v0.app ⟨b'⟩).toFunctor.map
                        (eqToHom (congrArg (fun g =>
                          (⟨⟨g⟩⟩ : ULift.{u + 1} (Discrete (b'.unop ⟶ V0))))
                          (Category.assoc u.unop X.fst.down.as (ιD ≫ pVR)).symm)) ≫
                        (a_ZD.naturality u.toLoc).hom.toNatTrans.app X.fst =
                        (v0.naturality u.toLoc).hom.toNatTrans.app ⟨⟨X.fst.down.as ≫ ιD ≫ pVR⟩⟩ := by
                      have hNatA := Pseudofunctor.StrongTrans.comp_naturality_hom_app
                        (HodgeAtoms.schemeStackMap (ιD ≫ pVR)) v0 u.toLoc X.fst
                      exact (congrArg _ hNatA).trans
                        (map_comp_self_id (v0.app ⟨b'⟩).toFunctor _ _ _
                          CategoryTheory.Discrete.hom_eq)
                    exact hjnat_w_aux _ _ _ _ _ (CategoryTheory.Functor.map_id _ _) hNatEq }
              inv :=
                { fst := eqToHom (congrArg (fun g =>
                    (⟨⟨g⟩⟩ : ULift.{u + 1} (Discrete (b'.unop ⟶ V0))))
                    (Category.assoc u.unop X.fst.down.as (ιD ≫ pVR)))
                  snd := 𝟙 _
                  w := by
                    have hNatEq : (v0.app ⟨b'⟩).toFunctor.map
                        (eqToHom (congrArg (fun g =>
                          (⟨⟨g⟩⟩ : ULift.{u + 1} (Discrete (b'.unop ⟶ V0))))
                          (Category.assoc u.unop X.fst.down.as (ιD ≫ pVR)))) ≫
                        (v0.naturality u.toLoc).hom.toNatTrans.app ⟨⟨X.fst.down.as ≫ ιD ≫ pVR⟩⟩ =
                        (a_ZD.naturality u.toLoc).hom.toNatTrans.app X.fst := by
                      have hNatA := Pseudofunctor.StrongTrans.comp_naturality_hom_app
                        (HodgeAtoms.schemeStackMap (ιD ≫ pVR)) v0 u.toLoc X.fst
                      exact (congrArg (· ≫ _) (congrArg ((v0.app ⟨b'⟩).toFunctor.map)
                        CategoryTheory.Discrete.hom_eq)).trans hNatA.symm
                    exact hjnat_w_aux _ _ _ _ _ (CategoryTheory.Functor.map_id _ _) hNatEq }
              hom_inv_id := by ext <;> exact CategoryTheory.Discrete.hom_eq
              inv_hom_id := by ext <;> exact CategoryTheory.Discrete.hom_eq })
            (fun _ => by ext <;> exact CategoryTheory.Discrete.hom_eq)
        let hNat1 : ((Pseudofunctor.ofPresheaf.{u + 1} R₀.space).map u.toLoc).toFunctor ⋙
              (R₀.equiv b' ⋙ (Jequiv b').inverse) ≅
            (R₀.equiv b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} v0 r₀ u) ⋙
              (Jequiv b').inverse :=
          (Functor.associator _ _ _).symm ≪≫
            Functor.isoWhiskerRight (R₀.naturality u) (Jequiv b').inverse
        let hNat2 : (R₀.equiv b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} v0 r₀ u) ⋙
              (Jequiv b').inverse ≅
            (R₀.equiv b ⋙ (Jequiv b).inverse) ⋙
              TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a_ZD r₀ u :=
          Functor.associator _ _ _ ≪≫
            Functor.isoWhiskerLeft (R₀.equiv b)
              ((Functor.leftUnitor _).symm ≪≫
                Functor.isoWhiskerRight (Jequiv b).counitIso.symm _ ≪≫
                Functor.associator _ _ _ ≪≫
                Functor.isoWhiskerLeft (Jequiv b).inverse
                  ((Functor.associator _ _ _).symm ≪≫
                    Functor.isoWhiskerRight hJnat (Jequiv b').inverse ≪≫
                    Functor.associator _ _ _ ≪≫
                    Functor.isoWhiskerLeft _ (Jequiv b').unitIso.symm ≪≫
                    Functor.rightUnitor _)) ≪≫
            (Functor.associator _ _ _).symm
        hNat1 ≪≫ hNat2 }
  have hR_ZD_toBase : R_ZD.toBase = R₀.toBase := by ext b x; rfl
  let fT₀ : T₀ ⟶ Z_D := yoneda.preimage (eT₀.hom ≫ R_ZD.toSource)
  let gT₀ : T₀ ⟶ Spec (CommRingCat.of F₀) := yoneda.preimage (eT₀.hom ≫ R_ZD.toBase)
  have hgT₀_eq : gT₀ = Limits.pullback.snd pA κ₀ := by
    dsimp [gT₀]; rw [hR_ZD_toBase]; exact hT₀_base
  have hfT₀_comm : fT₀ ≫ s_ZD = gT₀ ≫ φ_L := by
    have hL_to_T0 : (s_ZD.appTop ≫ fT₀.appTop).hom.comp (Scheme.ΓSpecIso (CommRingCat.of L)).inv.hom =
        (φ_L.appTop ≫ gT₀.appTop).hom.comp (Scheme.ΓSpecIso (CommRingCat.of L)).inv.hom := by
      let r1 : L →+* Γ(T₀, ⊤) :=
        (s_ZD.appTop ≫ fT₀.appTop).hom.comp (Scheme.ΓSpecIso (CommRingCat.of L)).inv.hom
      let r2 : L →+* Γ(T₀, ⊤) :=
        (φ_L.appTop ≫ gT₀.appTop).hom.comp (Scheme.ΓSpecIso (CommRingCat.of L)).inv.hom
      have hr1_eq : r1 = fT₀.appTop.hom.comp φL_ZD := by
        apply RingHom.ext; intro x
        have h1 : (s_ZD.appTop).hom ((Scheme.ΓSpecIso (CommRingCat.of L)).inv.hom x) =
            φL_ZD x := by
          have hSpec : (Scheme.ΓSpecIso (CommRingCat.of L)).inv ≫
              (Spec.map (CommRingCat.ofHom φL_ZD)).appTop =
              CommRingCat.ofHom φL_ZD ≫ (Scheme.ΓSpecIso Γ(Z_D, ⊤)).inv := by
            apply (cancel_mono (Scheme.ΓSpecIso Γ(Z_D, ⊤)).hom).mp
            rw [Category.assoc, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc,
              Category.assoc, Iso.inv_hom_id, Category.comp_id]
          have hZ : (Scheme.ΓSpecIso Γ(Z_D, ⊤)).inv ≫ Z_D.isoSpec.hom.appTop = 𝟙 _ := by
            rw [Stacks.Modules.isoSpec_hom_appTop, Iso.inv_hom_id]
          have hcomp : (Scheme.ΓSpecIso (CommRingCat.of L)).inv ≫ s_ZD.appTop =
              CommRingCat.ofHom φL_ZD := by
            dsimp only [s_ZD]
            rw [Scheme.Hom.comp_appTop, ← Category.assoc, hSpec, Category.assoc, hZ]
            exact Category.comp_id _
          exact congrArg (fun k : CommRingCat.of L ⟶ Γ(Z_D, ⊤) => k.hom x) hcomp
        exact congrArg fT₀.appTop.hom h1
      have hr2_eq : r2 = (gT₀.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of F₀)).inv.hom).comp
          φ_LF := by
        apply RingHom.ext; intro x
        have h1 : φ_L.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of L)).inv.hom x) =
            (Scheme.ΓSpecIso (CommRingCat.of F₀)).inv.hom (φ_LF x) := by
          dsimp [φ_L]
          have hSpec : (Scheme.ΓSpecIso (CommRingCat.of L)).inv ≫
              (Spec.map (CommRingCat.ofHom φ_LF)).appTop =
              CommRingCat.ofHom φ_LF ≫ (Scheme.ΓSpecIso (CommRingCat.of F₀)).inv := by
            apply (cancel_mono (Scheme.ΓSpecIso (CommRingCat.of F₀)).hom).mp
            rw [Category.assoc, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc,
              Category.assoc, Iso.inv_hom_id, Category.comp_id]
          exact congrArg (fun k : CommRingCat.of L ⟶ Γ(Spec (CommRingCat.of F₀), ⊤) => k.hom x) hSpec
        exact congrArg gT₀.appTop.hom h1
      let objT := R_ZD.objOf (eT₀.hom.app (op T₀) (𝟙 T₀))
      have hfstT : pt (yoneda.obj Z_D) objT.fst = fT₀ := by
        have h1 := (R_ZD.toSource_app (op T₀) (eT₀.hom.app (op T₀) (𝟙 T₀))).symm
        have hy := yoneda.map_preimage (eT₀.hom ≫ R_ZD.toSource)
        have hc := congrArg (fun k : yoneda.obj T₀ ⟶ yoneda.obj Z_D => k.app (op T₀) (𝟙 T₀)) hy
        exact h1.trans (hc.symm.trans (Category.id_comp fT₀))
      have hsndT : pt (yoneda.obj (Spec (CommRingCat.of F₀))) objT.snd = gT₀ := by
        have h1 := (R_ZD.toBase_app (op T₀) (eT₀.hom.app (op T₀) (𝟙 T₀))).symm
        have hy := yoneda.map_preimage (eT₀.hom ≫ R_ZD.toBase)
        have hc := congrArg (fun k : yoneda.obj T₀ ⟶ yoneda.obj (Spec (CommRingCat.of F₀)) =>
          k.app (op T₀) (𝟙 T₀)) hy
        exact h1.trans (hc.symm.trans (Category.id_comp gT₀))
      have hT_κ : fT₀.appTop.hom.comp φκ_hom =
          (gT₀.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of F₀)).inv.hom).comp φ_κF := by
        have hSpec_R : fT₀ ≫ ιD ≫ qR = gT₀ ≫ κ₀ ≫ Spec.map cA_stalk := by
          have : Mono ρR := inferInstance
          apply (cancel_mono ρR).mp
          have hpb : qR ≫ ρR = pVR ≫ q0 := Limits.pullback.condition.symm
          rw [Category.assoc, Category.assoc, hpb, Category.assoc, Category.assoc]
          dsimp only [ρR]
          rw [← hSpec_cA]
          have hiso := hom_eq (yoneda.obj U0) ((w0.app ⟨op T₀⟩).toFunctor.map objT.iso.hom)
          have hL : pt (yoneda.obj U0) ((w0.app ⟨op T₀⟩).toFunctor.obj
              ((a_ZD.app ⟨op T₀⟩).toFunctor.obj objT.fst)) = fT₀ ≫ ιD ≫ pVR ≫ q0 := by
            have h1 : objT.fst = ⟨⟨fT₀⟩⟩ := ULift.ext (Discrete.ext hfstT)
            rw [h1]
            change pt (yoneda.obj U0) ((w0.app ⟨op T₀⟩).toFunctor.obj
              ((v0.app ⟨op T₀⟩).toFunctor.obj ⟨⟨fT₀ ≫ ιD ≫ pVR⟩⟩)) = _
            rw [hnatU0_aux w0 v0 _, ← hq0]; simp only [Category.assoc]
          have hR : pt (yoneda.obj U0) ((w0.app ⟨op T₀⟩).toFunctor.obj
              ((r₀.app ⟨op T₀⟩).toFunctor.obj objT.snd)) = gT₀ ≫ κ₀ ≫ ρA ≫ cA := by
            have h1 : objT.snd = ⟨⟨gT₀⟩⟩ := ULift.ext (Discrete.ext hsndT)
            rw [h1]
            exact congrArg (fun k : yoneda.obj (Spec (CommRingCat.of F₀)) ⟶ yoneda.obj U0 =>
              k.app (op T₀) gT₀) hr₀_w0
          simpa only [Category.assoc] using hL.symm.trans (hiso.trans hR)
        have hR_ring : (fT₀.appTop.hom.comp φκ_hom).comp (IsLocalRing.residue R) =
            ((gT₀.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of F₀)).inv.hom).comp φ_κF).comp
              (IsLocalRing.residue R) := by
          have h1 := congrArg (fun f : T₀ ⟶ Spec R =>
            (Scheme.ΓSpecIso R).inv ≫ f.appTop) hSpec_R
          have hL : (Scheme.ΓSpecIso R).inv ≫ (fT₀ ≫ ιD ≫ qR).appTop =
              φD ≫ fT₀.appTop := by
            rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop]; simp only [φD, Category.assoc]
          have hR : (Scheme.ΓSpecIso R).inv ≫ (gT₀ ≫ κ₀ ≫ Spec.map cA_stalk).appTop =
              cA_stalk ≫ CommRingCat.ofHom (IsLocalRing.residue A) ≫
                (Scheme.ΓSpecIso (CommRingCat.of F₀)).inv ≫ gT₀.appTop := by
            have hSp1 : (Scheme.ΓSpecIso R).inv ≫ (Spec.map cA_stalk).appTop =
                cA_stalk ≫ (Scheme.ΓSpecIso A).inv := by
              apply (cancel_mono (Scheme.ΓSpecIso A).hom).mp
              rw [Category.assoc, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc,
                Category.assoc, Iso.inv_hom_id, Category.comp_id]
            let resA : A ⟶ CommRingCat.of F₀ := CommRingCat.ofHom (IsLocalRing.residue A)
            have hSp2 : (Scheme.ΓSpecIso A).inv ≫ κ₀.appTop =
                resA ≫ (Scheme.ΓSpecIso (CommRingCat.of F₀)).inv := by
              change (Scheme.ΓSpecIso A).inv ≫ (Spec.map resA).appTop = _
              apply (cancel_mono (Scheme.ΓSpecIso (CommRingCat.of F₀)).hom).mp
              rw [Category.assoc, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc,
                Category.assoc, Iso.inv_hom_id, Category.comp_id]
            rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, ← Category.assoc, ← Category.assoc,
              hSp1, Category.assoc, Category.assoc, ← Category.assoc (Scheme.ΓSpecIso A).inv, hSp2]
            simp only [Category.assoc]; rfl
          rw [hL, hR] at h1
          ext r
          have h2 := congrArg (fun k : R ⟶ Γ(T₀, ⊤) => k.hom r) h1
          change fT₀.appTop.hom (φκ_hom (IsLocalRing.residue R r)) =
            gT₀.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of F₀)).inv.hom
              (φ_κF (IsLocalRing.residue R r)))
          rw [hφ_κF_res r]
          exact h2
        ext x
        obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective x
        exact RingHom.congr_fun hR_ring r
      have hT_K2 : fT₀.appTop.hom.comp ψ₂ =
          (gT₀.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of F₀)).inv.hom).comp ψ_A := by
        apply IsLocalization.ringHom_ext (nonZeroDivisors Γ(A_D, ⊤))
        have hT_AD : fT₀ ≫ h_ZD = gT₀ ≫ φ_A := by
          apply yoneda.map_injective
          apply (cancel_mono jA).mp
          rw [Functor.map_comp, Category.assoc, hh_ZD_jA, Functor.map_comp, Category.assoc, hφ_A_eq]
          have hiso_D : ((t_ZD.app ⟨op T₀⟩).toFunctor.obj ⟨⟨fT₀⟩⟩) ≅
              ((rD.app ⟨op T₀⟩).toFunctor.obj ⟨⟨gT₀⟩⟩) := by
            have h1 : objT.fst = ⟨⟨fT₀⟩⟩ := ULift.ext (Discrete.ext hfstT)
            have h2 : objT.snd = ⟨⟨gT₀⟩⟩ := ULift.ext (Discrete.ext hsndT)
            have hisoX : (ιD_stack.app ⟨op T₀⟩).toFunctor.obj
                  ((t_ZD.app ⟨op T₀⟩).toFunctor.obj ⟨⟨fT₀⟩⟩) ≅
                (ιD_stack.app ⟨op T₀⟩).toFunctor.obj
                  ((rD.app ⟨op T₀⟩).toFunctor.obj ⟨⟨gT₀⟩⟩) := by
              have hA : (ιD_stack.app ⟨op T₀⟩).toFunctor.obj
                    ((t_ZD.app ⟨op T₀⟩).toFunctor.obj ⟨⟨fT₀⟩⟩) =
                  ((a_ZD.vcomp gC).app ⟨op T₀⟩).toFunctor.obj objT.fst := by
                rw [h1]; exact congrArg (fun k : StackInGroupoids.Hom (schemeStack Z_D) ν.source.X =>
                  (k.app ⟨op T₀⟩).toFunctor.obj ⟨⟨fT₀⟩⟩) ht_ZD_comp
              have hB : ((r₀.vcomp gC).app ⟨op T₀⟩).toFunctor.obj objT.snd =
                  (ιD_stack.app ⟨op T₀⟩).toFunctor.obj
                    ((rD.app ⟨op T₀⟩).toFunctor.obj ⟨⟨gT₀⟩⟩) := by
                rw [h2]; exact (congrArg (fun k : StackInGroupoids.Hom
                    (schemeStack (Spec (CommRingCat.of F₀))) ν.source.X =>
                  (k.app ⟨op T₀⟩).toFunctor.obj ⟨⟨gT₀⟩⟩) hrD_comp).symm
              exact eqToIso hA ≪≫ (gC.app ⟨op T₀⟩).toFunctor.mapIso objT.iso ≪≫ eqToIso hB
            exact (D.W.objects.prop ⟨op T₀⟩).fullyFaithfulι.preimageIso hisoX
          have hMD_eq : pt M_D.obj ((π_D.app ⟨op T₀⟩).toFunctor.obj
                ((t_ZD.app ⟨op T₀⟩).toFunctor.obj ⟨⟨fT₀⟩⟩)) =
              pt M_D.obj ((π_D.app ⟨op T₀⟩).toFunctor.obj
                ((rD.app ⟨op T₀⟩).toFunctor.obj ⟨⟨gT₀⟩⟩)) :=
            hom_eq M_D.obj ((π_D.app ⟨op T₀⟩).toFunctor.map hiso_D.hom)
          ext S u; cases S with | op S =>
          have hL := ConcreteCategory.congr_hom ((yoneda.map fT₀ ≫ m_ZD).naturality u.op) (𝟙 T₀)
          have hR := ConcreteCategory.congr_hom
            ((yoneda.map gT₀ ≫ homOfStrongTrans (rD.vcomp π_D)).naturality u.op) (𝟙 T₀)
          change (yoneda.map fT₀ ≫ m_ZD).app (op S) (u ≫ 𝟙 T₀) =
            M_D.obj.map u.op (pt M_D.obj ((π_D.app ⟨op T₀⟩).toFunctor.obj
              ((t_ZD.app ⟨op T₀⟩).toFunctor.obj ⟨⟨𝟙 T₀ ≫ fT₀⟩⟩))) at hL
          change (yoneda.map gT₀ ≫ homOfStrongTrans (rD.vcomp π_D)).app (op S) (u ≫ 𝟙 T₀) =
            M_D.obj.map u.op (pt M_D.obj ((π_D.app ⟨op T₀⟩).toFunctor.obj
              ((rD.app ⟨op T₀⟩).toFunctor.obj ⟨⟨𝟙 T₀ ≫ gT₀⟩⟩))) at hR
          rw [Category.comp_id, Category.id_comp] at hL hR
          exact hL.trans ((congrArg (M_D.obj.map u.op) hMD_eq).trans hR.symm)
        have htop := congrArg Scheme.Hom.appTop hT_AD
        ext a
        have h1 := RingHom.congr_fun hψ₂_comp a
        have h2 := RingHom.congr_fun hψ_A_comp a
        simp only [RingHom.comp_apply] at h1 h2
        change fT₀.appTop.hom (ψ₂ (algebraMap Γ(A_D, ⊤) A_D.functionField a)) =
          gT₀.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of F₀)).inv.hom
            (ψ_A (algebraMap Γ(A_D, ⊤) A_D.functionField a)))
        rw [h1, h2]
        have hF_id : (Scheme.ΓSpecIso (CommRingCat.of F₀)).inv.hom
            ((Scheme.ΓSpecIso (CommRingCat.of F₀)).hom.hom (φ_A.appTop.hom a)) = φ_A.appTop.hom a :=
          congrArg (fun k : Γ(Spec (CommRingCat.of F₀), ⊤) ⟶ Γ(Spec (CommRingCat.of F₀), ⊤) =>
            k.hom (φ_A.appTop.hom a)) (Scheme.ΓSpecIso (CommRingCat.of F₀)).hom_inv_id
        rw [hF_id]
        exact congrArg (fun k : Γ(A_D, ⊤) ⟶ Γ(T₀, ⊤) => k.hom a) htop
      change r1 = r2
      rw [hr1_eq, hr2_eq]
      let _ : Algebra K₁ Γ(T₀, ⊤) := (fT₀.appTop.hom.comp (φκ_hom.comp ψ)).toAlgebra
      let _ : Algebra κ Γ(T₀, ⊤) := (fT₀.appTop.hom.comp φκ_hom).toAlgebra
      have : IsScalarTower K₁ κ Γ(T₀, ⊤) := IsScalarTower.of_algebraMap_eq' rfl
      let alg1 : L →ₐ[κ] Γ(T₀, ⊤) :=
        { toRingHom := fT₀.appTop.hom.comp φL_ZD
          commutes' := fun x => by
            change fT₀.appTop.hom (φL_ZD (x ⊗ₜ[K₁] (1 : K₂))) = fT₀.appTop.hom (φκ_hom x)
            rw [hφL_ZD_tmul x (1 : K₂), map_one, mul_one]; rfl }
      let alg2 : L →ₐ[κ] Γ(T₀, ⊤) :=
        { toRingHom := (gT₀.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of F₀)).inv.hom).comp φ_LF
          commutes' := fun x => by
            change gT₀.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of F₀)).inv.hom
              (φ_LF (x ⊗ₜ[K₁] (1 : K₂)))) = fT₀.appTop.hom (φκ_hom x)
            rw [hφ_LF_tmul x (1 : K₂), map_one, mul_one]
            exact (RingHom.congr_fun hT_κ x).symm }
      have halg : alg1 = alg2 := by
        apply Algebra.TensorProduct.ext'
        intro x y
        change fT₀.appTop.hom (φL_ZD (x ⊗ₜ[K₁] y)) =
          gT₀.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of F₀)).inv.hom (φ_LF (x ⊗ₜ[K₁] y)))
        rw [hφL_ZD_tmul x y, hφ_LF_tmul x y, map_mul, map_mul, map_mul]
        congr 1
        · exact RingHom.congr_fun hT_κ x
        · exact RingHom.congr_fun hT_K2 y
      exact congrArg AlgHom.toRingHom halg
    apply (AlgebraicGeometry.ΓSpec.adjunction.homEquiv T₀ (op (CommRingCat.of L))).symm.injective
    apply Quiver.Hom.unop_inj
    exact CommRingCat.hom_ext hL_to_T0
  let k_L : T₀ ⟶ Limits.pullback s_ZD φ_L := Limits.pullback.lift fT₀ gT₀ hfT₀_comm
  have hk_snd_eq : k_L ≫ Limits.pullback.snd s_ZD φ_L = Limits.pullback.snd pA κ₀ := by
    rw [Limits.pullback.lift_snd]; exact hgT₀_eq
  have hFin_kL : IsFinite (k_L ≫ Limits.pullback.snd s_ZD φ_L) := by
    rw [hk_snd_eq]; infer_instance
  have hT₀_finrank : (k_L ≫ Limits.pullback.snd s_ZD φ_L).finrank xF = pA.finrank a₀ := by
    rw [hk_snd_eq, Scheme.Hom.finrank_pullback_snd pA κ₀ xF]
    have hκ₀_pt : κ₀ xF = a₀ := by
      apply PrimeSpectrum.ext
      have hspec : κ₀ xF = PrimeSpectrum.comap (IsLocalRing.residue A) xF :=
        Spec.map_apply (CommRingCat.ofHom (IsLocalRing.residue A)) xF
      rw [hspec]
      change Ideal.comap (IsLocalRing.residue A) (IsLocalRing.maximalIdeal F₀) =
        IsLocalRing.maximalIdeal A
      rw [IsLocalRing.maximalIdeal_eq_bot, ← RingHom.ker_eq_comap_bot]
      exact IsLocalRing.ker_residue
    rw [hκ₀_pt]
  exact ⟨R_ZD, eT₀, k_L, hs_ZD_fin, hs_ZD_flat, hFin_kL,
    (Limits.pullback.lift_fst _ _ _).symm, (Limits.pullback.lift_snd _ _ _).symm,
    hT₀_finrank, hS_L_finrank⟩

/-- Pullback of a representable étale map along a closed substack inclusion `D.W ↪ S` is
representable étale. -/
private theorem closedSubstack_lift_representableEtale
    {K : Type u} [Field K] {S : StackOver (Spec (CommRingCat.of K))}
    (D : IntegralClosedSubstack S)
    {πAU Z_A : Scheme.{u}} (ιA : Z_A ⟶ πAU) [Mono ιA]
    (b : StackInGroupoids.Hom (schemeStack πAU) S.X)
    (hb_et : IsRepresentableWith (HoldsViaSome @Etale) b)
    (hZA_mem : ∀ (T : Scheme.{u}) (u : T ⟶ πAU),
      (∃ v : T ⟶ Z_A, v ≫ ιA = u) ↔
        D.W.objects.prop ⟨op T⟩ ((b.app ⟨op T⟩).toFunctor.obj ⟨⟨u⟩⟩))
    (t_ZA : StackInGroupoids.Hom (schemeStack Z_A) D.W.toStack)
    (ht_ZA_comp : t_ZA.vcomp (D.W.inclusionOver S).left =
      (ofPresheafHom (yoneda.map ιA)).vcomp b) :
    IsRepresentableWith (HoldsViaSome @Etale) t_ZA := by
  let ιD_stack : StackInGroupoids.Hom D.W.toStack S.X := (D.W.inclusionOver S).left
  let ιASt : StackInGroupoids.Hom (schemeStack Z_A) (schemeStack πAU) :=
    ofPresheafHom (yoneda.map ιA)
  refine ⟨(schemeStack Z_A).isGroupoid, D.W.toStack.isGroupoid, fun T t => ?_⟩
  obtain ⟨R1, hR1⟩ := hb_et.2.2 T (t.vcomp ιD_stack)
  have hff : ∀ S' : Scheme.{u},
      (ιD_stack.app ⟨op S'⟩).toFunctor.Full ∧ (ιD_stack.app ⟨op S'⟩).toFunctor.Faithful := fun S' =>
    ⟨(D.W.objects.prop ⟨op S'⟩).fullyFaithfulι.full,
     (D.W.objects.prop ⟨op S'⟩).fullyFaithfulι.faithful⟩
  have hR1_lift : ∀ (b' : Scheme.{u}ᵒᵖ) (X : CategoricalPullback (b.app ⟨b'⟩).toFunctor
        ((t.vcomp ιD_stack).app ⟨b'⟩).toFunctor),
      ∃! uA : b'.unop ⟶ Z_A, uA ≫ ιA = X.fst.down.as := by
    intro b' X
    have hprop : D.W.objects.prop ⟨b'⟩ ((b.app ⟨b'⟩).toFunctor.obj ⟨⟨X.fst.down.as⟩⟩) := by
      have := D.W.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms ⟨b'⟩
      exact ((D.W.objects.prop ⟨b'⟩).prop_iff_of_iso X.iso.symm).mp
        ((t.app ⟨b'⟩).toFunctor.obj X.snd).property
    obtain ⟨uA, huA⟩ := (hZA_mem b'.unop X.fst.down.as).mpr hprop
    exact ⟨uA, huA, fun u' hu' => (cancel_mono ιA).mp (hu'.trans huA.symm)⟩
  let L_pb : ∀ b' : Scheme.{u}ᵒᵖ,
      CategoricalPullback (t_ZA.app ⟨b'⟩).toFunctor (t.app ⟨b'⟩).toFunctor ⥤
      CategoricalPullback (b.app ⟨b'⟩).toFunctor
        ((t.vcomp ιD_stack).app ⟨b'⟩).toFunctor := fun b' =>
    { obj := fun X =>
        { fst := ⟨⟨X.fst.down.as ≫ ιA⟩⟩
          snd := X.snd
          iso := eqToIso (congrArg (fun k : StackInGroupoids.Hom (schemeStack Z_A) S.X =>
              (k.app ⟨b'⟩).toFunctor.obj X.fst) ht_ZA_comp).symm ≪≫
            (ιD_stack.app ⟨b'⟩).toFunctor.mapIso X.iso }
      map := fun {X Y} f =>
        { fst := eqToHom (congrArg (fun g =>
            (⟨⟨g⟩⟩ : ULift.{u + 1} (Discrete (b'.unop ⟶ πAU))))
            (congrArg (· ≫ ιA) (Discrete.eq_of_hom f.fst)))
          snd := f.snd
          w := by
            have hf : X.fst.down.as = Y.fst.down.as := Discrete.eq_of_hom f.fst
            cases X with | mk xf xs xi => cases Y with | mk yf ys yi =>
            cases xf with | up xf => cases xf with | mk xf =>
            cases yf with | up yf => cases yf with | mk yf =>
            dsimp at hf; subst hf
            have h1 : f.fst = 𝟙 _ := CategoryTheory.Discrete.hom_eq
            have hw : yi.hom = xi.hom ≫ (t.app ⟨b'⟩).toFunctor.map f.snd := by
              have h0 := f.w
              rw [h1, CategoryTheory.Functor.map_id, Category.id_comp] at h0
              exact h0
            exact map_eqToHom_self_symm_mapIso (b.app ⟨b'⟩).toFunctor
              (ιD_stack.app ⟨b'⟩).toFunctor (t.app ⟨b'⟩).toFunctor _
              (congrArg (fun k : StackInGroupoids.Hom (schemeStack Z_A) S.X =>
                (k.app ⟨b'⟩).toFunctor.obj ⟨⟨xf⟩⟩) ht_ZA_comp)
              yi xi f.snd hw }
      map_id := fun _ => by ext <;> exact CategoryTheory.Discrete.hom_eq
      map_comp := fun _ _ => by ext <;> exact CategoryTheory.Discrete.hom_eq }
  let Linv : ∀ b' : Scheme.{u}ᵒᵖ,
      CategoricalPullback (b.app ⟨b'⟩).toFunctor
        ((t.vcomp ιD_stack).app ⟨b'⟩).toFunctor ⥤
      CategoricalPullback (t_ZA.app ⟨b'⟩).toFunctor (t.app ⟨b'⟩).toFunctor := fun b' =>
    { obj := fun X =>
        let h := hR1_lift b' X
        { fst := ⟨⟨h.choose⟩⟩
          snd := X.snd
          iso := (D.W.objects.prop ⟨b'⟩).fullyFaithfulι.preimageIso
            (eqToIso (congrArg (fun k : StackInGroupoids.Hom (schemeStack Z_A) S.X =>
                (k.app ⟨b'⟩).toFunctor.obj ⟨⟨h.choose⟩⟩) ht_ZA_comp) ≪≫
              eqToIso (congrArg (b.app ⟨b'⟩).toFunctor.obj
                (congrArg (fun g => (⟨⟨g⟩⟩ : ULift.{u + 1} (Discrete (b'.unop ⟶ πAU))))
                  h.choose_spec.1)) ≪≫ X.iso) }
      map := fun {X Y} f =>
        let hX := hR1_lift b' X
        let hY := hR1_lift b' Y
        have heq : hX.choose = hY.choose := (cancel_mono ιA).mp
          (hX.choose_spec.1.trans ((Discrete.eq_of_hom f.fst).trans
            hY.choose_spec.1.symm))
        { fst := eqToHom (congrArg (fun g =>
            (⟨⟨g⟩⟩ : ULift.{u + 1} (Discrete (b'.unop ⟶ Z_A)))) heq)
          snd := f.snd
          w := by
            apply (hff b'.unop).2.map_injective
            have h1 : X.fst = Y.fst := ULift.ext (Discrete.ext (Discrete.eq_of_hom f.fst))
            cases X with | mk xf xs xi => cases Y with | mk yf ys yi =>
            dsimp at h1; subst h1
            have h2 : f.fst = 𝟙 _ := CategoryTheory.Discrete.hom_eq
            have hw := f.w
            simp only [h2, CategoryTheory.Functor.map_id, Category.id_comp] at hw
            exact linv_map_w (t_ZA.app ⟨b'⟩).toFunctor (ιD_stack.app ⟨b'⟩).toFunctor
              (D.W.objects.prop ⟨b'⟩).fullyFaithfulι _ _ _ _ _ yi xi _ hw }
      map_id := fun _ => by ext <;> exact CategoryTheory.Discrete.hom_eq
      map_comp := fun _ _ => by ext <;> exact CategoryTheory.Discrete.hom_eq }
  let Lequiv : ∀ b' : Scheme.{u}ᵒᵖ,
      CategoricalPullback (t_ZA.app ⟨b'⟩).toFunctor (t.app ⟨b'⟩).toFunctor ≌
      CategoricalPullback (b.app ⟨b'⟩).toFunctor
        ((t.vcomp ιD_stack).app ⟨b'⟩).toFunctor := fun b' =>
    { functor := L_pb b'
      inverse := Linv b'
      unitIso := NatIso.ofComponents (fun X =>
        let h := hR1_lift b' ((L_pb b').obj X)
        have heq : X.fst.down.as = h.choose := (cancel_mono ιA).mp h.choose_spec.1.symm
        { hom :=
            { fst := eqToHom (congrArg (fun g =>
                (⟨⟨g⟩⟩ : ULift.{u + 1} (Discrete (b'.unop ⟶ Z_A)))) heq)
              snd := 𝟙 _
              w := (hff b'.unop).2.map_injective
                (lequiv_unit_hom_w (t_ZA.app ⟨b'⟩).toFunctor (ιD_stack.app ⟨b'⟩).toFunctor
                  (t.app ⟨b'⟩).toFunctor (D.W.objects.prop ⟨b'⟩).fullyFaithfulι _ _ _
                  (congrArg (fun k : StackInGroupoids.Hom (schemeStack Z_A) S.X =>
                    (k.app ⟨b'⟩).toFunctor.obj X.fst) ht_ZA_comp)
                  X.iso) }
          inv :=
            { fst := eqToHom (congrArg (fun g =>
                (⟨⟨g⟩⟩ : ULift.{u + 1} (Discrete (b'.unop ⟶ Z_A)))) heq.symm)
              snd := 𝟙 _
              w := (hff b'.unop).2.map_injective
                (lequiv_unit_inv_w (t_ZA.app ⟨b'⟩).toFunctor (ιD_stack.app ⟨b'⟩).toFunctor
                  (t.app ⟨b'⟩).toFunctor (D.W.objects.prop ⟨b'⟩).fullyFaithfulι _ _ _
                  (congrArg (fun k : StackInGroupoids.Hom (schemeStack Z_A) S.X =>
                    (k.app ⟨b'⟩).toFunctor.obj X.fst) ht_ZA_comp)
                  X.iso) }
          hom_inv_id := by ext <;> exact CategoryTheory.Discrete.hom_eq
          inv_hom_id := by ext <;> exact CategoryTheory.Discrete.hom_eq })
        (fun _ => by ext <;> exact CategoryTheory.Discrete.hom_eq)
      counitIso := NatIso.ofComponents (fun X =>
        let h := hR1_lift b' X
        { hom :=
            { fst := eqToHom (congrArg (fun g =>
                (⟨⟨g⟩⟩ : ULift.{u + 1} (Discrete (b'.unop ⟶ πAU)))) h.choose_spec.1)
              snd := 𝟙 _
              w := lequiv_counit_hom_w (b.app ⟨b'⟩).toFunctor (ιD_stack.app ⟨b'⟩).toFunctor
                (t.app ⟨b'⟩).toFunctor (D.W.objects.prop ⟨b'⟩).fullyFaithfulι
                _ _ _ X.iso }
          inv :=
            { fst := eqToHom (congrArg (fun g =>
                (⟨⟨g⟩⟩ : ULift.{u + 1} (Discrete (b'.unop ⟶ πAU)))) h.choose_spec.1.symm)
              snd := 𝟙 _
              w := lequiv_counit_inv_w (b.app ⟨b'⟩).toFunctor (ιD_stack.app ⟨b'⟩).toFunctor
                (t.app ⟨b'⟩).toFunctor (D.W.objects.prop ⟨b'⟩).fullyFaithfulι
                _ _ _ X.iso }
          hom_inv_id := by ext <;> exact CategoryTheory.Discrete.hom_eq
          inv_hom_id := by ext <;> exact CategoryTheory.Discrete.hom_eq })
        (fun _ => by ext <;> exact CategoryTheory.Discrete.hom_eq) }
  let R_D : SpaceRep t_ZA t :=
    { space := R1.space
      isAlgebraicSpace := R1.isAlgebraicSpace
      equiv := fun b' => R1.equiv b' ⋙ (Lequiv b').inverse
      isEquivalence := fun b' => by
        let _ := R1.isEquivalence b'
        exact ((R1.equiv b').asEquivalence.trans (Lequiv b').symm).isEquivalence_functor
      naturality := fun {b₁ b₂} u =>
        let hLnat : L_pb b₁ ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} b
              (t.vcomp ιD_stack) u ≅
            TauCeti.Stack.twoFiberProduct.map.{u + 1, u} t_ZA t u ⋙ L_pb b₂ :=
          NatIso.ofComponents (fun X =>
            { hom :=
                { fst := eqToHom (congrArg (fun g =>
                    (⟨⟨g⟩⟩ : ULift.{u + 1} (Discrete (b₂.unop ⟶ πAU))))
                    (Category.assoc u.unop X.fst.down.as ιA).symm)
                  snd := 𝟙 _
                  w := by
                    have hEqNat : (b.app ⟨b₂⟩).toFunctor.map
                        (eqToHom (congrArg (fun g =>
                          (⟨⟨g⟩⟩ : ULift.{u + 1} (Discrete (b₂.unop ⟶ πAU))))
                          (Category.assoc u.unop X.fst.down.as ιA).symm)) ≫
                        (eqToIso (congrArg (fun k : StackInGroupoids.Hom (schemeStack Z_A) S.X =>
                          (k.app ⟨b₂⟩).toFunctor.obj ⟨⟨u.unop ≫ X.fst.down.as⟩⟩) ht_ZA_comp)).inv ≫
                        (ιD_stack.app ⟨b₂⟩).toFunctor.map ((t_ZA.naturality u.toLoc).hom.toNatTrans.app X.fst) ≫
                        (S.X.toSchPseudofunctor.map u.toLoc).toFunctor.map
                          (eqToIso (congrArg (fun k : StackInGroupoids.Hom (schemeStack Z_A) S.X =>
                            (k.app ⟨b₁⟩).toFunctor.obj X.fst) ht_ZA_comp)).hom =
                        (b.naturality u.toLoc).hom.toNatTrans.app ⟨⟨X.fst.down.as ≫ ιA⟩⟩ := by
                      have hleft : ((t_ZA.vcomp (D.W.inclusionOver S).left).naturality
                            u.toLoc).hom.toNatTrans.app X.fst =
                          (ιD_stack.app ⟨b₂⟩).toFunctor.map ((t_ZA.naturality u.toLoc).hom.toNatTrans.app X.fst) :=
                        (Pseudofunctor.StrongTrans.comp_naturality_hom_app
                          t_ZA (D.W.inclusionOver S).left u.toLoc X.fst).trans (Category.comp_id _)
                      have htr := strongTrans_naturality_eq ht_ZA_comp u X.fst
                      have hright := Pseudofunctor.StrongTrans.comp_naturality_hom_app
                        (ofPresheafHom (yoneda.map ιA)) b u.toLoc X.fst
                      have htr' := htr.trans hright
                      rw [hleft] at htr'
                      exact (congrArg _ htr').trans
                        (map_comp_self_id (b.app ⟨b₂⟩).toFunctor _ _ _ CategoryTheory.Discrete.hom_eq)
                    have ht_inv : ((t.vcomp ιD_stack).naturality u.toLoc).inv.toNatTrans.app X.snd =
                        (ιD_stack.app ⟨b₂⟩).toFunctor.map ((t.naturality u.toLoc).inv.toNatTrans.app X.snd) :=
                      (Pseudofunctor.StrongTrans.comp_naturality_inv_app
                        t ιD_stack u.toLoc X.snd).trans (Category.id_comp _)
                    have hL_E : (ιD_stack.app ⟨b₂⟩).toFunctor.map
                          (TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} t_ZA t u X).hom =
                        (ιD_stack.app ⟨b₂⟩).toFunctor.map
                            ((t_ZA.naturality u.toLoc).hom.toNatTrans.app X.fst) ≫
                          (S.X.toSchPseudofunctor.map u.toLoc).toFunctor.map
                            ((ιD_stack.app ⟨b₁⟩).toFunctor.map X.iso.hom) ≫
                          ((t.vcomp ιD_stack).naturality u.toLoc).inv.toNatTrans.app X.snd := by
                      rw [TauCeti.Stack.twoFiberProduct.mapIso_hom.{u + 1, u} t_ZA t u X,
                        CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, ← ht_inv]
                      rfl
                    have hR_E : (TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} b (t.vcomp ιD_stack) u
                          ((L_pb b₁).obj X)).hom =
                        (b.naturality u.toLoc).hom.toNatTrans.app ⟨⟨X.fst.down.as ≫ ιA⟩⟩ ≫
                          (S.X.toSchPseudofunctor.map u.toLoc).toFunctor.map
                            ((eqToIso (congrArg (fun k : StackInGroupoids.Hom (schemeStack Z_A) S.X =>
                              (k.app ⟨b₁⟩).toFunctor.obj X.fst) ht_ZA_comp)).inv ≫
                              (ιD_stack.app ⟨b₁⟩).toFunctor.map X.iso.hom) ≫
                          ((t.vcomp ιD_stack).naturality u.toLoc).inv.toNatTrans.app X.snd :=
                      TauCeti.Stack.twoFiberProduct.mapIso_hom.{u + 1, u} b (t.vcomp ιD_stack) u
                        ((L_pb b₁).obj X)
                    exact hlnat_hom_w (S.X.toSchPseudofunctor.map u.toLoc).toFunctor
                      _ _ _ _ _ _ _ hL_E _ _ hR_E _
                      (((t.vcomp ιD_stack).app ⟨b₂⟩).toFunctor.map_id _) hEqNat }
              inv :=
                { fst := eqToHom (congrArg (fun g =>
                    (⟨⟨g⟩⟩ : ULift.{u + 1} (Discrete (b₂.unop ⟶ πAU))))
                    (Category.assoc u.unop X.fst.down.as ιA))
                  snd := 𝟙 _
                  w := by
                    have hEqNat : (b.app ⟨b₂⟩).toFunctor.map
                        (eqToHom (congrArg (fun g =>
                          (⟨⟨g⟩⟩ : ULift.{u + 1} (Discrete (b₂.unop ⟶ πAU))))
                          (Category.assoc u.unop X.fst.down.as ιA))) ≫
                        (b.naturality u.toLoc).hom.toNatTrans.app ⟨⟨X.fst.down.as ≫ ιA⟩⟩ =
                        (eqToIso (congrArg (fun k : StackInGroupoids.Hom (schemeStack Z_A) S.X =>
                          (k.app ⟨b₂⟩).toFunctor.obj ⟨⟨u.unop ≫ X.fst.down.as⟩⟩) ht_ZA_comp)).inv ≫
                        (ιD_stack.app ⟨b₂⟩).toFunctor.map ((t_ZA.naturality u.toLoc).hom.toNatTrans.app X.fst) ≫
                        (S.X.toSchPseudofunctor.map u.toLoc).toFunctor.map
                          (eqToIso (congrArg (fun k : StackInGroupoids.Hom (schemeStack Z_A) S.X =>
                            (k.app ⟨b₁⟩).toFunctor.obj X.fst) ht_ZA_comp)).hom := by
                      have hleft : ((t_ZA.vcomp (D.W.inclusionOver S).left).naturality
                            u.toLoc).hom.toNatTrans.app X.fst =
                          (ιD_stack.app ⟨b₂⟩).toFunctor.map ((t_ZA.naturality u.toLoc).hom.toNatTrans.app X.fst) :=
                        (Pseudofunctor.StrongTrans.comp_naturality_hom_app
                          t_ZA (D.W.inclusionOver S).left u.toLoc X.fst).trans (Category.comp_id _)
                      have htr := strongTrans_naturality_eq ht_ZA_comp u X.fst
                      have hright := Pseudofunctor.StrongTrans.comp_naturality_hom_app
                        (ofPresheafHom (yoneda.map ιA)) b u.toLoc X.fst
                      have htr' := htr.trans hright
                      rw [hleft] at htr'
                      exact (congrArg (· ≫ _) (congrArg ((b.app ⟨b₂⟩).toFunctor.map)
                        CategoryTheory.Discrete.hom_eq)).trans htr'.symm
                    have ht_inv : ((t.vcomp ιD_stack).naturality u.toLoc).inv.toNatTrans.app X.snd =
                        (ιD_stack.app ⟨b₂⟩).toFunctor.map ((t.naturality u.toLoc).inv.toNatTrans.app X.snd) :=
                      (Pseudofunctor.StrongTrans.comp_naturality_inv_app
                        t ιD_stack u.toLoc X.snd).trans (Category.id_comp _)
                    have hL_E : (ιD_stack.app ⟨b₂⟩).toFunctor.map
                          (TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} t_ZA t u X).hom =
                        (ιD_stack.app ⟨b₂⟩).toFunctor.map
                            ((t_ZA.naturality u.toLoc).hom.toNatTrans.app X.fst) ≫
                          (S.X.toSchPseudofunctor.map u.toLoc).toFunctor.map
                            ((ιD_stack.app ⟨b₁⟩).toFunctor.map X.iso.hom) ≫
                          ((t.vcomp ιD_stack).naturality u.toLoc).inv.toNatTrans.app X.snd := by
                      rw [TauCeti.Stack.twoFiberProduct.mapIso_hom.{u + 1, u} t_ZA t u X,
                        CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, ← ht_inv]
                      rfl
                    have hR_E : (TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} b (t.vcomp ιD_stack) u
                          ((L_pb b₁).obj X)).hom =
                        (b.naturality u.toLoc).hom.toNatTrans.app ⟨⟨X.fst.down.as ≫ ιA⟩⟩ ≫
                          (S.X.toSchPseudofunctor.map u.toLoc).toFunctor.map
                            ((eqToIso (congrArg (fun k : StackInGroupoids.Hom (schemeStack Z_A) S.X =>
                              (k.app ⟨b₁⟩).toFunctor.obj X.fst) ht_ZA_comp)).inv ≫
                              (ιD_stack.app ⟨b₁⟩).toFunctor.map X.iso.hom) ≫
                          ((t.vcomp ιD_stack).naturality u.toLoc).inv.toNatTrans.app X.snd :=
                      TauCeti.Stack.twoFiberProduct.mapIso_hom.{u + 1, u} b (t.vcomp ιD_stack) u
                        ((L_pb b₁).obj X)
                    exact hlnat_inv_w (S.X.toSchPseudofunctor.map u.toLoc).toFunctor
                      _ _ _ _ _ _ _ hL_E _ _ hR_E _
                      (((t.vcomp ιD_stack).app ⟨b₂⟩).toFunctor.map_id _) hEqNat }
              hom_inv_id := by ext <;> exact CategoryTheory.Discrete.hom_eq
              inv_hom_id := by ext <;> exact CategoryTheory.Discrete.hom_eq })
            (fun _ => by ext <;> exact CategoryTheory.Discrete.hom_eq)
        (Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight (R1.naturality u) (Lequiv b₂).inverse ≪≫
          Functor.associator _ _ _ ≪≫
          Functor.isoWhiskerLeft (R1.equiv b₁)
            ((Functor.leftUnitor _).symm ≪≫
              Functor.isoWhiskerRight (Lequiv b₁).counitIso.symm _ ≪≫
              Functor.associator _ _ _ ≪≫
              Functor.isoWhiskerLeft (Lequiv b₁).inverse
                ((Functor.associator _ _ _).symm ≪≫
                  Functor.isoWhiskerRight hLnat (Lequiv b₂).inverse ≪≫
                  Functor.associator _ _ _ ≪≫
                  Functor.isoWhiskerLeft _ (Lequiv b₂).unitIso.symm ≪≫
                  Functor.rightUnitor _)) ≪≫
          (Functor.associator _ _ _).symm }
  refine ⟨R_D, ?_⟩
  change HoldsViaSome @Etale R1.toBase
  exact hR1

/-- Step C3: Verify `hLocIso` on `S_L = Z_D ×_{Spec L} Spec F₀` using `genericChartFibre_localIso`
on `U_DA ⊆ Z_A` and apply `fiber_stabilizer_rank_mul`. -/
private theorem chart_divisor_local_iso_rank
    {K : Type u} [Field K] {X : StackOver (Spec (CommRingCat.of K))}
    {W : IntegralClosedSubstack X} (ν : normalizationDatum X W)
    (D : IntegralClosedSubstack ν.source)
    (Wloc : StackInGroupoids.{u}) (hWloc : IsAlgebraicStack Wloc)
    (gC : StackInGroupoids.Hom Wloc ν.source.X)
    (hStab : IsStabilizerPreserving gC)
    (U0 V0 : Scheme.{u}) (v0 : StackInGroupoids.Hom (schemeStack V0) Wloc)
    (w0 : StackInGroupoids.Hom Wloc (schemeStack U0))
    (NC : AlgSpace.{u})
    (πC : StackInGroupoids.Hom ν.source.X (ofAlgSpace NC))
    (fC : AlgSpace.ofScheme.obj U0 ⟶ NC)
    (hcart : IsTwoCartesian gC w0 πC (ofPresheafHom fC.hom))
    (q0 : V0 ⟶ U0) (hq0 : q0 = yoneda.preimage (homOfStrongTrans (v0.vcomp w0)))
    (πAU : Scheme.{u})
    (bA : StackInGroupoids.Hom (schemeStack πAU) Wloc)
    (hbAgC_et : IsRepresentableWith (HoldsViaSome @Etale) (bA.vcomp gC))
    (cA : πAU ⟶ U0) (hcA : cA = yoneda.preimage (homOfStrongTrans (bA.vcomp w0)))
    (πVU : Scheme.{u}) (α : πVU ⟶ V0) (β : πVU ⟶ πAU)
    [Etale α] [Surjective α]
    (hmodV : Nonempty (Pseudofunctor.StrongTrans.Modification
      ((HodgeAtoms.schemeStackMap β).vcomp bA)
      ((HodgeAtoms.schemeStackMap α).vcomp v0)))
    (u0 : U0)
    [IsDomain (U0.presheaf.stalk u0)] [IsDiscreteValuationRing (U0.presheaf.stalk u0)]
    (Z_D : Scheme.{u}) [IsAffine Z_D]
    (ιD : Z_D ⟶ Limits.pullback q0 (U0.fromSpecStalk u0))
    [AlgebraicGeometry.IsClosedImmersion ιD]
    (hZD_mem : ∀ (T : Scheme.{u}) (u : T ⟶ Limits.pullback q0 (U0.fromSpecStalk u0)),
      (∃ v : T ⟶ Z_D, v ≫ ιD = u) ↔
        D.W.objects.prop ⟨op T⟩
          (((v0.vcomp gC).app ⟨op T⟩).toFunctor.obj
            ⟨⟨u ≫ Limits.pullback.fst q0 (U0.fromSpecStalk u0)⟩⟩))
    (hMaxKer : IsLocalRing.maximalIdeal (U0.presheaf.stalk u0) ≤
      RingHom.ker (((Scheme.ΓSpecIso (U0.presheaf.stalk u0)).inv ≫
        (Limits.pullback.snd q0 (U0.fromSpecStalk u0)).appTop ≫ ιD.appTop).hom))
    (p0 : πAU)
    [IsDomain (πAU.presheaf.stalk p0)] [IsDiscreteValuationRing (πAU.presheaf.stalk p0)]
    (A_D B_V : Scheme.{u}) (g_DV : A_D ⟶ B_V)
    [AlgebraicGeometry.IsIntegral A_D] [AlgebraicGeometry.IsIntegral B_V]
    [IsDominant g_DV] [IsAffine A_D] [Nonempty A_D] [IsAffine B_V] [Nonempty B_V]
    (jA : yoneda.obj A_D ⟶ (selectedCoarseDenseAffineOpen ν.source D).1.left.obj)
    (hjA_open : MorphismProperty.presheaf @IsOpenImmersion jA)
    (hjA_dense : DenseRange (Points.map jA))
    (ψ : B_V.functionField →+* IsLocalRing.ResidueField (U0.presheaf.stalk u0))
    (hFieldL :
      letI : Algebra B_V.functionField A_D.functionField :=
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap g_DV).hom.toAlgebra
      letI : Algebra B_V.functionField (IsLocalRing.ResidueField (U0.presheaf.stalk u0)) :=
        ψ.toAlgebra
      IsField (TensorProduct B_V.functionField (IsLocalRing.ResidueField (U0.presheaf.stalk u0))
        A_D.functionField))
    (t_ZD : StackInGroupoids.Hom (schemeStack Z_D) D.W.toStack)
    (h_ZD : Z_D ⟶ A_D)
    (ψ₂ : A_D.functionField →+* Γ(Z_D, ⊤))
    (φL_ZD :
      letI : Algebra B_V.functionField A_D.functionField :=
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap g_DV).hom.toAlgebra
      letI : Algebra B_V.functionField (IsLocalRing.ResidueField (U0.presheaf.stalk u0)) :=
        ψ.toAlgebra
      TensorProduct B_V.functionField (IsLocalRing.ResidueField (U0.presheaf.stalk u0))
        A_D.functionField →+* Γ(Z_D, ⊤))
    (ht_ZD_comp : t_ZD.vcomp (D.W.inclusionOver ν.source).left =
      ((HodgeAtoms.schemeStackMap (ιD ≫ Limits.pullback.fst q0 (U0.fromSpecStalk u0))).vcomp v0).vcomp gC)
    (hh_ZD_jA : yoneda.map h_ZD ≫ jA =
      homOfStrongTrans (t_ZD.vcomp (selectedCoarseDenseAffineOpen ν.source D).2.1.left))
    (hSpec_compat : Spec.map (CommRingCat.ofHom ψ₂) ≫ A_D.fromSpecStalk (genericPoint A_D) =
      Z_D.isoSpec.inv ≫ h_ZD)
    (hιDqR : ιD ≫ Limits.pullback.snd q0 (U0.fromSpecStalk u0) =
      Z_D.isoSpec.hom ≫ Spec.map ((Scheme.ΓSpecIso (U0.presheaf.stalk u0)).inv ≫
        (Limits.pullback.snd q0 (U0.fromSpecStalk u0)).appTop ≫ ιD.appTop))
    (hφL_ZD_tmul :
      letI : Algebra B_V.functionField A_D.functionField :=
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap g_DV).hom.toAlgebra
      letI : Algebra B_V.functionField (IsLocalRing.ResidueField (U0.presheaf.stalk u0)) :=
        ψ.toAlgebra
      ∀ (x : IsLocalRing.ResidueField (U0.presheaf.stalk u0)) (y : A_D.functionField),
        φL_ZD (x ⊗ₜ[B_V.functionField] y) =
          Ideal.Quotient.lift (IsLocalRing.maximalIdeal (U0.presheaf.stalk u0))
            ((Scheme.ΓSpecIso (U0.presheaf.stalk u0)).inv ≫
              (Limits.pullback.snd q0 (U0.fromSpecStalk u0)).appTop ≫ ιD.appTop).hom
            (fun r hr => RingHom.mem_ker.mp (hMaxKer hr)) x * ψ₂ y)
    (Z_A : Scheme.{u}) (ιA : Z_A ⟶ πAU)
    [AlgebraicGeometry.IsClosedImmersion ιA] [AlgebraicGeometry.IsReduced Z_A]
    (hZA_mem : ∀ (T : Scheme.{u}) (u : T ⟶ πAU),
      (∃ v : T ⟶ Z_A, v ≫ ιA = u) ↔
        D.W.objects.prop ⟨op T⟩ (((bA.vcomp gC).app ⟨op T⟩).toFunctor.obj ⟨⟨u⟩⟩))
    (t_ZA : StackInGroupoids.Hom (schemeStack Z_A) D.W.toStack)
    (ht_ZA_comp : t_ZA.vcomp (D.W.inclusionOver ν.source).left =
      (ofPresheafHom (yoneda.map ιA)).vcomp (bA.vcomp gC))
    (u_F0_ZA : Spec (CommRingCat.of (IsLocalRing.ResidueField (πAU.presheaf.stalk p0))) ⟶ Z_A)
    (hu_F0_ZA_ιA : u_F0_ZA ≫ ιA =
      Spec.map (CommRingCat.ofHom (IsLocalRing.residue (πAU.presheaf.stalk p0))) ≫
        πAU.fromSpecStalk p0)
    (rD : StackInGroupoids.Hom
      (schemeStack (Spec (CommRingCat.of (IsLocalRing.ResidueField (πAU.presheaf.stalk p0)))))
      D.W.toStack)
    (hrD_comp :
      let A := πAU.presheaf.stalk p0
      let F₀ := IsLocalRing.ResidueField A
      let κ₀ : Spec (CommRingCat.of F₀) ⟶ Spec A :=
        Spec.map (CommRingCat.ofHom (IsLocalRing.residue A))
      let r₀ : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F₀))) Wloc :=
        (HodgeAtoms.schemeStackMap κ₀).vcomp
          ((HodgeAtoms.schemeStackMap (πAU.fromSpecStalk p0)).vcomp bA)
      rD.vcomp (D.W.inclusionOver ν.source).left = r₀.vcomp gC)
    (hrD_gen : @closure (dmFiniteTypeProperStacks.points D.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology D.W.toStack)
      {StackPoints.ofScheme rD (IsLocalRing.closedPoint (IsLocalRing.ResidueField (πAU.presheaf.stalk p0)))} =
        Set.univ)
    (φ_A : Spec (CommRingCat.of (IsLocalRing.ResidueField (πAU.presheaf.stalk p0))) ⟶ A_D)
    (hφ_A_pt : φ_A (IsLocalRing.closedPoint (IsLocalRing.ResidueField (πAU.presheaf.stalk p0))) =
      genericPoint A_D)
    (hφ_A_mod : Nonempty (Pseudofunctor.StrongTrans.Modification
      (rD.vcomp (selectedCoarseDenseAffineOpen ν.source D).2.1.left)
      (ofPresheafHom (yoneda.map φ_A ≫ jA))))
    (hφ_A_eq : yoneda.map φ_A ≫ jA =
      homOfStrongTrans (rD.vcomp (selectedCoarseDenseAffineOpen ν.source D).2.1.left))
    (φ_κF : IsLocalRing.ResidueField (U0.presheaf.stalk u0) →+*
      IsLocalRing.ResidueField (πAU.presheaf.stalk p0))
    (ψ_A : A_D.functionField →+* IsLocalRing.ResidueField (πAU.presheaf.stalk p0))
    (φ_LF :
      letI : Algebra B_V.functionField A_D.functionField :=
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap g_DV).hom.toAlgebra
      letI : Algebra B_V.functionField (IsLocalRing.ResidueField (U0.presheaf.stalk u0)) :=
        ψ.toAlgebra
      TensorProduct B_V.functionField (IsLocalRing.ResidueField (U0.presheaf.stalk u0))
        A_D.functionField →+* IsLocalRing.ResidueField (πAU.presheaf.stalk p0))
    (hSpec_φA : Spec.map (CommRingCat.ofHom ψ_A) ≫ A_D.fromSpecStalk (genericPoint A_D) = φ_A)
    (hSpec_κF : Spec.map (CommRingCat.ofHom φ_κF) ≫
      Spec.map (CommRingCat.ofHom (IsLocalRing.residue (U0.presheaf.stalk u0))) ≫
        U0.fromSpecStalk u0 =
      Spec.map (CommRingCat.ofHom (IsLocalRing.residue (πAU.presheaf.stalk p0))) ≫
        πAU.fromSpecStalk p0 ≫ cA)
    (hφ_LF_tmul :
      letI : Algebra B_V.functionField A_D.functionField :=
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap g_DV).hom.toAlgebra
      letI : Algebra B_V.functionField (IsLocalRing.ResidueField (U0.presheaf.stalk u0)) :=
        ψ.toAlgebra
      ∀ (x : IsLocalRing.ResidueField (U0.presheaf.stalk u0)) (y : A_D.functionField),
        φ_LF (x ⊗ₜ[B_V.functionField] y) = φ_κF x * ψ_A y)
    (T₀ : Scheme.{u})
    (R_ZD :
      let A := πAU.presheaf.stalk p0
      let F₀ := IsLocalRing.ResidueField A
      let κ₀ : Spec (CommRingCat.of F₀) ⟶ Spec A :=
        Spec.map (CommRingCat.ofHom (IsLocalRing.residue A))
      let pVR : Limits.pullback q0 (U0.fromSpecStalk u0) ⟶ V0 :=
        Limits.pullback.fst q0 (U0.fromSpecStalk u0)
      let a_ZD : StackInGroupoids.Hom (schemeStack Z_D) Wloc :=
        (HodgeAtoms.schemeStackMap (ιD ≫ pVR)).vcomp v0
      let r₀ : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F₀))) Wloc :=
        (HodgeAtoms.schemeStackMap κ₀).vcomp
          ((HodgeAtoms.schemeStackMap (πAU.fromSpecStalk p0)).vcomp bA)
      SpaceRep a_ZD r₀)
    (eT₀ : yoneda.obj T₀ ≅ R_ZD.space)
    (k_L :
      letI : Algebra B_V.functionField A_D.functionField :=
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap g_DV).hom.toAlgebra
      letI : Algebra B_V.functionField (IsLocalRing.ResidueField (U0.presheaf.stalk u0)) :=
        ψ.toAlgebra
      let L := TensorProduct B_V.functionField (IsLocalRing.ResidueField (U0.presheaf.stalk u0))
        A_D.functionField
      let s_ZD : Z_D ⟶ Spec (CommRingCat.of L) :=
        Z_D.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom φL_ZD)
      let φ_L : Spec (CommRingCat.of (IsLocalRing.ResidueField (πAU.presheaf.stalk p0))) ⟶
          Spec (CommRingCat.of L) :=
        Spec.map (CommRingCat.ofHom φ_LF)
      T₀ ⟶ Limits.pullback s_ZD φ_L)
    [IsFinite (Z_D.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom φL_ZD))]
    [Flat (Z_D.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom φL_ZD))]
    [IsFinite (k_L ≫ Limits.pullback.snd
      (Z_D.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom φL_ZD))
      (Spec.map (CommRingCat.ofHom φ_LF)))]
    (hk_fst : yoneda.preimage (eT₀.hom ≫ R_ZD.toSource) =
      k_L ≫ Limits.pullback.fst
        (Z_D.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom φL_ZD))
        (Spec.map (CommRingCat.ofHom φ_LF)))
    (hk_snd : yoneda.preimage (eT₀.hom ≫ R_ZD.toBase) =
      k_L ≫ Limits.pullback.snd
        (Z_D.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom φL_ZD))
        (Spec.map (CommRingCat.ofHom φ_LF))) :
    letI : Algebra B_V.functionField A_D.functionField :=
      (AlgebraicGeometry.Scheme.Hom.functionFieldMap g_DV).hom.toAlgebra
    letI : Algebra B_V.functionField (IsLocalRing.ResidueField (U0.presheaf.stalk u0)) :=
      ψ.toAlgebra
    let L := TensorProduct B_V.functionField (IsLocalRing.ResidueField (U0.presheaf.stalk u0))
      A_D.functionField
    let s_ZD : Z_D ⟶ Spec (CommRingCat.of L) :=
      Z_D.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom φL_ZD)
    let φ_L : Spec (CommRingCat.of (IsLocalRing.ResidueField (πAU.presheaf.stalk p0))) ⟶
        Spec (CommRingCat.of L) :=
      Spec.map (CommRingCat.ofHom φ_LF)
    let xF := IsLocalRing.closedPoint (IsLocalRing.ResidueField (πAU.presheaf.stalk p0))
    (Limits.pullback.snd s_ZD φ_L).finrank xF * genericStabilizerOrder ν.source D =
      (k_L ≫ Limits.pullback.snd s_ZD φ_L).finrank xF := by
  classical
  let R : CommRingCat.{u} := U0.presheaf.stalk u0
  let κ : Type u := IsLocalRing.ResidueField R
  let ρR : Spec R ⟶ U0 := U0.fromSpecStalk u0
  let VR : Scheme.{u} := Limits.pullback q0 ρR
  let qR : VR ⟶ Spec R := Limits.pullback.snd q0 ρR
  let pVR : VR ⟶ V0 := Limits.pullback.fst q0 ρR
  let φD : R ⟶ Γ(Z_D, ⊤) := (Scheme.ΓSpecIso R).inv ≫ qR.appTop ≫ ιD.appTop
  let A : CommRingCat.{u} := πAU.presheaf.stalk p0
  let F₀ : Type u := IsLocalRing.ResidueField A
  let ρA : Spec A ⟶ πAU := πAU.fromSpecStalk p0
  let κ₀ : Spec (CommRingCat.of F₀) ⟶ Spec A :=
    Spec.map (CommRingCat.ofHom (IsLocalRing.residue A))
  let xF : Spec (CommRingCat.of F₀) := IsLocalRing.closedPoint F₀
  let r₀ : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F₀))) Wloc :=
    (HodgeAtoms.schemeStackMap κ₀).vcomp ((HodgeAtoms.schemeStackMap ρA).vcomp bA)
  let a_ZD : StackInGroupoids.Hom (schemeStack Z_D) Wloc :=
    (HodgeAtoms.schemeStackMap (ιD ≫ pVR)).vcomp v0
  let M_D : AlgSpace.{u} := (selectedCoarseDenseAffineOpen ν.source D).1.left
  let π_D : StackInGroupoids.Hom D.W.toStack (ofAlgSpace M_D) :=
    (selectedCoarseDenseAffineOpen ν.source D).2.1.left
  let m_ZD : yoneda.obj Z_D ⟶ M_D.obj := homOfStrongTrans (t_ZD.vcomp π_D)
  let m_ZA : yoneda.obj Z_A ⟶ M_D.obj := homOfStrongTrans (t_ZA.vcomp π_D)
  have ht_ZA_πD : t_ZA.vcomp π_D = ofPresheafHom m_ZA := by
    apply strongTrans_eq_of_pt; intro T x; rfl
  let ιD_stack : StackInGroupoids.Hom D.W.toStack ν.source.X := (D.W.inclusionOver ν.source).left
  let K₁ : CommRingCat.{u} := B_V.functionField
  let K₂ : CommRingCat.{u} := A_D.functionField
  let _ : Algebra K₁ K₂ := (AlgebraicGeometry.Scheme.Hom.functionFieldMap g_DV).hom.toAlgebra
  let _ : Algebra K₁ κ := ψ.toAlgebra
  let L : Type u := TensorProduct K₁ κ K₂
  let _ : Field L := hFieldL.toField
  let s_ZD : Z_D ⟶ Spec (CommRingCat.of L) :=
    Z_D.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom φL_ZD)
  let φ_L : Spec (CommRingCat.of F₀) ⟶ Spec (CommRingCat.of L) :=
    Spec.map (CommRingCat.ofHom φ_LF)
  have hr₀_w0 : homOfStrongTrans (r₀.vcomp w0) = yoneda.map (κ₀ ≫ ρA ≫ cA) := by
    ext T x; cases T with | op T =>
    change pt (yoneda.obj U0) ((w0.app ⟨op T⟩).toFunctor.obj
      ((bA.app ⟨op T⟩).toFunctor.obj ⟨⟨(x ≫ κ₀) ≫ ρA⟩⟩)) = _
    rw [hnatU0_aux w0 bA _, ← hcA]; simp only [Category.assoc]; rfl
  -- Prepare `genericChartFibre_localIso` on `U_DA ⊆ Z_A` over `A_D`.
  let U_DA : Scheme.{u} := hjA_open.rep.pullback m_ZA
  let ι_UDA : U_DA ⟶ Z_A := hjA_open.rep.snd m_ZA
  let s_DA : U_DA ⟶ A_D := yoneda.preimage (hjA_open.rep.fst m_ZA)
  have hι_UDA_open : IsOpenImmersion ι_UDA := hjA_open.property_snd m_ZA
  have hpb_UDA : IsPullback (yoneda.map s_DA) (yoneda.map ι_UDA) jA m_ZA := by
    have h := hjA_open.rep.isPullback m_ZA
    rwa [← yoneda.map_preimage (hjA_open.rep.fst m_ZA)] at h
  have hUDA_red : AlgebraicGeometry.IsReduced U_DA :=
    Stacks.AlgebraicGeometry.isReduced_of_etale ι_UDA
  let a_UDA : StackInGroupoids.Hom (schemeStack U_DA) D.W.toStack :=
    (HodgeAtoms.schemeStackMap ι_UDA).vcomp t_ZA
  have ha_UDA_et : IsRepresentableWith (HoldsViaSome @Etale) a_UDA := by
    have hιU_et : IsRepresentableWith (HoldsViaSome @Etale) (HodgeAtoms.schemeStackMap ι_UDA) := by
      rw [HodgeAtoms.schemeStackMap_def, ← AlgSpace.ofScheme_map_hom ι_UDA]
      exact isRepresentableEtale_of_presheaf (Y := U_DA) (W := AlgSpace.ofScheme.obj Z_A)
        (AlgSpace.ofScheme.map ι_UDA).hom (by
          rw [AlgSpace.ofScheme_map_hom]
          exact MorphismProperty.relative_map (P := @Etale) (F := yoneda) (f := ι_UDA) inferInstance)
    have ht_ZA_et : IsRepresentableWith (HoldsViaSome @Etale) t_ZA :=
      closedSubstack_lift_representableEtale D ιA (bA.vcomp gC) hbAgC_et hZA_mem t_ZA ht_ZA_comp
    exact compositionRepresentableEtale (HodgeAtoms.schemeStackMap ι_UDA) t_ZA hιU_et ht_ZA_et
  have hco_UDA : Nonempty (Pseudofunctor.StrongTrans.Modification
      (a_UDA.vcomp π_D) (ofPresheafHom (yoneda.map s_DA ≫ jA))) := by
    apply nonempty_modification_of_eq
    apply strongTrans_eq_of_pt; intro T x
    change pt M_D.obj (((a_UDA.vcomp π_D).app ⟨op T⟩).toFunctor.obj x) =
      (yoneda.map s_DA ≫ jA).app (op T) x.down.as
    have h1 : pt M_D.obj (((a_UDA.vcomp π_D).app ⟨op T⟩).toFunctor.obj x) =
        pt M_D.obj (((t_ZA.vcomp π_D).app ⟨op T⟩).toFunctor.obj ⟨⟨x.down.as ≫ ι_UDA⟩⟩) := rfl
    rw [h1, ht_ZA_πD]
    change (yoneda.map ι_UDA ≫ m_ZA).app (op T) x.down.as = _
    rw [← hpb_UDA.w]
  have hs_DA_dom : IsDominant s_DA := by
    have hu_ZA_mZA : yoneda.map u_F0_ZA ≫ m_ZA = yoneda.map φ_A ≫ jA := by
      rw [hφ_A_eq]
      ext T t; cases T with | op T =>
      have hObjEq : (ιD_stack.app ⟨op T⟩).toFunctor.obj
            ((t_ZA.app ⟨op T⟩).toFunctor.obj ⟨⟨t ≫ u_F0_ZA⟩⟩) =
          (ιD_stack.app ⟨op T⟩).toFunctor.obj
            ((rD.app ⟨op T⟩).toFunctor.obj ⟨⟨t⟩⟩) := by
        have hA := congrArg (fun k : StackInGroupoids.Hom (schemeStack Z_A) ν.source.X =>
          (k.app ⟨op T⟩).toFunctor.obj ⟨⟨t ≫ u_F0_ZA⟩⟩) ht_ZA_comp
        have hB := congrArg (fun k : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F₀))) ν.source.X =>
          (k.app ⟨op T⟩).toFunctor.obj ⟨⟨t⟩⟩) hrD_comp
        change ((t_ZA.vcomp (D.W.inclusionOver ν.source).left).app ⟨op T⟩).toFunctor.obj ⟨⟨t ≫ u_F0_ZA⟩⟩ =
          ((rD.vcomp (D.W.inclusionOver ν.source).left).app ⟨op T⟩).toFunctor.obj ⟨⟨t⟩⟩
        rw [hA, hB]
        change ((bA.vcomp gC).app ⟨op T⟩).toFunctor.obj ⟨⟨(t ≫ u_F0_ZA) ≫ ιA⟩⟩ =
          ((bA.vcomp gC).app ⟨op T⟩).toFunctor.obj ⟨⟨(t ≫ κ₀) ≫ ρA⟩⟩
        congr 1; apply ULift.ext; apply Discrete.ext
        simp only [Category.assoc]
        exact congrArg (t ≫ ·) hu_F0_ZA_ιA
      let isoD : ((t_ZA.app ⟨op T⟩).toFunctor.obj ⟨⟨t ≫ u_F0_ZA⟩⟩) ≅
          ((rD.app ⟨op T⟩).toFunctor.obj ⟨⟨t⟩⟩) :=
        (D.W.objects.prop ⟨op T⟩).fullyFaithfulι.preimageIso (eqToIso hObjEq)
      exact hom_eq M_D.obj ((π_D.app ⟨op T⟩).toFunctor.map isoD.hom)
    let uF_DA : Spec (CommRingCat.of F₀) ⟶ U_DA :=
      yoneda.preimage (hpb_UDA.lift (yoneda.map φ_A) (yoneda.map u_F0_ZA) hu_ZA_mZA.symm)
    have huF_sDA : uF_DA ≫ s_DA = φ_A := by
      apply yoneda.map_injective; rw [Functor.map_comp, yoneda.map_preimage]
      exact hpb_UDA.lift_fst _ _ _
    have hgen_mem : genericPoint A_D ∈ Set.range s_DA := by
      refine ⟨uF_DA xF, ?_⟩
      change (uF_DA ≫ s_DA) xF = _
      rw [huF_sDA, hφ_A_pt]
    refine ⟨?_⟩
    rw [denseRange_iff_closure_range, Set.eq_univ_iff_forall]
    intro z
    exact closure_mono (Set.singleton_subset_iff.mpr hgen_mem)
      (by rw [genericPoint_spec A_D]; trivial)
  have hLocUDA := genericChartFibre_localIso D U_DA A_D s_DA a_UDA ha_UDA_et jA hjA_open
    hjA_dense hco_UDA hUDA_red inferInstance hs_DA_dom F₀ rD hrD_gen φ_A hφ_A_pt hφ_A_mod
  have hLocIso : ∀ x : (Limits.pullback s_ZD φ_L : Scheme.{u}),
      ∃ (V : Scheme.{u}) (v : V ⟶ (Limits.pullback s_ZD φ_L : Scheme.{u})),
        IsAffine V ∧ Etale v ∧ x ∈ Set.range v ∧
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((HodgeAtoms.schemeStackMap (v ≫ Limits.pullback.fst s_ZD φ_L)).vcomp a_ZD)
          ((HodgeAtoms.schemeStackMap (v ≫ Limits.pullback.snd s_ZD φ_L)).vcomp r₀)) := by
    intro x
    let S_L : Scheme.{u} := Limits.pullback s_ZD φ_L
    let S_Z : Scheme.{u} := Limits.pullback α (Limits.pullback.fst s_ZD φ_L ≫ ιD ≫ pVR)
    let α_S : S_Z ⟶ S_L := Limits.pullback.snd α (Limits.pullback.fst s_ZD φ_L ≫ ιD ≫ pVR)
    have : Etale α_S := inferInstance
    have : Surjective α_S := inferInstance
    obtain ⟨z, hz⟩ := Surjective.surj (f := α_S) x
    let p_πV : S_Z ⟶ πVU := Limits.pullback.fst α (Limits.pullback.fst s_ZD φ_L ≫ ιD ≫ pVR)
    let p_F : S_Z ⟶ Spec (CommRingCat.of F₀) := α_S ≫ Limits.pullback.snd s_ZD φ_L
    obtain ⟨mV⟩ := hmodV
    have hSZ_in_D : D.W.objects.prop ⟨op S_Z⟩
        (((bA.vcomp gC).app ⟨op S_Z⟩).toFunctor.obj ⟨⟨p_πV ≫ β⟩⟩) := by
      have hiso : ((v0.vcomp gC).app ⟨op S_Z⟩).toFunctor.obj ⟨⟨p_πV ≫ α⟩⟩ ≅
          ((bA.vcomp gC).app ⟨op S_Z⟩).toFunctor.obj ⟨⟨p_πV ≫ β⟩⟩ :=
        (gC.app ⟨op S_Z⟩).toFunctor.mapIso
          (@asIso _ _ _ _ ((mV.app ⟨op S_Z⟩).toNatTrans.app ⟨⟨p_πV⟩⟩)
            (Wloc.isGroupoid S_Z |>.all_isIso _)).symm
      have hα_eq : p_πV ≫ α = (α_S ≫ Limits.pullback.fst s_ZD φ_L ≫ ιD) ≫ pVR := by
        simpa only [Category.assoc] using Limits.pullback.condition (f := α)
          (g := Limits.pullback.fst s_ZD φ_L ≫ ιD ≫ pVR)
      have hpropV : D.W.objects.prop ⟨op S_Z⟩
          (((v0.vcomp gC).app ⟨op S_Z⟩).toFunctor.obj ⟨⟨p_πV ≫ α⟩⟩) := by
        rw [hα_eq]
        exact (hZD_mem S_Z (α_S ≫ Limits.pullback.fst s_ZD φ_L ≫ ιD)).mp
          ⟨α_S ≫ Limits.pullback.fst s_ZD φ_L, by simp only [Category.assoc]⟩
      have := D.W.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms ⟨op S_Z⟩
      exact ((D.W.objects.prop ⟨op S_Z⟩).prop_iff_of_iso hiso).mp hpropV
    obtain ⟨hZ_ZA, hhZ_ZA⟩ := (hZA_mem S_Z (p_πV ≫ β)).mpr hSZ_in_D
    have hSL_AD : Limits.pullback.fst s_ZD φ_L ≫ h_ZD =
        Limits.pullback.snd s_ZD φ_L ≫ φ_A := by
      have hcond := Limits.pullback.condition (f := s_ZD) (g := φ_L)
      let incR : K₂ →+* L := (Algebra.TensorProduct.includeRight (R := K₁) (A := κ) (B := K₂)).toRingHom
      let i_K2_L : Spec (CommRingCat.of L) ⟶ A_D :=
        Spec.map (CommRingCat.ofHom incR) ≫ A_D.fromSpecStalk (genericPoint A_D)
      have h1 : s_ZD ≫ i_K2_L = h_ZD := by
        dsimp only [s_ZD, i_K2_L]
        have hcomp : Spec.map (CommRingCat.ofHom φL_ZD) ≫ Spec.map (CommRingCat.ofHom incR) =
            Spec.map (CommRingCat.ofHom ψ₂) := by
          rw [← Spec.map_comp]
          congr 1
          apply CommRingCat.hom_ext; ext y
          change φL_ZD ((1 : κ) ⊗ₜ[K₁] y) = ψ₂ y
          rw [hφL_ZD_tmul (1 : κ) y]
          change (Ideal.Quotient.lift _ _ _) 1 * ψ₂ y = ψ₂ y
          rw [map_one, one_mul]
        rw [Category.assoc, ← Category.assoc (Spec.map _), hcomp, hSpec_compat, Iso.hom_inv_id_assoc]
      have h2 : φ_L ≫ i_K2_L = φ_A := by
        dsimp only [φ_L, i_K2_L]
        have hcomp : Spec.map (CommRingCat.ofHom φ_LF) ≫ Spec.map (CommRingCat.ofHom incR) =
            Spec.map (CommRingCat.ofHom ψ_A) := by
          rw [← Spec.map_comp]
          congr 1
          apply CommRingCat.hom_ext; ext y
          change φ_LF ((1 : κ) ⊗ₜ[K₁] y) = ψ_A y
          rw [hφ_LF_tmul (1 : κ) y, RingHom.map_one, one_mul]
        rw [← Category.assoc, hcomp, hSpec_φA]
      rw [← h1, ← h2, ← Category.assoc, ← Category.assoc, hcond]
      simp only [i_K2_L, Category.assoc]
    have hwZ : yoneda.map (p_F ≫ φ_A) ≫ jA = yoneda.map hZ_ZA ≫ m_ZA := by
      have h1 : yoneda.map (p_F ≫ φ_A) ≫ jA =
          yoneda.map (α_S ≫ Limits.pullback.fst s_ZD φ_L) ≫ m_ZD := by
        dsimp only [m_ZD]
        rw [← hh_ZD_jA, ← Category.assoc, ← Functor.map_comp,
          Category.assoc α_S (Limits.pullback.fst s_ZD φ_L) h_ZD, hSL_AD]
        simp only [p_F, Category.assoc]
      rw [h1]
      have hisoD : ((t_ZD.app ⟨op S_Z⟩).toFunctor.obj ⟨⟨α_S ≫ Limits.pullback.fst s_ZD φ_L⟩⟩) ≅
          ((t_ZA.app ⟨op S_Z⟩).toFunctor.obj ⟨⟨hZ_ZA⟩⟩) := by
        have hα_eq : p_πV ≫ α = (α_S ≫ Limits.pullback.fst s_ZD φ_L ≫ ιD) ≫ pVR := by
          simpa only [Category.assoc] using Limits.pullback.condition (f := α)
            (g := Limits.pullback.fst s_ZD φ_L ≫ ιD ≫ pVR)
        have hisoX : (ιD_stack.app ⟨op S_Z⟩).toFunctor.obj
              ((t_ZD.app ⟨op S_Z⟩).toFunctor.obj ⟨⟨α_S ≫ Limits.pullback.fst s_ZD φ_L⟩⟩) ≅
            (ιD_stack.app ⟨op S_Z⟩).toFunctor.obj
              ((t_ZA.app ⟨op S_Z⟩).toFunctor.obj ⟨⟨hZ_ZA⟩⟩) := by
          have hL : (ιD_stack.app ⟨op S_Z⟩).toFunctor.obj
                ((t_ZD.app ⟨op S_Z⟩).toFunctor.obj ⟨⟨α_S ≫ Limits.pullback.fst s_ZD φ_L⟩⟩) =
              ((v0.vcomp gC).app ⟨op S_Z⟩).toFunctor.obj ⟨⟨p_πV ≫ α⟩⟩ := by
            have hA := congrArg (fun k : StackInGroupoids.Hom (schemeStack Z_D) ν.source.X =>
              (k.app ⟨op S_Z⟩).toFunctor.obj ⟨⟨α_S ≫ Limits.pullback.fst s_ZD φ_L⟩⟩) ht_ZD_comp
            change ((t_ZD.vcomp (D.W.inclusionOver ν.source).left).app ⟨op S_Z⟩).toFunctor.obj
              ⟨⟨α_S ≫ Limits.pullback.fst s_ZD φ_L⟩⟩ = _
            rw [hA]; change ((v0.vcomp gC).app ⟨op S_Z⟩).toFunctor.obj
              ⟨⟨(α_S ≫ Limits.pullback.fst s_ZD φ_L) ≫ ιD ≫ pVR⟩⟩ = _
            have hα_eq' : (α_S ≫ Limits.pullback.fst s_ZD φ_L) ≫ ιD ≫ pVR = p_πV ≫ α := by
              simpa only [Category.assoc] using hα_eq.symm
            rw [hα_eq']
          have hR : ((bA.vcomp gC).app ⟨op S_Z⟩).toFunctor.obj ⟨⟨p_πV ≫ β⟩⟩ =
              (ιD_stack.app ⟨op S_Z⟩).toFunctor.obj
                ((t_ZA.app ⟨op S_Z⟩).toFunctor.obj ⟨⟨hZ_ZA⟩⟩) := by
            have hB := congrArg (fun k : StackInGroupoids.Hom (schemeStack Z_A) ν.source.X =>
              (k.app ⟨op S_Z⟩).toFunctor.obj ⟨⟨hZ_ZA⟩⟩) ht_ZA_comp
            change _ = ((t_ZA.vcomp (D.W.inclusionOver ν.source).left).app ⟨op S_Z⟩).toFunctor.obj ⟨⟨hZ_ZA⟩⟩
            rw [hB]; change _ = ((bA.vcomp gC).app ⟨op S_Z⟩).toFunctor.obj ⟨⟨hZ_ZA ≫ ιA⟩⟩
            rw [hhZ_ZA]
          exact eqToIso hL ≪≫ (gC.app ⟨op S_Z⟩).toFunctor.mapIso
            (@asIso _ _ _ _ ((mV.app ⟨op S_Z⟩).toNatTrans.app ⟨⟨p_πV⟩⟩)
              (Wloc.isGroupoid S_Z |>.all_isIso _)).symm ≪≫ eqToIso hR
        exact (D.W.objects.prop ⟨op S_Z⟩).fullyFaithfulι.preimageIso hisoX
      have hMD_eq := hom_eq M_D.obj ((π_D.app ⟨op S_Z⟩).toFunctor.map hisoD.hom)
      ext T u; cases T with | op T =>
      have hL := ConcreteCategory.congr_hom
        ((yoneda.map (α_S ≫ Limits.pullback.fst s_ZD φ_L) ≫ m_ZD).naturality u.op) (𝟙 S_Z)
      have hR := ConcreteCategory.congr_hom
        ((yoneda.map hZ_ZA ≫ m_ZA).naturality u.op) (𝟙 S_Z)
      change (yoneda.map (α_S ≫ Limits.pullback.fst s_ZD φ_L) ≫ m_ZD).app (op T) (u ≫ 𝟙 S_Z) =
        M_D.obj.map u.op (pt M_D.obj ((π_D.app ⟨op S_Z⟩).toFunctor.obj
          ((t_ZD.app ⟨op S_Z⟩).toFunctor.obj ⟨⟨𝟙 S_Z ≫ α_S ≫ Limits.pullback.fst s_ZD φ_L⟩⟩))) at hL
      change (yoneda.map hZ_ZA ≫ m_ZA).app (op T) (u ≫ 𝟙 S_Z) =
        M_D.obj.map u.op (pt M_D.obj ((π_D.app ⟨op S_Z⟩).toFunctor.obj
          ((t_ZA.app ⟨op S_Z⟩).toFunctor.obj ⟨⟨𝟙 S_Z ≫ hZ_ZA⟩⟩))) at hR
      rw [Category.comp_id, Category.id_comp] at hL hR
      exact hL.trans ((congrArg (M_D.obj.map u.op) hMD_eq).trans hR.symm)
    let hZ_UDA : S_Z ⟶ U_DA :=
      yoneda.preimage (hpb_UDA.lift (yoneda.map (p_F ≫ φ_A)) (yoneda.map hZ_ZA) hwZ)
    have hZ_UDA_ι : hZ_UDA ≫ ι_UDA = hZ_ZA := by
      apply yoneda.map_injective; rw [Functor.map_comp, yoneda.map_preimage]
      exact hpb_UDA.lift_snd _ _ _
    have hZ_UDA_sDA : hZ_UDA ≫ s_DA = p_F ≫ φ_A := by
      apply yoneda.map_injective; rw [Functor.map_comp, yoneda.map_preimage]
      exact hpb_UDA.lift_fst _ _ _
    let toPbD : S_Z ⟶ Limits.pullback s_DA φ_A := Limits.pullback.lift hZ_UDA p_F hZ_UDA_sDA
    obtain ⟨VW, vW, _, hvW_et, ⟨wW, hwW⟩, ⟨μW⟩⟩ := hLocUDA (toPbD z)
    let Q : Scheme.{u} := Limits.pullback vW toPbD
    let qZ : Q ⟶ S_Z := Limits.pullback.snd vW toPbD
    let qV : Q ⟶ VW := Limits.pullback.fst vW toPbD
    have : Etale qZ := inferInstance
    obtain ⟨q0pt, hq0_vW, hq0_z⟩ := Scheme.Pullback.exists_preimage_pullback wW z hwW
    obtain ⟨jΩ, q0', hq0'⟩ := Q.affineCover.exists_eq q0pt
    let Ω : Scheme.{u} := Q.affineCover.X jΩ
    let ιΩ : Ω ⟶ Q := Q.affineCover.f jΩ
    let v : Ω ⟶ S_L := ιΩ ≫ qZ ≫ α_S
    have hv_et : Etale v :=
      MorphismProperty.comp_mem (@Etale) ιΩ (qZ ≫ α_S)
        (Etale.instOfIsOpenImmersion ιΩ)
        (MorphismProperty.comp_mem (@Etale) qZ α_S inferInstance inferInstance)
    refine ⟨Ω, v, inferInstance, hv_et, ⟨q0', ?_⟩, ?_⟩
    · change α_S (qZ (ιΩ q0')) = x
      rw [hq0', hq0_z, hz]
    · let p1 : StackInGroupoids.Hom (schemeStack Ω) Wloc :=
        (HodgeAtoms.schemeStackMap (v ≫ Limits.pullback.fst s_ZD φ_L)).vcomp a_ZD
      let p2 : StackInGroupoids.Hom (schemeStack Ω) Wloc :=
        (HodgeAtoms.schemeStackMap (v ≫ Limits.pullback.snd s_ZD φ_L)).vcomp r₀
      have hXmod : Nonempty (Pseudofunctor.StrongTrans.Modification (p1.vcomp gC) (p2.vcomp gC)) := by
        have hf1 : (v ≫ Limits.pullback.fst s_ZD φ_L) ≫ ιD ≫ pVR = (ιΩ ≫ qZ ≫ p_πV) ≫ α := by
          simp only [v, Category.assoc]
          rw [← Limits.pullback.condition (f := α) (g := Limits.pullback.fst s_ZD φ_L ≫ ιD ≫ pVR)]
        have hf2 : (ιΩ ≫ qZ ≫ p_πV) ≫ β =
            (ιΩ ≫ qV ≫ vW ≫ Limits.pullback.fst s_DA φ_A) ≫ ι_UDA ≫ ιA := by
          calc (ιΩ ≫ qZ ≫ p_πV) ≫ β = ιΩ ≫ qZ ≫ (p_πV ≫ β) := by simp only [Category.assoc]
            _ = ιΩ ≫ qZ ≫ (hZ_ZA ≫ ιA) := by rw [← hhZ_ZA]
            _ = ιΩ ≫ qZ ≫ ((hZ_UDA ≫ ι_UDA) ≫ ιA) := by rw [← hZ_UDA_ι]
            _ = ιΩ ≫ ((qZ ≫ toPbD) ≫ Limits.pullback.fst s_DA φ_A) ≫ ι_UDA ≫ ιA := by
                simp only [toPbD, Limits.pullback.lift_fst, Category.assoc]
            _ = ιΩ ≫ ((qV ≫ vW) ≫ Limits.pullback.fst s_DA φ_A) ≫ ι_UDA ≫ ιA := by
                rw [Limits.pullback.condition]
            _ = _ := by simp only [Category.assoc]
        have hs2 : v ≫ Limits.pullback.snd s_ZD φ_L =
            ιΩ ≫ qV ≫ vW ≫ Limits.pullback.snd s_DA φ_A := by
          calc v ≫ Limits.pullback.snd s_ZD φ_L = ιΩ ≫ qZ ≫ p_F := by
                simp only [v, p_F, Category.assoc]
            _ = ιΩ ≫ (qZ ≫ toPbD) ≫ Limits.pullback.snd s_DA φ_A := by
                simp only [toPbD, Limits.pullback.lift_snd, Category.assoc]
            _ = ιΩ ≫ (qV ≫ vW) ≫ Limits.pullback.snd s_DA φ_A := by
                rw [Limits.pullback.condition]
            _ = _ := by simp only [Category.assoc]
        let E := StackInGroupoids.yonedaEquiv Ω ν.source.X
        let h_mV_inv : ((v0.app ⟨op Ω⟩).toFunctor.obj ⟨⟨(ιΩ ≫ qZ ≫ p_πV) ≫ α⟩⟩) ≅
            ((bA.app ⟨op Ω⟩).toFunctor.obj ⟨⟨(ιΩ ≫ qZ ≫ p_πV) ≫ β⟩⟩) :=
          (@asIso _ _ _ _ ((mV.app ⟨op Ω⟩).toNatTrans.app ⟨⟨ιΩ ≫ qZ ≫ p_πV⟩⟩)
            (Wloc.isGroupoid Ω |>.all_isIso _)).symm
        let h_μW_obj :
            ((ιD_stack.app ⟨op Ω⟩).toFunctor.obj
              ((a_UDA.app ⟨op Ω⟩).toFunctor.obj
                ⟨⟨ιΩ ≫ qV ≫ vW ≫ Limits.pullback.fst s_DA φ_A⟩⟩)) ≅
            ((ιD_stack.app ⟨op Ω⟩).toFunctor.obj
              ((rD.app ⟨op Ω⟩).toFunctor.obj
                ⟨⟨ιΩ ≫ qV ≫ vW ≫ Limits.pullback.snd s_DA φ_A⟩⟩)) :=
          (ιD_stack.app ⟨op Ω⟩).toFunctor.mapIso
            (@asIso _ _ _ _ ((μW.app ⟨op Ω⟩).toNatTrans.app ⟨⟨ιΩ ≫ qV⟩⟩)
              (D.W.toStack.isGroupoid Ω |>.all_isIso _))
        have hstep1 : E.functor.obj (p1.vcomp gC) =
            (gC.app ⟨op Ω⟩).toFunctor.obj
              ((v0.app ⟨op Ω⟩).toFunctor.obj ⟨⟨(ιΩ ≫ qZ ≫ p_πV) ≫ α⟩⟩) := by
          change (gC.app ⟨op Ω⟩).toFunctor.obj
            ((v0.app ⟨op Ω⟩).toFunctor.obj
              ⟨⟨(𝟙 Ω ≫ v ≫ Limits.pullback.fst s_ZD φ_L) ≫ ιD ≫ pVR⟩⟩) = _
          rw [Category.id_comp, hf1]
        have hstep2 : (gC.app ⟨op Ω⟩).toFunctor.obj
              ((bA.app ⟨op Ω⟩).toFunctor.obj ⟨⟨(ιΩ ≫ qZ ≫ p_πV) ≫ β⟩⟩) =
            (ιD_stack.app ⟨op Ω⟩).toFunctor.obj
              ((a_UDA.app ⟨op Ω⟩).toFunctor.obj
                ⟨⟨ιΩ ≫ qV ≫ vW ≫ Limits.pullback.fst s_DA φ_A⟩⟩) := by
          have hA := congrArg (fun k : StackInGroupoids.Hom (schemeStack Z_A) ν.source.X =>
            (k.app ⟨op Ω⟩).toFunctor.obj
              ⟨⟨(ιΩ ≫ qV ≫ vW ≫ Limits.pullback.fst s_DA φ_A) ≫ ι_UDA⟩⟩) ht_ZA_comp
          rw [hf2]; exact hA.symm
        have hstep3 : (ιD_stack.app ⟨op Ω⟩).toFunctor.obj
              ((rD.app ⟨op Ω⟩).toFunctor.obj
                ⟨⟨ιΩ ≫ qV ≫ vW ≫ Limits.pullback.snd s_DA φ_A⟩⟩) =
            E.functor.obj (p2.vcomp gC) := by
          have hB := congrArg (fun k : StackInGroupoids.Hom
              (schemeStack (Spec (CommRingCat.of F₀))) ν.source.X =>
            (k.app ⟨op Ω⟩).toFunctor.obj
              ⟨⟨ιΩ ≫ qV ≫ vW ≫ Limits.pullback.snd s_DA φ_A⟩⟩) hrD_comp
          change ((rD.vcomp (D.W.inclusionOver ν.source).left).app ⟨op Ω⟩).toFunctor.obj
            ⟨⟨ιΩ ≫ qV ≫ vW ≫ Limits.pullback.snd s_DA φ_A⟩⟩ = _
          rw [hB]
          change ((r₀.vcomp gC).app ⟨op Ω⟩).toFunctor.obj
              ⟨⟨ιΩ ≫ qV ≫ vW ≫ Limits.pullback.snd s_DA φ_A⟩⟩ =
            ((r₀.vcomp gC).app ⟨op Ω⟩).toFunctor.obj
              ⟨⟨𝟙 Ω ≫ v ≫ Limits.pullback.snd s_ZD φ_L⟩⟩
          rw [Category.id_comp, hs2]
        let isoObj : E.functor.obj (p1.vcomp gC) ≅ E.functor.obj (p2.vcomp gC) :=
          eqToIso hstep1 ≪≫ (gC.app ⟨op Ω⟩).toFunctor.mapIso h_mV_inv ≪≫
            eqToIso hstep2 ≪≫ h_μW_obj ≪≫ eqToIso hstep3
        exact ⟨(E.fullyFaithfulFunctor.preimage (X := p1.vcomp gC) (Y := p2.vcomp gC) isoObj.hom).as⟩
      have hUeq : yoneda.preimage (homOfStrongTrans (p1.vcomp w0)) =
          yoneda.preimage (homOfStrongTrans (p2.vcomp w0)) := by
        have h1 : yoneda.preimage (homOfStrongTrans (p1.vcomp w0)) =
            v ≫ Limits.pullback.fst s_ZD φ_L ≫ ιD ≫ pVR ≫ q0 := by
          apply yoneda.map_injective; rw [yoneda.map_preimage]
          ext T t; cases T with | op T =>
          change pt (yoneda.obj U0) ((w0.app ⟨op T⟩).toFunctor.obj
            ((v0.app ⟨op T⟩).toFunctor.obj
              ⟨⟨(t ≫ v ≫ Limits.pullback.fst s_ZD φ_L) ≫ ιD ≫ pVR⟩⟩)) = _
          rw [hnatU0_aux w0 v0 _, ← hq0]; simp only [Category.assoc]; rfl
        have h2 : yoneda.preimage (homOfStrongTrans (p2.vcomp w0)) =
            v ≫ Limits.pullback.snd s_ZD φ_L ≫ κ₀ ≫ ρA ≫ cA := by
          apply yoneda.map_injective; rw [yoneda.map_preimage]
          ext T t; cases T with | op T =>
          change (homOfStrongTrans (r₀.vcomp w0)).app (op T) (t ≫ v ≫ Limits.pullback.snd s_ZD φ_L) =
            (yoneda.map (v ≫ Limits.pullback.snd s_ZD φ_L ≫ κ₀ ≫ ρA ≫ cA)).app (op T) t
          rw [hr₀_w0]
          exact Category.assoc t (v ≫ Limits.pullback.snd s_ZD φ_L) (κ₀ ≫ ρA ≫ cA)
        rw [h1, h2]
        let incL : κ →+* L :=
          (Algebra.TensorProduct.includeLeft (R := K₁) (S := κ) (A := κ) (B := K₂)).toRingHom
        let i_κ_L : Spec (CommRingCat.of L) ⟶ U0 :=
          Spec.map (CommRingCat.ofHom incL) ≫
          Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)) ≫ ρR
        have hL_U0 : ιD ≫ pVR ≫ q0 = s_ZD ≫ i_κ_L := by
          have hpb : pVR ≫ q0 = qR ≫ ρR := Limits.pullback.condition
          rw [hpb, ← Category.assoc, hιDqR]
          dsimp only [s_ZD, i_κ_L]
          have hcomp : Spec.map φD =
              Spec.map (CommRingCat.ofHom φL_ZD) ≫
              Spec.map (CommRingCat.ofHom incL) ≫
              Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)) := by
            rw [← Spec.map_comp, ← Spec.map_comp]
            congr 1
            apply CommRingCat.hom_ext; ext r
            change φD.hom r = φL_ZD (IsLocalRing.residue R r ⊗ₜ[K₁] (1 : K₂))
            rw [hφL_ZD_tmul _ (1 : K₂), map_one, mul_one]; rfl
          rw [hcomp]; simp only [Category.assoc]
        have hR_U0 : κ₀ ≫ ρA ≫ cA = φ_L ≫ i_κ_L := by
          refine hSpec_κF.symm.trans ?_
          dsimp only [φ_L, i_κ_L]
          have hcomp : Spec.map (CommRingCat.ofHom φ_κF) =
              Spec.map (CommRingCat.ofHom φ_LF) ≫
              Spec.map (CommRingCat.ofHom incL) := by
            rw [← Spec.map_comp]
            congr 1
            apply CommRingCat.hom_ext; ext x
            change φ_κF x = φ_LF (x ⊗ₜ[K₁] (1 : K₂))
            rw [hφ_LF_tmul x (1 : K₂), map_one, mul_one]
          rw [hcomp]; simp only [Category.assoc]; rfl
        rw [hL_U0, hR_U0, ← Category.assoc (Limits.pullback.fst s_ZD φ_L),
          ← Category.assoc (Limits.pullback.snd s_ZD φ_L), Limits.pullback.condition]
      exact modification_lift_of_isTwoCartesian gC w0 πC (ofPresheafHom fC.hom) hcart p1 p2
        hXmod hUeq
  have hrD_mod : Nonempty (Pseudofunctor.StrongTrans.Modification
      (rD.vcomp ιD_stack) (r₀.vcomp gC)) :=
    nonempty_modification_of_eq hrD_comp
  have hRank := fiber_stabilizer_rank_mul D Wloc hWloc gC hStab
    Z_D (Spec (CommRingCat.of L)) s_ZD F₀ φ_L
    a_ZD r₀ rD hrD_mod hrD_gen R_ZD T₀ eT₀ k_L hk_fst hk_snd hLocIso
  rw [mul_comm] at hRank
  exact hRank.symm

/-- For a reduced divisor-pullback `ιD : Z_D ↪ VR` over `Spec R`, equips `Γ(Z_D, ⊤)` with a
structure of algebra over the tensor-product residue field `L = κ ⊗_{K(B_V)} K(A_D)` (of dimension
`d` over `κ`) and proves that `qD_rank := dim_L Γ(Z_D, ⊤)` satisfies both
`dim_κ Γ(Z_D, ⊤) = d * qD_rank` and `qD_rank * e(D) = pA.finrank a₀`. -/
@[blueprint "HodgeAtoms.Stack.chart_divisor_residue_rank"]
theorem chart_divisor_residue_rank
    {K : Type u} [Field K] {X : StackOver (Spec (CommRingCat.of K))}
    {W : IntegralClosedSubstack X} (ν : normalizationDatum X W)
    (M : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (π : StackOver.Hom ν.source (StackOver.ofAlgSpace M))
    (hM : IsDeligneMumford (StackOver.ofAlgSpace M).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M))
    (hCoarse : coarseModuliSpaceDMStack ν.source
      ν.sourceWhole.isDeligneMumford ν.sourceWhole.isSeparated
      ν.sourceWhole.isFiniteType M.left π.left)
    (D : IntegralClosedSubstack ν.source)
    (V₁ : IntegralClosedSubstack (StackOver.ofAlgSpace M))
    (r : StackOver.Hom (D.W.toStackOver ν.source)
      (V₁.W.toStackOver (StackOver.ofAlgSpace M)))
    (d : ℕ)
    (hmod₁ : Nonempty (((show D.W.toStack.toSchPseudofunctor ⟶
        V₁.W.toStack.toSchPseudofunctor from r.left) ≫
        (show V₁.W.toStack.toSchPseudofunctor ⟶
          (StackOver.ofAlgSpace M).X.toSchPseudofunctor from
          (V₁.W.inclusionOver (StackOver.ofAlgSpace M)).left)) ≅
      (show D.W.toStack.toSchPseudofunctor ⟶ ν.source.X.toSchPseudofunctor from
        (D.W.inclusionOver ν.source).left) ≫
        (show ν.source.X.toSchPseudofunctor ⟶
          (StackOver.ofAlgSpace M).X.toSchPseudofunctor from π.left)))
    (hdense₁ : @Dense (dmFiniteTypeProperStacks.points V₁.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology V₁.W.toStack)
      {y | ∃ a : StackFieldPoint D.W.toStack.toSchPseudofunctor,
        y = (show dmFiniteTypeProperStacks.points V₁.W.toStack from
          Quot.mk _ ⟨a.S, a.isSpecOfField, (r.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)})
    (hdimV₁ : V₁.dimension = D.dimension)
    (hd₁ : HasCoarseDegree D V₁ r d)
    (ηD : StackPoints ν.source.X)
    (hηD_gen : IsGenericPoint ηD (Set.range D.W.pointsMap))
    (hηD_coh : @Order.coheight (StackPoints ν.source.X)
      (specializationPreorder (StackPoints ν.source.X)) ηD = 1)
    (Wloc : StackInGroupoids.{u}) (hWloc : IsAlgebraicStack Wloc)
    (gC : StackInGroupoids.Hom Wloc ν.source.X)
    (hStab : IsStabilizerPreserving gC)
    (U0 V0 : Scheme.{u}) (v0 : StackInGroupoids.Hom (schemeStack V0) Wloc)
    (w0 : StackInGroupoids.Hom Wloc (schemeStack U0))
    (NC : AlgSpace.{u})
    (πC : StackInGroupoids.Hom ν.source.X (ofAlgSpace NC))
    (eM : NC ≅ M.left)
    (heM : πC.vcomp (ofPresheafHom eM.hom.hom) = π.left)
    (fC : AlgSpace.ofScheme.obj U0 ⟶ NC)
    (hfC_et : MorphismProperty.presheaf @Etale fC.hom)
    (hcart : IsTwoCartesian gC w0 πC (ofPresheafHom fC.hom))
    (hcommC : Nonempty (Pseudofunctor.StrongTrans.Modification
      (gC.vcomp πC) (w0.vcomp (ofPresheafHom fC.hom))))
    (q0 : V0 ⟶ U0) (hq0 : q0 = yoneda.preimage (homOfStrongTrans (v0.vcomp w0)))
    [IsFinite q0]
    (πAU : Scheme.{u}) (hNormalπA : IsNormalScheme πAU) (hπA_ln : IsLocallyNoetherian πAU)
    (bA : StackInGroupoids.Hom (schemeStack πAU) Wloc)
    (hbAgC_et : IsRepresentableWith (HoldsViaSome @Etale) (bA.vcomp gC))
    (cA : πAU ⟶ U0) (hcA : cA = yoneda.preimage (homOfStrongTrans (bA.vcomp w0)))
    (πVU : Scheme.{u}) (α : πVU ⟶ V0) (β : πVU ⟶ πAU)
    [Etale α] [Surjective α]
    (hαq0 : α ≫ q0 = β ≫ cA)
    (hmodV : Nonempty (Pseudofunctor.StrongTrans.Modification
      ((HodgeAtoms.schemeStackMap β).vcomp bA)
      ((HodgeAtoms.schemeStackMap α).vcomp v0)))
    (u0 : U0)
    [IsDomain (U0.presheaf.stalk u0)] [IsDiscreteValuationRing (U0.presheaf.stalk u0)]
    (hm0u0 : StackPoints.ofScheme (U := U0) (X := (StackOver.ofAlgSpace M).X)
      (HodgeAtoms.Stack.ofPresheafHom (fC.hom ≫ eM.hom.hom)) u0 =
        stackPointsMap π.left ηD)
    (hx_eq_ηD : ∀ x : πAU, cA x = u0 → StackPoints.ofScheme (bA.vcomp gC) x = ηD)
    (Z_D : Scheme.{u})
    (ιD : Z_D ⟶ Limits.pullback q0 (U0.fromSpecStalk u0))
    [AlgebraicGeometry.IsClosedImmersion ιD]
    (hZD_mem : ∀ (T : Scheme.{u}) (u : T ⟶ Limits.pullback q0 (U0.fromSpecStalk u0)),
      (∃ v : T ⟶ Z_D, v ≫ ιD = u) ↔
        D.W.objects.prop ⟨op T⟩
          (((v0.vcomp gC).app ⟨op T⟩).toFunctor.obj
            ⟨⟨u ≫ Limits.pullback.fst q0 (U0.fromSpecStalk u0)⟩⟩))
    (hMaxKer : IsLocalRing.maximalIdeal (U0.presheaf.stalk u0) ≤
      RingHom.ker (((Scheme.ΓSpecIso (U0.presheaf.stalk u0)).inv ≫
        (Limits.pullback.snd q0 (U0.fromSpecStalk u0)).appTop ≫ ιD.appTop).hom))
    (p0 : πAU) (hcAp0 : cA p0 = u0)
    [IsDomain (πAU.presheaf.stalk p0)] [IsDiscreteValuationRing (πAU.presheaf.stalk p0)]
    (RA_fib : SpaceRep v0 ((HodgeAtoms.schemeStackMap (πAU.fromSpecStalk p0)).vcomp bA))
    (ZA : Scheme.{u}) (eZA : yoneda.obj ZA ≅ RA_fib.space)
    (pA : ZA ⟶ Spec (πAU.presheaf.stalk p0))
    (hpA : eZA.hom ≫ RA_fib.toBase = yoneda.map pA)
    [IsFinite pA] [Flat pA] :
    let R := U0.presheaf.stalk u0
    let κ := IsLocalRing.ResidueField R
    let qR : Limits.pullback q0 (U0.fromSpecStalk u0) ⟶ Spec R :=
      Limits.pullback.snd q0 (U0.fromSpecStalk u0)
    let φD : R ⟶ Γ(Z_D, ⊤) := (Scheme.ΓSpecIso R).inv ≫ qR.appTop ≫ ιD.appTop
    letI : Algebra κ Γ(Z_D, ⊤) :=
      (Ideal.Quotient.lift (IsLocalRing.maximalIdeal R) φD.hom
        (fun r hr => RingHom.mem_ker.mp (hMaxKer hr))).toAlgebra
    ∃ qD_rank : ℕ,
      Module.finrank κ Γ(Z_D, ⊤) = d * qD_rank ∧
      qD_rank * genericStabilizerOrder ν.source D =
        pA.finrank (IsLocalRing.closedPoint (πAU.presheaf.stalk p0)) := by
  classical
  have hS : IsDeligneMumford ν.source.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack ν.source ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack ν.source :=
    ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated, ν.sourceWhole.isFiniteType⟩
  let m0 : yoneda.obj U0 ⟶ M.left.obj := fC.hom ≫ eM.hom.hom
  have : (MorphismProperty.presheaf @Etale.{u}).RespectsIso :=
    MorphismProperty.relative_respectsIso (F := yoneda) _
  have hm0_et : MorphismProperty.presheaf @Etale m0 :=
    ((MorphismProperty.presheaf @Etale).cancel_right_of_respectsIso _
      (AlgSpace.toPresheaf.mapIso eM).hom).mpr hfC_et
  have : IsAffineHom (Limits.pullback.snd q0 (U0.fromSpecStalk u0)) := inferInstance
  have : IsAffine (Limits.pullback q0 (U0.fromSpecStalk u0)) :=
    isAffine_of_isAffineHom (Limits.pullback.snd q0 (U0.fromSpecStalk u0))
  have : IsAffine Z_D := isAffine_of_isAffineHom ιD
  obtain ⟨A_D, B_V, g_DV, hIntA, hIntB, hDom_g, hAffA, hNeA, hAffB, hNeB,
      f_DV, jA, jB, ιV_MV, ψ,
      hMono_MV, hπV_eq, hf_mod, hjA_open, hjA_dense, hjB_open, hjB_dense,
      hg_compat, hψ_compat, hFieldL, hDimL⟩ :=
    chart_residue_field_tensor ν.source hS M π hM hCoarse D V₁ r d hmod₁ hdense₁
      hdimV₁ hd₁ ηD hηD_gen u0 inferInstance inferInstance m0 hm0_et hm0u0
  have : AlgebraicGeometry.IsIntegral A_D := hIntA
  have : AlgebraicGeometry.IsIntegral B_V := hIntB
  have : IsDominant g_DV := hDom_g
  have : IsAffine A_D := hAffA
  have : Nonempty A_D := hNeA
  have : IsAffine B_V := hAffB
  have : Nonempty B_V := hNeB
  let R := U0.presheaf.stalk u0
  let κ := IsLocalRing.ResidueField R
  let qR : Limits.pullback q0 (U0.fromSpecStalk u0) ⟶ Spec R :=
    Limits.pullback.snd q0 (U0.fromSpecStalk u0)
  let φD : R ⟶ Γ(Z_D, ⊤) := (Scheme.ΓSpecIso R).inv ≫ qR.appTop ≫ ιD.appTop
  let _ : Algebra κ Γ(Z_D, ⊤) :=
    (Ideal.Quotient.lift (IsLocalRing.maximalIdeal R) φD.hom
      (fun r hr => RingHom.mem_ker.mp (hMaxKer hr))).toAlgebra
  obtain ⟨t_ZD, h_ZD, ht_ZD_comp, hh_ZD_jA, hh_ZD_pt, hιDqR⟩ :=
    chart_divisor_zd_to_ad ν D ηD hηD_gen Wloc gC U0 V0 v0 q0 πAU bA cA πVU α β hαq0 hmodV
      u0 hx_eq_ηD Z_D ιD hZD_mem hMaxKer A_D jA hjA_open hjA_dense
  obtain ⟨ψ₂, φL_ZD, hψ₂_comp, hSpec_compat, hφL_ZD_tmul, hFinL, hDim_κ_ZD⟩ :=
    chart_divisor_zd_l_algebra ν M π D V₁ r d hmod₁ Wloc gC U0 V0 v0 w0
      NC πC eM heM fC hcommC q0 hq0 u0 Z_D ιD hMaxKer A_D B_V g_DV f_DV.left.hom jA jB
      ιV_MV ψ hMono_MV hπV_eq hf_mod hjB_open hg_compat hψ_compat hFieldL hDimL
      t_ZD h_ZD ht_ZD_comp hh_ZD_jA hh_ZD_pt hιDqR
  obtain ⟨Z_A, ιA, hιA_ci, hZA_red, t_ZA, u_F0_ZA, rD, hZA_mem, ht_ZA_comp, hu_F0_ZA_ιA,
      hr₀_lift_cond, hrD_comp, hrD_gen⟩ :=
    chart_divisor_za_scheme ν D ηD hηD_gen Wloc gC U0 πAU bA hbAgC_et cA u0 hx_eq_ηD p0 hcAp0
  obtain ⟨φ_A, cA_stalk, φ_κF, ψ_A, φ_LF, hφ_A_pt, hφ_A_mod, hφ_A_eq, hψ_A_comp, hSpec_φA,
      hSpec_cA, hSpec_κF, hφ_κF_res, hφ_LF_tmul⟩ :=
    chart_divisor_za_factor ν M π D V₁ r hmod₁ Wloc gC U0 w0 NC πC eM heM fC hcommC
      πAU bA cA hcA u0 p0 hcAp0 A_D B_V g_DV f_DV.left.hom jA jB ιV_MV ψ hMono_MV hπV_eq
      hf_mod hjA_open hjA_dense hjB_open hg_compat hψ_compat rD hrD_comp hrD_gen
  obtain ⟨R_ZD, eT₀, k_L, hs_ZD_fin, hs_ZD_flat, hFin_kL, hk_fst, hk_snd,
      hT₀_finrank, hS_L_finrank⟩ :=
    chart_divisor_spaceRep_zd ν D Wloc gC U0 V0 v0 w0 q0 hq0 πAU bA cA hcA u0
      Z_D ιD hZD_mem hMaxKer p0 RA_fib ZA eZA pA hpA A_D B_V g_DV jA hjA_open ψ hFieldL
      t_ZD h_ZD ψ₂ φL_ZD.toRingHom ht_ZD_comp hh_ZD_jA hψ₂_comp hφL_ZD_tmul hFinL
      rD φ_A cA_stalk φ_κF ψ_A φ_LF hr₀_lift_cond hrD_comp hφ_A_eq hψ_A_comp hSpec_cA
      hφ_κF_res hφ_LF_tmul
  have : AlgebraicGeometry.IsClosedImmersion ιA := hιA_ci
  have : AlgebraicGeometry.IsReduced Z_A := hZA_red
  have := hs_ZD_fin
  have := hs_ZD_flat
  have := hFin_kL
  have hRank :=
    chart_divisor_local_iso_rank ν D Wloc hWloc gC hStab U0 V0 v0 w0 NC πC fC hcart
      q0 hq0 πAU bA hbAgC_et cA hcA πVU α β hmodV u0 Z_D ιD hZD_mem hMaxKer p0
      A_D B_V g_DV jA hjA_open hjA_dense ψ hFieldL t_ZD h_ZD ψ₂ φL_ZD.toRingHom
      ht_ZD_comp hh_ZD_jA hSpec_compat hιDqR hφL_ZD_tmul Z_A ιA hZA_mem t_ZA ht_ZA_comp
      u_F0_ZA hu_F0_ZA_ιA rD hrD_comp hrD_gen φ_A hφ_A_pt hφ_A_mod hφ_A_eq φ_κF ψ_A φ_LF
      hSpec_φA hSpec_κF hφ_LF_tmul _ R_ZD eT₀ k_L hk_fst hk_snd
  dsimp only at hRank
  rw [hS_L_finrank, hT₀_finrank] at hRank
  let _ : Algebra B_V.functionField A_D.functionField :=
    (AlgebraicGeometry.Scheme.Hom.functionFieldMap g_DV).hom.toAlgebra
  let _ : Algebra B_V.functionField κ := ψ.toAlgebra
  let L := TensorProduct B_V.functionField κ A_D.functionField
  let _ : Field L := hFieldL.toField
  let _ : Algebra L Γ(Z_D, ⊤) := φL_ZD.toRingHom.toAlgebra
  exact ⟨Module.finrank L Γ(Z_D, ⊤), hDim_κ_ZD, hRank⟩

end HodgeAtoms.Stack
