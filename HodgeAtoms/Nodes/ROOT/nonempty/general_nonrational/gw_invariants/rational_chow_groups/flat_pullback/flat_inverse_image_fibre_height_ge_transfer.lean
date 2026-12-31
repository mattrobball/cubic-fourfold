module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.liftOver
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
public import HodgeAtoms.Nodes.def.chow.stack_point_of_scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_atlas_lift_generization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_chart_fibre_specializes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_chart_closure_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.flat_inverse_image_component_fibre_height_ge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.stack_fibre_height_le_pure_relative_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.flat_inverse_image_scheme_fibre_height_ge_proof
import HodgeAtoms.Nodes.def.chow.stack_rational_flat_pullback_comp.closed_substack_etale_pullback
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_surjective
import HodgeAtoms.Nodes.«def».chow.stack_points_topology.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
import HodgeAtoms.Nodes.«def».chow.stack_points_scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_map_of_scheme_comp
import HodgeAtoms.Nodes.«def».chow.stack_points_quasi_sober
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.closedSubstack_inherits_stack_properties
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.cycle_basis_t0
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api
import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom.api.of_iso
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_sep.proper_space_hom_comp_closed_immersion
import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_inertia_of_separated.etale_local_finite_presentation
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_inertia_of_separated.finite_scheme_of_separated_finite_presentation
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_inertia_of_separated.finite_scheme_of_etale_local_finite_scheme
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.two_fibre_product_atlas_comparison_smooth_surj
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom
import HodgeAtoms.Nodes.«def».stack_layer.stack_identity_representable_with_smooth
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.representable_of_fiberwise_equiv
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import StacksFrontier.AlgebraicGeometry.BaseChange.TorIndependence.ClosedImmersionBaseChangeStalkDiagram
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Curves.ClosedPointCodimension
import StacksFrontier.AlgebraicGeometry.Morphisms.Flat.FibrewiseFiber
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import TauCeti.Topology.KrullDimension.Basic
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

instance (priority := 100) instTopologicalSpaceDmPoints (X : StackInGroupoids.{u}) :
    TopologicalSpace (dmFiniteTypeProperStacks.points X) :=
  StackPoints.instTopologicalSpace X

/-- The 2-fibre product stack `Z x_V U_V` is separated over `U_V`, when `Z` and `V` are
separated Deligne-Mumford stacks over a field. -/
private theorem fibre_product_stack_isSeparated
    {K : Type u} [Field K]
    {Zover Vover : StackOver (Spec (CommRingCat.of K))}
    (hZover : IsDeligneMumford Zover.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Zover ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Zover)
    (hVover : IsDeligneMumford Vover.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Vover ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Vover)
    (ℓ : StackOver.Hom Zover Vover)
    {U_V : Scheme.{u}} (p_V : StackInGroupoids.Hom (schemeStack U_V) Vover.X)
    (hPdm : IsDeligneMumford (twoFibreProductStack ℓ.left p_V)) :
    dmFiniteTypeProperStacks.IsSeparatedStack
      ⟨twoFibreProductStack ℓ.left p_V, TauCeti.Stack.twoFiberProduct.snd ℓ.left p_V⟩ := by
    rw [dmFiniteTypeProperStacks_isSeparated_iff]
    refine ⟨hPdm.isAlgebraicStack, ?_⟩
    intro T a b hstr R
    let fstP : StackInGroupoids.Hom (twoFibreProductStack ℓ.left p_V) Zover.X :=
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ℓ.left p_V
    let sndP : StackInGroupoids.Hom (twoFibreProductStack ℓ.left p_V) (schemeStack U_V) :=
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ℓ.left p_V
    let mk : ∀ {F : SchemePresheaf.{u}} {d : Scheme.{u}ᵒᵖ}, F.obj d →
        (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F).obj ⟨d⟩ :=
      fun x => (⟨⟨x⟩⟩ : ULift.{u + 1} (Discrete _))
    let mkT : ∀ {d : Scheme.{u}ᵒᵖ}, (d.unop ⟶ T) →
        (schemeStack T).toSchPseudofunctor.obj ⟨d⟩ := fun w => ⟨⟨w⟩⟩
    have hom_subsingleton_mkT : ∀ {d : Scheme.{u}ᵒᵖ}
        {A B : (schemeStack T).toSchPseudofunctor.obj ⟨d⟩} (m n : A ⟶ B), m = n := by
      intro d A B m n
      cases HodgeAtoms.Stack.schemeStack_toSchPseudofunctor T
      change ULift.{u + 1} (Discrete ((yoneda.obj T).obj d)) at A
      change ULift.{u + 1} (Discrete ((yoneda.obj T).obj d)) at B
      cases A with
      | up a =>
        cases B with
        | up b =>
          change a ⟶ b at m
          change a ⟶ b at n
          exact Subsingleton.elim m n
    let castIso : ∀ {G : SchPseudofunctor.{u}}
        {c₁ c₂ : (schemeStack T).toSchPseudofunctor.StrongTrans G}
        {d : Scheme.{u}ᵒᵖ} {w₁ w₂ : d.unop ⟶ T} (_ : w₁ = w₂)
        (_ : (c₁.app ⟨d⟩).toFunctor.obj (mkT w₁) ≅ (c₂.app ⟨d⟩).toFunctor.obj (mkT w₁)),
        (c₁.app ⟨d⟩).toFunctor.obj (mkT w₂) ≅ (c₂.app ⟨d⟩).toFunctor.obj (mkT w₂) :=
      fun hw φ => by subst hw; exact φ
    have castIso_rfl : ∀ {G : SchPseudofunctor.{u}}
        {c₁ c₂ : (schemeStack T).toSchPseudofunctor.StrongTrans G}
        {d : Scheme.{u}ᵒᵖ} {w : d.unop ⟶ T}
        (φ : (c₁.app ⟨d⟩).toFunctor.obj (mkT w) ≅ (c₂.app ⟨d⟩).toFunctor.obj (mkT w)),
        castIso rfl φ = φ := fun _ => rfl
    have castIso_trans : ∀ {G : SchPseudofunctor.{u}}
        {c₁ c₂ : (schemeStack T).toSchPseudofunctor.StrongTrans G}
        {d : Scheme.{u}ᵒᵖ} {w₁ w₂ w₃ : d.unop ⟶ T} (h₁ : w₁ = w₂) (h₂ : w₂ = w₃)
        (φ : (c₁.app ⟨d⟩).toFunctor.obj (mkT w₁) ≅ (c₂.app ⟨d⟩).toFunctor.obj (mkT w₁)),
        castIso h₂ (castIso h₁ φ) = castIso (h₁.trans h₂) φ := by
      intro G c₁ c₂ d w₁ w₂ w₃ h₁ h₂ φ; subst h₁; subst h₂; rfl
    have castIso_isoTrans : ∀ {G : SchPseudofunctor.{u}}
        {c₁ c₂ c₃ : (schemeStack T).toSchPseudofunctor.StrongTrans G}
        {d : Scheme.{u}ᵒᵖ} {w₁ w₂ : d.unop ⟶ T} (hw : w₁ = w₂)
        (φ : (c₁.app ⟨d⟩).toFunctor.obj (mkT w₁) ≅ (c₂.app ⟨d⟩).toFunctor.obj (mkT w₁))
        (ψ : (c₂.app ⟨d⟩).toFunctor.obj (mkT w₁) ≅ (c₃.app ⟨d⟩).toFunctor.obj (mkT w₁)),
        castIso hw (φ ≪≫ ψ) = castIso hw φ ≪≫ castIso hw ψ := by
      intro G c₁ c₂ c₃ d w₁ w₂ hw φ ψ; subst hw; rfl
    have castIso_map : ∀ {G H : SchPseudofunctor.{u}}
        {c₁ c₂ : (schemeStack T).toSchPseudofunctor.StrongTrans G} (h : G.StrongTrans H)
        {d : Scheme.{u}ᵒᵖ} {w₁ w₂ : d.unop ⟶ T} (hw : w₁ = w₂)
        (φ : (c₁.app ⟨d⟩).toFunctor.obj (mkT w₁) ≅ (c₂.app ⟨d⟩).toFunctor.obj (mkT w₁)),
        (h.app ⟨d⟩).toFunctor.mapIso (castIso hw φ) =
          castIso (c₁ := c₁.vcomp h) (c₂ := c₂.vcomp h) hw ((h.app ⟨d⟩).toFunctor.mapIso φ) := by
      intro G H c₁ c₂ h d w₁ w₂ hw φ; subst hw; rfl
    have castIso_inj : ∀ {G : SchPseudofunctor.{u}}
        {c₁ c₂ : (schemeStack T).toSchPseudofunctor.StrongTrans G}
        {d : Scheme.{u}ᵒᵖ} {w₁ w₂ : d.unop ⟶ T} (hw : w₁ = w₂)
        {φ₁ φ₂ : (c₁.app ⟨d⟩).toFunctor.obj (mkT w₁) ≅ (c₂.app ⟨d⟩).toFunctor.obj (mkT w₁)},
        castIso hw φ₁ = castIso hw φ₂ → φ₁ = φ₂ := by
      intro G c₁ c₂ d w₁ w₂ hw φ₁ φ₂ h; subst hw; exact h
    have castIso_dep : ∀ {G : SchPseudofunctor.{u}}
        {c₁ c₂ : (schemeStack T).toSchPseudofunctor.StrongTrans G}
        {d : Scheme.{u}ᵒᵖ}
        (F : ∀ w : d.unop ⟶ T, (c₁.app ⟨d⟩).toFunctor.obj (mkT w) ≅
          (c₂.app ⟨d⟩).toFunctor.obj (mkT w))
        {w₁ w₂ : d.unop ⟶ T} (hw : w₁ = w₂),
        castIso hw (F w₁) = F w₂ := by
      intro G c₁ c₂ d F w₁ w₂ hw; subst hw; rfl
    have catPullback_mk_eq_of_castIso : ∀ {G : SchPseudofunctor.{u}}
        {c₁ c₂ : (schemeStack T).toSchPseudofunctor.StrongTrans G}
        {d : Scheme.{u}ᵒᵖ} {w₁ w₂ : d.unop ⟶ T} (hw : w₁ = w₂)
        {φ₁ : (c₁.app ⟨d⟩).toFunctor.obj (mkT w₁) ≅ (c₂.app ⟨d⟩).toFunctor.obj (mkT w₁)}
        {φ₂ : (c₁.app ⟨d⟩).toFunctor.obj (mkT w₂) ≅ (c₂.app ⟨d⟩).toFunctor.obj (mkT w₂)},
        castIso hw φ₁ = φ₂ →
        (⟨mkT w₁, mkT w₁, φ₁⟩ : CategoricalPullback (c₁.app ⟨d⟩).toFunctor (c₂.app ⟨d⟩).toFunctor) =
          ⟨mkT w₂, mkT w₂, φ₂⟩ := by
      intro G c₁ c₂ d w₁ w₂ hw φ₁ φ₂ hφ; subst hw; dsimp only [castIso] at hφ; rw [hφ]
    let pullIso : ∀ {G : SchPseudofunctor.{u}}
        {c₁ c₂ : (schemeStack T).toSchPseudofunctor.StrongTrans G}
        {d d' : Scheme.{u}ᵒᵖ} (u : d ⟶ d') {w : d.unop ⟶ T},
        ((c₁.app ⟨d⟩).toFunctor.obj (mkT w) ≅ (c₂.app ⟨d⟩).toFunctor.obj (mkT w)) →
        ((c₁.app ⟨d'⟩).toFunctor.obj (mkT (u.unop ≫ w)) ≅
          (c₂.app ⟨d'⟩).toFunctor.obj (mkT (u.unop ≫ w))) :=
      fun {G c₁ c₂ _ _} u {_} φ =>
        (Cat.Hom.toNatIso (c₁.naturality u.toLoc)).app (mkT _) ≪≫
          (G.map u.toLoc).toFunctor.mapIso φ ≪≫
          ((Cat.Hom.toNatIso (c₂.naturality u.toLoc)).app (mkT _)).symm
    have pullIso_isoTrans : ∀ {G : SchPseudofunctor.{u}}
        {c₁ c₂ c₃ : (schemeStack T).toSchPseudofunctor.StrongTrans G}
        {d d' : Scheme.{u}ᵒᵖ} (u : d ⟶ d') {w : d.unop ⟶ T}
        (φ : (c₁.app ⟨d⟩).toFunctor.obj (mkT w) ≅ (c₂.app ⟨d⟩).toFunctor.obj (mkT w))
        (ψ : (c₂.app ⟨d⟩).toFunctor.obj (mkT w) ≅ (c₃.app ⟨d⟩).toFunctor.obj (mkT w)),
        pullIso u (φ ≪≫ ψ) = pullIso u φ ≪≫ pullIso u ψ := by
      intro G c₁ c₂ c₃ d d' u w φ ψ
      ext
      change (c₁.naturality u.toLoc).hom.toNatTrans.app (mkT w) ≫
          (G.map u.toLoc).toFunctor.map (φ.hom ≫ ψ.hom) ≫
          (c₃.naturality u.toLoc).inv.toNatTrans.app (mkT w) =
        ((c₁.naturality u.toLoc).hom.toNatTrans.app (mkT w) ≫
          (G.map u.toLoc).toFunctor.map φ.hom ≫
          (c₂.naturality u.toLoc).inv.toNatTrans.app (mkT w)) ≫
        ((c₂.naturality u.toLoc).hom.toNatTrans.app (mkT w) ≫
          (G.map u.toLoc).toFunctor.map ψ.hom ≫
          (c₃.naturality u.toLoc).inv.toNatTrans.app (mkT w))
      rw [CategoryTheory.Functor.map_comp]
      have hc : (c₂.naturality u.toLoc).inv.toNatTrans.app (mkT w) ≫
          (c₂.naturality u.toLoc).hom.toNatTrans.app (mkT w) = 𝟙 _ :=
        Cat.Hom.inv_hom_id_toNatTrans_app (c₂.naturality u.toLoc) (mkT w)
      simp only [Category.assoc]
      congr 1; congr 1
      rw [← Category.assoc ((c₂.naturality u.toLoc).inv.toNatTrans.app (mkT w)), hc,
        Category.id_comp]
    have pullIso_map : ∀ {G H : SchPseudofunctor.{u}}
        {c₁ c₂ : (schemeStack T).toSchPseudofunctor.StrongTrans G} (h : G.StrongTrans H)
        {d d' : Scheme.{u}ᵒᵖ} (u : d ⟶ d') {w : d.unop ⟶ T}
        (φ : (c₁.app ⟨d⟩).toFunctor.obj (mkT w) ≅ (c₂.app ⟨d⟩).toFunctor.obj (mkT w)),
        (h.app ⟨d'⟩).toFunctor.mapIso (pullIso u φ) =
          pullIso (c₁ := c₁.vcomp h) (c₂ := c₂.vcomp h) u ((h.app ⟨d⟩).toFunctor.mapIso φ) := by
      intro G H c₁ c₂ h d d' u w φ
      ext
      have h1 : ((c₁.vcomp h).naturality u.toLoc).hom.toNatTrans.app (mkT w) =
          (h.app ⟨d'⟩).toFunctor.map ((c₁.naturality u.toLoc).hom.toNatTrans.app (mkT w)) ≫
            (h.naturality u.toLoc).hom.toNatTrans.app ((c₁.app ⟨d⟩).toFunctor.obj (mkT w)) :=
        Pseudofunctor.StrongTrans.comp_naturality_hom_app c₁ h u.toLoc (mkT w)
      have h2 : ((c₂.vcomp h).naturality u.toLoc).inv.toNatTrans.app (mkT w) =
          (h.naturality u.toLoc).inv.toNatTrans.app ((c₂.app ⟨d⟩).toFunctor.obj (mkT w)) ≫
            (h.app ⟨d'⟩).toFunctor.map ((c₂.naturality u.toLoc).inv.toNatTrans.app (mkT w)) :=
        Pseudofunctor.StrongTrans.comp_naturality_inv_app c₂ h u.toLoc (mkT w)
      have hnat : (h.naturality u.toLoc).hom.toNatTrans.app ((c₁.app ⟨d⟩).toFunctor.obj (mkT w)) ≫
          (H.map u.toLoc).toFunctor.map ((h.app ⟨d⟩).toFunctor.map φ.hom) =
          (h.app ⟨d'⟩).toFunctor.map ((G.map u.toLoc).toFunctor.map φ.hom) ≫
            (h.naturality u.toLoc).hom.toNatTrans.app ((c₂.app ⟨d⟩).toFunctor.obj (mkT w)) :=
        ((h.naturality u.toLoc).hom.toNatTrans.naturality φ.hom).symm
      have hcancel : (h.naturality u.toLoc).hom.toNatTrans.app
            ((c₂.app ⟨d⟩).toFunctor.obj (mkT w)) ≫
          (h.naturality u.toLoc).inv.toNatTrans.app ((c₂.app ⟨d⟩).toFunctor.obj (mkT w)) = 𝟙 _ :=
        Cat.Hom.hom_inv_id_toNatTrans_app (h.naturality u.toLoc) _
      change (h.app ⟨d'⟩).toFunctor.map ((c₁.naturality u.toLoc).hom.toNatTrans.app (mkT w) ≫
          (G.map u.toLoc).toFunctor.map φ.hom ≫
          (c₂.naturality u.toLoc).inv.toNatTrans.app (mkT w)) =
        ((c₁.vcomp h).naturality u.toLoc).hom.toNatTrans.app (mkT w) ≫
          (H.map u.toLoc).toFunctor.map ((h.app ⟨d⟩).toFunctor.map φ.hom) ≫
          ((c₂.vcomp h).naturality u.toLoc).inv.toNatTrans.app (mkT w)
      rw [h1, h2, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
      have hmid : (h.app ⟨d'⟩).toFunctor.map ((G.map u.toLoc).toFunctor.map φ.hom) =
          (h.naturality u.toLoc).hom.toNatTrans.app ((c₁.app ⟨d⟩).toFunctor.obj (mkT w)) ≫
            (H.map u.toLoc).toFunctor.map ((h.app ⟨d⟩).toFunctor.map φ.hom) ≫
            (h.naturality u.toLoc).inv.toNatTrans.app ((c₂.app ⟨d⟩).toFunctor.obj (mkT w)) := by
        rw [← Category.assoc, hnat, Category.assoc, hcancel]
        exact (Category.comp_id _).symm
      rw [hmid]
      simp only [Category.assoc]
      exact (Category.assoc _ _ _).symm
    let isomOf : ∀ {G : SchPseudofunctor.{u}}
        {c₁ c₂ : (schemeStack T).toSchPseudofunctor.StrongTrans G}
        (S : SpaceRep c₁ c₂) (d : Scheme.{u}ᵒᵖ) (r : S.isomSpace.obj d),
        (c₁.app ⟨d⟩).toFunctor.obj (mkT (S.isomToBase.app d r)) ≅
          (c₂.app ⟨d⟩).toFunctor.obj (mkT (S.isomToBase.app d r)) := by
      intro G c₁ c₂ S d r
      let x : S.space.obj d := (equalizer.ι S.toSource S.toBase).app d r
      let obj := (S.equiv d).obj ⟨⟨x⟩⟩
      have h1 : obj.fst = mkT (S.isomToBase.app d r) := by
        have hcond := congrArg (fun m : S.isomSpace ⟶ yoneda.obj T => m.app d r)
          (equalizer.condition S.toSource S.toBase)
        exact ULift.ext (Discrete.ext hcond)
      have h2 : obj.snd = mkT (S.isomToBase.app d r) := ULift.ext (Discrete.ext rfl)
      exact (c₁.app ⟨d⟩).toFunctor.mapIso (eqToIso h1.symm) ≪≫ obj.iso ≪≫
        (c₂.app ⟨d⟩).toFunctor.mapIso (eqToIso h2)
    have isomOf_eq_of_iso : ∀ {G : SchPseudofunctor.{u}}
        {c₁ c₂ : (schemeStack T).toSchPseudofunctor.StrongTrans G}
        (S : SpaceRep c₁ c₂) {d : Scheme.{u}ᵒᵖ} (r : S.isomSpace.obj d)
        {w : d.unop ⟶ T} (hw : S.isomToBase.app d r = w)
        (φ : (c₁.app ⟨d⟩).toFunctor.obj (mkT w) ≅ (c₂.app ⟨d⟩).toFunctor.obj (mkT w))
        (_ : (S.equiv d).obj ⟨⟨(equalizer.ι S.toSource S.toBase).app d r⟩⟩ ≅ ⟨mkT w, mkT w, φ⟩),
        castIso hw (isomOf S d r) = φ := by
      intro G c₁ c₂ S d r w hw φ e
      subst hw
      dsimp only [castIso]
      ext
      dsimp only [isomOf]
      simp only [Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom]
      have h1 : ((S.equiv d).obj ⟨⟨(equalizer.ι S.toSource S.toBase).app d r⟩⟩).fst =
          mkT (S.isomToBase.app d r) :=
        ULift.ext (Discrete.ext (congrArg (fun m : S.isomSpace ⟶ yoneda.obj T => m.app d r)
          (equalizer.condition S.toSource S.toBase)))
      have h2 : ((S.equiv d).obj ⟨⟨(equalizer.ι S.toSource S.toBase).app d r⟩⟩).snd =
          mkT (S.isomToBase.app d r) := ULift.ext (Discrete.ext rfl)
      have hL : eqToHom h1.symm ≫ e.hom.fst = 𝟙 _ := hom_subsingleton_mkT _ _
      have hR : e.hom.snd = eqToHom h2 := hom_subsingleton_mkT _ _
      calc (c₁.app ⟨d⟩).toFunctor.map (eqToHom h1.symm) ≫
            ((S.equiv d).obj ⟨⟨(equalizer.ι S.toSource S.toBase).app d r⟩⟩).iso.hom ≫
            (c₂.app ⟨d⟩).toFunctor.map (eqToHom h2)
          = (c₁.app ⟨d⟩).toFunctor.map (eqToHom h1.symm) ≫
              (((S.equiv d).obj ⟨⟨(equalizer.ι S.toSource S.toBase).app d r⟩⟩).iso.hom ≫
                (c₂.app ⟨d⟩).toFunctor.map e.hom.snd) := by rw [← hR]
        _ = (c₁.app ⟨d⟩).toFunctor.map (eqToHom h1.symm) ≫
              ((c₁.app ⟨d⟩).toFunctor.map e.hom.fst ≫ φ.hom) := by rw [← e.hom.w]
        _ = (c₁.app ⟨d⟩).toFunctor.map (eqToHom h1.symm ≫ e.hom.fst) ≫ φ.hom := by
            rw [← Category.assoc, ← CategoryTheory.Functor.map_comp]
        _ = φ.hom := by rw [hL, CategoryTheory.Functor.map_id, Category.id_comp]
    have castIso_isomOf_eq : ∀ {G : SchPseudofunctor.{u}}
        {c₁ c₂ : (schemeStack T).toSchPseudofunctor.StrongTrans G}
        (S : SpaceRep c₁ c₂) {d : Scheme.{u}ᵒᵖ} {r₁ r₂ : S.isomSpace.obj d} (hr : r₁ = r₂)
        {w : d.unop ⟶ T} (hw₁ : S.isomToBase.app d r₁ = w) (hw₂ : S.isomToBase.app d r₂ = w),
        castIso hw₁ (isomOf S d r₁) = castIso hw₂ (isomOf S d r₂) := by
      intro G c₁ c₂ S d r₁ r₂ hr w hw₁ hw₂; subst hr; rfl
    have isomOf_nat : ∀ {G : SchPseudofunctor.{u}}
        {c₁ c₂ : (schemeStack T).toSchPseudofunctor.StrongTrans G}
        (S : SpaceRep c₁ c₂) {d d' : Scheme.{u}ᵒᵖ} (u : d ⟶ d') (r : S.isomSpace.obj d),
        castIso (S.isomToBase.naturality_apply u r) (isomOf S d' (S.isomSpace.map u r)) =
          pullIso u (isomOf S d r) := by
      intro G c₁ c₂ S d d' u r
      let x := (equalizer.ι S.toSource S.toBase).app d r
      let x' := (equalizer.ι S.toSource S.toBase).app d' (S.isomSpace.map u r)
      have hx' : x' = S.space.map u x := (equalizer.ι S.toSource S.toBase).naturality_apply u r
      have h1 : ((S.equiv d).obj ⟨⟨x⟩⟩).fst = mkT (S.isomToBase.app d r) :=
        ULift.ext (Discrete.ext (congrArg (fun m : S.isomSpace ⟶ yoneda.obj T => m.app d r)
          (equalizer.condition S.toSource S.toBase)))
      have h2 : ((S.equiv d).obj ⟨⟨x⟩⟩).snd = mkT (S.isomToBase.app d r) :=
        ULift.ext (Discrete.ext rfl)
      let e₀ : (S.equiv d).obj ⟨⟨x⟩⟩ ≅
          ⟨mkT (S.isomToBase.app d r), mkT (S.isomToBase.app d r), isomOf S d r⟩ :=
        CategoricalPullback.mkIso (eqToIso h1) (eqToIso h2) (by
          dsimp only [isomOf]
          simp only [Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom, ← Category.assoc,
            ← CategoryTheory.Functor.map_comp, eqToHom_trans, eqToHom_refl,
            CategoryTheory.Functor.map_id, Category.id_comp]
          rfl)
      have hobj'_eq : (S.equiv d').obj ⟨⟨x'⟩⟩ = (S.equiv d').obj ⟨⟨S.space.map u x⟩⟩ :=
        congrArg (fun t => (S.equiv d').obj ⟨⟨t⟩⟩) hx'
      let e : (S.equiv d').obj ⟨⟨x'⟩⟩ ≅
          ⟨mkT (u.unop ≫ S.isomToBase.app d r), mkT (u.unop ≫ S.isomToBase.app d r),
            pullIso u (isomOf S d r)⟩ :=
        eqToIso hobj'_eq ≪≫ (S.naturality u).app ⟨⟨x⟩⟩ ≪≫
          (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} c₁ c₂ u).mapIso e₀ ≪≫
          eqToIso (by
            change (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} c₁ c₂ u).obj
              ⟨mkT (S.isomToBase.app d r), mkT (S.isomToBase.app d r), isomOf S d r⟩ = _
            rfl)
      exact isomOf_eq_of_iso S (S.isomSpace.map u r) (S.isomToBase.naturality_apply u r)
        (pullIso u (isomOf S d r)) e
    have isomSpace_ext : ∀ {G : SchPseudofunctor.{u}}
        {c₁ c₂ : (schemeStack T).toSchPseudofunctor.StrongTrans G}
        (S : SpaceRep c₁ c₂) {d : Scheme.{u}ᵒᵖ} {r₁ r₂ : S.isomSpace.obj d}
        (hw : S.isomToBase.app d r₁ = S.isomToBase.app d r₂),
        castIso hw (isomOf S d r₁) = isomOf S d r₂ → r₁ = r₂ := by
      intro G c₁ c₂ S d r₁ r₂ hw hφ
      have := S.isEquivalence
      let x₁ := (equalizer.ι S.toSource S.toBase).app d r₁
      let x₂ := (equalizer.ι S.toSource S.toBase).app d r₂
      have h1₁ : ((S.equiv d).obj ⟨⟨x₁⟩⟩).fst = mkT (S.isomToBase.app d r₁) :=
        ULift.ext (Discrete.ext (congrArg (fun t : S.isomSpace ⟶ yoneda.obj T => t.app d r₁)
          (equalizer.condition S.toSource S.toBase)))
      have h2₁ : ((S.equiv d).obj ⟨⟨x₁⟩⟩).snd = mkT (S.isomToBase.app d r₁) :=
        ULift.ext (Discrete.ext rfl)
      have h1₂ : ((S.equiv d).obj ⟨⟨x₂⟩⟩).fst = mkT (S.isomToBase.app d r₂) :=
        ULift.ext (Discrete.ext (congrArg (fun t : S.isomSpace ⟶ yoneda.obj T => t.app d r₂)
          (equalizer.condition S.toSource S.toBase)))
      have h2₂ : ((S.equiv d).obj ⟨⟨x₂⟩⟩).snd = mkT (S.isomToBase.app d r₂) :=
        ULift.ext (Discrete.ext rfl)
      let e₁ : (S.equiv d).obj ⟨⟨x₁⟩⟩ ≅
          ⟨mkT (S.isomToBase.app d r₁), mkT (S.isomToBase.app d r₁), isomOf S d r₁⟩ :=
        CategoricalPullback.mkIso (eqToIso h1₁) (eqToIso h2₁) (by
          dsimp only [isomOf]
          simp only [Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom, ← Category.assoc,
            ← CategoryTheory.Functor.map_comp, eqToHom_trans, eqToHom_refl,
            CategoryTheory.Functor.map_id, Category.id_comp]
          rfl)
      let e₂ : (S.equiv d).obj ⟨⟨x₂⟩⟩ ≅
          ⟨mkT (S.isomToBase.app d r₂), mkT (S.isomToBase.app d r₂), isomOf S d r₂⟩ :=
        CategoricalPullback.mkIso (eqToIso h1₂) (eqToIso h2₂) (by
          dsimp only [isomOf]
          simp only [Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom, ← Category.assoc,
            ← CategoryTheory.Functor.map_comp, eqToHom_trans, eqToHom_refl,
            CategoryTheory.Functor.map_id, Category.id_comp]
          rfl)
      have hobj : (⟨mkT (S.isomToBase.app d r₁), mkT (S.isomToBase.app d r₁), isomOf S d r₁⟩ :
            CategoricalPullback (c₁.app ⟨d⟩).toFunctor (c₂.app ⟨d⟩).toFunctor) =
          ⟨mkT (S.isomToBase.app d r₂), mkT (S.isomToBase.app d r₂), isomOf S d r₂⟩ :=
        catPullback_mk_eq_of_castIso hw hφ
      let f_cat : (S.equiv d).obj ⟨⟨x₁⟩⟩ ⟶ (S.equiv d).obj ⟨⟨x₂⟩⟩ :=
        e₁.hom ≫ eqToHom hobj ≫ e₂.inv
      have hx : x₁ = x₂ := hom_eq S.space ((S.equiv d).preimage f_cat)
      have hmono : Mono ((equalizer.ι S.toSource S.toBase).app d) :=
        (NatTrans.mono_iff_mono_app _).1 inferInstance d
      exact (mono_iff_injective _).1 hmono hx
    let mkToIsomSpace : ∀ {G : SchPseudofunctor.{u}}
        {c₁ c₂ : (schemeStack T).toSchPseudofunctor.StrongTrans G}
        (S : SpaceRep c₁ c₂)
        {Q : SchemePresheaf.{u}} (qQ : Q ⟶ yoneda.obj T)
        (φ : ∀ (d : Scheme.{u}ᵒᵖ) (p : Q.obj d),
          (c₁.app ⟨d⟩).toFunctor.obj (mkT (qQ.app d p)) ≅
            (c₂.app ⟨d⟩).toFunctor.obj (mkT (qQ.app d p)))
        (_ : ∀ {d d' : Scheme.{u}ᵒᵖ} (u : d ⟶ d') (p : Q.obj d),
          castIso (qQ.naturality_apply u p) (φ d' (Q.map u p)) = pullIso u (φ d p)),
        { m : Q ⟶ S.isomSpace //
            ∃ hm_base : m ≫ S.isomToBase = qQ,
            ∀ (d : Scheme.{u}ᵒᵖ) (p : Q.obj d),
              castIso (congrArg (fun t : Q ⟶ yoneda.obj T => t.app d p) hm_base)
                (isomOf S d (m.app d p)) = φ d p } := by
      intro G c₁ c₂ S Q qQ φ hφ_nat
      have := S.isEquivalence
      let ES (d : Scheme.{u}ᵒᵖ) := (S.equiv d).asEquivalence
      let objOf (d : Scheme.{u}ᵒᵖ) (p : Q.obj d) :
          CategoricalPullback (c₁.app ⟨d⟩).toFunctor (c₂.app ⟨d⟩).toFunctor :=
        ⟨mkT (qQ.app d p), mkT (qQ.app d p), φ d p⟩
      let k₀ (d : Scheme.{u}ᵒᵖ) (p : Q.obj d) := (ES d).inverse.obj (objOf d p)
      let k : Q ⟶ S.space :=
        { app := fun d => TypeCat.ofHom fun p => pt S.space (T := d.unop) (k₀ d p)
          naturality := by
            intro d d' u
            ext p
            let i₁ := (S.naturality u).app (k₀ d p)
            let i₂ := (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} c₁ c₂ u).mapIso
              ((ES d).counitIso.app (objOf d p))
            have hobj_eq : (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} c₁ c₂ u).obj (objOf d p) =
                objOf d' (Q.map u p) := by
              change (⟨mkT ((yoneda.obj T).map u (qQ.app d p)),
                  mkT ((yoneda.obj T).map u (qQ.app d p)), pullIso u (φ d p)⟩ :
                  CategoricalPullback (c₁.app ⟨d'⟩).toFunctor (c₂.app ⟨d'⟩).toFunctor) = _
              exact (catPullback_mk_eq_of_castIso (qQ.naturality_apply u p) (hφ_nat u p)).symm
            let i₃ := eqToIso hobj_eq
            let i₄ := ((ES d').counitIso.app (objOf d' (Q.map u p))).symm
            exact (hom_eq S.space ((S.equiv d').preimage (i₁ ≪≫ i₂ ≪≫ i₃ ≪≫ i₄).hom)).symm }
      have hk_src : k ≫ S.toSource = qQ := by
        ext d p
        exact hom_eq (yoneda.obj T) ((ES d).counitIso.app (objOf d p)).hom.fst
      have hk_base : k ≫ S.toBase = qQ := by
        ext d p
        exact hom_eq (yoneda.obj T) ((ES d).counitIso.app (objOf d p)).hom.snd
      let m : Q ⟶ S.isomSpace := equalizer.lift k (hk_src.trans hk_base.symm)
      have hm_base : m ≫ S.isomToBase = qQ := by
        change equalizer.lift k _ ≫ equalizer.ι S.toSource S.toBase ≫ S.toBase = qQ
        rw [← Category.assoc, equalizer.lift_ι, hk_base]
      refine ⟨m, hm_base, fun d p => ?_⟩
      have hm_x : (equalizer.ι S.toSource S.toBase).app d (m.app d p) = k.app d p :=
        congrArg (fun t : Q ⟶ S.space => t.app d p) (equalizer.lift_ι k _)
      have hobj_eq : (S.equiv d).obj ⟨⟨(equalizer.ι S.toSource S.toBase).app d (m.app d p)⟩⟩ =
          (S.equiv d).obj (k₀ d p) := congrArg (fun t => (S.equiv d).obj ⟨⟨t⟩⟩) hm_x
      exact isomOf_eq_of_iso S (m.app d p)
        (congrArg (fun t : Q ⟶ yoneda.obj T => t.app d p) hm_base)
        (φ d p) (eqToIso hobj_eq ≪≫ (ES d).counitIso.app (objOf d p))
    -- Helper: `isAlgebraicSpace` of `S.isomSpace` when the target stack is Deligne–Mumford.
    have isomSpace_isAlgSpace : ∀ {G : StackInGroupoids.{u}} (hG : IsDeligneMumford G)
        {c₁ c₂ : (schemeStack T).toSchPseudofunctor.StrongTrans G.toSchPseudofunctor}
        (S : SpaceRep c₁ c₂), IsAlgebraicSpace S.isomSpace := by
      intro G hG c₁ c₂ S
      refine ⟨?_, ?_, ?_⟩
      · let F_sh : Sheaf Scheme.fppfTopology (Type u) := ⟨S.space, S.isAlgebraicSpace.isSheaf⟩
        let P_sh : Sheaf Scheme.fppfTopology (Type u) :=
          ⟨yoneda.obj T, (IsAlgebraicSpace.yoneda_obj T).isSheaf⟩
        let D : WalkingParallelPair ⥤ Sheaf Scheme.fppfTopology (Type u) :=
          parallelPair (⟨S.toSource⟩ : F_sh ⟶ P_sh) (⟨S.toBase⟩ : F_sh ⟶ P_sh)
        let eD : parallelPair S.toSource S.toBase ≅
            D ⋙ sheafToPresheaf Scheme.fppfTopology (Type u) :=
          parallelPairIsoMk (Iso.refl _) (Iso.refl _) (by simp [D]) (by simp [D])
        exact Sheaf.isSheaf_of_isLimit D
          ((Cone.postcompose eD.hom).obj (limit.cone (parallelPair S.toSource S.toBase)))
          ((IsLimit.postcomposeHomEquiv eD _).symm (limit.isLimit _))
      · rw [representableDiagonal_iff]
        intro U g
        let m : S.isomSpace ⟶ S.space := equalizer.ι S.toSource S.toBase
        have hm_mono : Mono m := inferInstanceAs (Mono (equalizer.ι S.toSource S.toBase))
        have hm_rep : yoneda.relativelyRepresentable (g ≫ m) :=
          S.isAlgebraicSpace.representableDiagonal.relativelyRepresentable (g ≫ m)
        intro W h
        obtain ⟨Q, snd, fst, hpb⟩ := hm_rep (h ≫ m)
        have hfac : fst ≫ g = yoneda.map snd ≫ h :=
          (cancel_mono m).1 (by rw [Category.assoc, Category.assoc]; exact hpb.w)
        refine ⟨Q, snd, fst, IsPullback.of_isLimit
          (PullbackCone.isLimitAux' (PullbackCone.mk fst (yoneda.map snd) hfac) fun s => ?_)⟩
        have hms : s.fst ≫ g ≫ m = s.snd ≫ h ≫ m := by
          rw [← Category.assoc, s.condition, Category.assoc]
        refine ⟨hpb.lift s.fst s.snd hms, hpb.lift_fst _ _ _, hpb.lift_snd _ _ _, fun hl₁ hl₂ => ?_⟩
        exact hpb.hom_ext (hl₁.trans (hpb.lift_fst _ _ _).symm) (hl₂.trans (hpb.lift_snd _ _ _).symm)
      · obtain ⟨π, _, _⟩ := (dm_etale_atlas_criterion G hG.isAlgebraicStack).mpr hG T c₁ c₂ S
        exact ⟨π.U, π.a, π.isEtaleAtlas⟩
    -- Helper: structure map of `c(w)` equals `w ≫ c(id_T)`.
    have h_str_map : ∀ {B : Scheme.{u}} {𝒳 : StackOver B} {U : Scheme.{u}}
        (c : StackInGroupoids.Hom (schemeStack U) 𝒳.X) {W : Scheme.{u}} (w : W ⟶ U),
        𝒳.str ((c.app (.mk (op W))).toFunctor.obj (mk (F := yoneda.obj U) w)) =
          w ≫ 𝒳.str ((c.app (.mk (op U))).toFunctor.obj (mk (F := yoneda.obj U) (𝟙 U))) := by
      intro B 𝒳 U c W w
      have hpt : pt (yoneda.obj U) (T := W) (mk (F := yoneda.obj U) w) =
          pt (yoneda.obj U) (T := W)
            (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).map w.op.toLoc).toFunctor.obj
              (mk (F := yoneda.obj U) (𝟙 U))) :=
        (Category.comp_id w).symm.trans (pt_map (yoneda.obj U) w (mk (F := yoneda.obj U) (𝟙 U))).symm
      let h1 : mk (F := yoneda.obj U) w ⟶
          ((schemeStack U).toSchPseudofunctor.map w.op.toLoc).toFunctor.obj
            (mk (F := yoneda.obj U) (𝟙 U)) :=
        homOfEq (yoneda.obj U) (T := W) hpt
      let h2 : (c.app (.mk (op W))).toFunctor.obj (mk (F := yoneda.obj U) w) ⟶
          (𝒳.X.toSchPseudofunctor.map w.op.toLoc).toFunctor.obj
            ((c.app (.mk (op U))).toFunctor.obj (mk (F := yoneda.obj U) (𝟙 U))) :=
        (c.app (.mk (op W))).toFunctor.map h1 ≫
          (c.naturality w.op.toLoc).hom.toNatTrans.app (mk (F := yoneda.obj U) (𝟙 U))
      let h3 : (𝒳.toBase.app (.mk (op W))).toFunctor.obj
            ((c.app (.mk (op W))).toFunctor.obj (mk (F := yoneda.obj U) w)) ⟶
          ((schemeStack B).toSchPseudofunctor.map w.op.toLoc).toFunctor.obj
            ((𝒳.toBase.app (.mk (op U))).toFunctor.obj
              ((c.app (.mk (op U))).toFunctor.obj (mk (F := yoneda.obj U) (𝟙 U)))) :=
        (𝒳.toBase.app (.mk (op W))).toFunctor.map h2 ≫
          (𝒳.toBase.naturality w.op.toLoc).hom.toNatTrans.app
            ((c.app (.mk (op U))).toFunctor.obj (mk (F := yoneda.obj U) (𝟙 U)))
      exact (hom_eq (yoneda.obj B) h3).trans (pt_map (yoneda.obj B) w _)
    let aZ : StackInGroupoids.Hom (schemeStack T) Zover.X := a.vcomp fstP
    let bZ : StackInGroupoids.Hom (schemeStack T) Zover.X := b.vcomp fstP
    let aU : StackInGroupoids.Hom (schemeStack T) (schemeStack U_V) := a.vcomp sndP
    let bU : StackInGroupoids.Hom (schemeStack T) (schemeStack U_V) := b.vcomp sndP
    let aV : StackInGroupoids.Hom (schemeStack T) Vover.X := aZ.vcomp ℓ.left
    let bV : StackInGroupoids.Hom (schemeStack T) Vover.X := bU.vcomp p_V
    have haU_eq_bU_obj : ∀ (d : Scheme.{u}ᵒᵖ) (w : d.unop ⟶ T),
        (aU.app ⟨d⟩).toFunctor.obj (mkT w) = (bU.app ⟨d⟩).toFunctor.obj (mkT w) := by
      intro d w
      let Uover : StackOver U_V := ⟨schemeStack U_V, 𝟙 (schemeStack U_V).toSchPseudofunctor⟩
      have h1 : pt (yoneda.obj U_V) ((aU.app ⟨d⟩).toFunctor.obj (mkT w)) =
          w ≫ pt (yoneda.obj U_V) ((aU.app (.mk (op T))).toFunctor.obj (mkT (𝟙 T))) :=
        h_str_map (𝒳 := Uover) aU w
      have h2 : pt (yoneda.obj U_V) ((bU.app ⟨d⟩).toFunctor.obj (mkT w)) =
          w ≫ pt (yoneda.obj U_V) ((bU.app (.mk (op T))).toFunctor.obj (mkT (𝟙 T))) :=
        h_str_map (𝒳 := Uover) bU w
      exact ULift.ext (Discrete.ext (h1.trans ((congrArg (w ≫ ·) hstr).trans h2.symm)))
    have hstr_pt : ∀ (c : StackInGroupoids.Hom (schemeStack T) (twoFibreProductStack ℓ.left p_V)),
        Vover.str ((p_V.app (.mk (op T))).toFunctor.obj
          ((sndP.app (.mk (op T))).toFunctor.obj ((c.app (.mk (op T))).toFunctor.obj (mkT (𝟙 T))))) =
        Zover.str ((fstP.app (.mk (op T))).toFunctor.obj
          ((c.app (.mk (op T))).toFunctor.obj (mkT (𝟙 T)))) := by
      intro c
      let obj := (c.app (.mk (op T))).toFunctor.obj (mkT (𝟙 T))
      calc Vover.str ((p_V.app (.mk (op T))).toFunctor.obj obj.snd)
          = Vover.str ((ℓ.left.app (.mk (op T))).toFunctor.obj obj.fst) :=
            (hom_eq (yoneda.obj (Spec (CommRingCat.of K)))
              ((Vover.toBase.app (.mk (op T))).toFunctor.map obj.iso.hom)).symm
        _ = Zover.str obj.fst := ℓ.str_app T obj.fst
    have hstrV : Vover.str ((aV.app (.mk (op T))).toFunctor.obj (mkT (𝟙 T))) =
        Vover.str ((bV.app (.mk (op T))).toFunctor.obj (mkT (𝟙 T))) := by
      have ha_eq : (aU.app (.mk (op T))).toFunctor.obj (mkT (𝟙 T)) =
          (bU.app (.mk (op T))).toFunctor.obj (mkT (𝟙 T)) := haU_eq_bU_obj (op T) (𝟙 T)
      exact (ℓ.str_app T _).trans ((hstr_pt a).symm.trans (congrArg (fun x =>
        Vover.str ((p_V.app (.mk (op T))).toFunctor.obj x)) ha_eq))
    have hstrZ : Zover.str ((aZ.app (.mk (op T))).toFunctor.obj (mkT (𝟙 T))) =
        Zover.str ((bZ.app (.mk (op T))).toFunctor.obj (mkT (𝟙 T))) :=
      (hstr_pt a).symm.trans ((congrArg (fun x =>
        Vover.str ((p_V.app (.mk (op T))).toFunctor.obj x)) (haU_eq_bU_obj (op T) (𝟙 T))).trans
        (hstr_pt b))
    obtain ⟨RZ, _⟩ := (hZover.2.1.1.diagonal T aZ).2.2 T bZ
    obtain ⟨RV, _⟩ := (hVover.2.1.1.diagonal T aV).2.2 T bV
    have hRZ_prop : IsProperHom RZ.isomToBase := hZover.2.1.2 T aZ bZ hstrZ RZ
    have hRV_prop : IsProperHom RV.isomToBase := hVover.2.1.2 T aV bV hstrV RV
    -- Naturality of compatibility iso of objects of `Z ×_V h_{U_V}`.
    have twoFibObj_iso_nat : ∀ (c : StackInGroupoids.Hom (schemeStack T) (twoFibreProductStack ℓ.left p_V))
        {d d' : Scheme.{u}ᵒᵖ} (u : d ⟶ d') (w : d.unop ⟶ T),
        ((c.app ⟨d'⟩).toFunctor.obj (mkT (u.unop ≫ w))).iso =
          pullIso (G := Vover.X.toSchPseudofunctor)
            (c₁ := (c.vcomp fstP).vcomp ℓ.left) (c₂ := (c.vcomp sndP).vcomp p_V) u
            ((c.app ⟨d⟩).toFunctor.obj (mkT w)).iso := by
      intro c d d' u w
      ext
      let cZ := c.vcomp fstP
      let cU := c.vcomp sndP
      let cZℓ : (schemeStack T).toSchPseudofunctor.StrongTrans Vover.X.toSchPseudofunctor :=
        cZ.vcomp ℓ.left
      let cUp : (schemeStack T).toSchPseudofunctor.StrongTrans Vover.X.toSchPseudofunctor :=
        cU.vcomp p_V
      let natC := (c.naturality u.toLoc).hom.toNatTrans.app (mkT w)
      let natC_inv := (c.naturality u.toLoc).inv.toNatTrans.app (mkT w)
      have hnatC_w : (ℓ.left.app ⟨d'⟩).toFunctor.map natC.fst ≫
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} ℓ.left p_V u).obj
            ((c.app ⟨d⟩).toFunctor.obj (mkT w))).iso.hom =
          ((c.app ⟨d'⟩).toFunctor.obj (mkT (u.unop ≫ w))).iso.hom ≫
            (p_V.app ⟨d'⟩).toFunctor.map natC.snd := natC.w
      have hnatC_fst : natC.fst = (cZ.naturality u.toLoc).hom.toNatTrans.app (mkT w) := by
        have h := Pseudofunctor.StrongTrans.comp_naturality_hom_app c fstP u.toLoc (mkT w)
        change (cZ.naturality u.toLoc).hom.toNatTrans.app (mkT w) = natC.fst ≫ 𝟙 _ at h
        rw [Category.comp_id] at h
        exact h.symm
      have hnatC_snd_inv : natC_inv.snd = (cU.naturality u.toLoc).inv.toNatTrans.app (mkT w) := by
        have h := Pseudofunctor.StrongTrans.comp_naturality_inv_app c sndP u.toLoc (mkT w)
        change (cU.naturality u.toLoc).inv.toNatTrans.app (mkT w) = 𝟙 _ ≫ natC_inv.snd at h
        rw [Category.id_comp] at h
        exact h.symm
      have hcomp_f : (cZℓ.naturality u.toLoc).hom.toNatTrans.app (mkT w) =
          (ℓ.left.app ⟨d'⟩).toFunctor.map natC.fst ≫
            (ℓ.left.naturality u.toLoc).hom.toNatTrans.app ((cZ.app ⟨d⟩).toFunctor.obj (mkT w)) := by
        rw [hnatC_fst]
        exact Pseudofunctor.StrongTrans.comp_naturality_hom_app cZ ℓ.left u.toLoc (mkT w)
      have hcomp_g : (cUp.naturality u.toLoc).inv.toNatTrans.app (mkT w) =
          (p_V.naturality u.toLoc).inv.toNatTrans.app ((cU.app ⟨d⟩).toFunctor.obj (mkT w)) ≫
            (p_V.app ⟨d'⟩).toFunctor.map natC_inv.snd := by
        rw [hnatC_snd_inv]
        exact Pseudofunctor.StrongTrans.comp_naturality_inv_app cU p_V u.toLoc (mkT w)
      have hnatC_snd_cancel : natC.snd ≫ natC_inv.snd = 𝟙 _ :=
        congrArg CategoricalPullback.Hom.snd
          (Cat.Hom.hom_inv_id_toNatTrans_app (c.naturality u.toLoc) (mkT w))
      have hstep1 : ((c.app ⟨d'⟩).toFunctor.obj (mkT (u.unop ≫ w))).iso.hom =
          (((c.app ⟨d'⟩).toFunctor.obj (mkT (u.unop ≫ w))).iso.hom ≫
            (p_V.app ⟨d'⟩).toFunctor.map natC.snd) ≫
            (p_V.app ⟨d'⟩).toFunctor.map natC_inv.snd := by
        erw [Category.assoc]
        erw [← CategoryTheory.Functor.map_comp, hnatC_snd_cancel, CategoryTheory.Functor.map_id,
          Category.comp_id]
      have hstep2 : ((c.app ⟨d'⟩).toFunctor.obj (mkT (u.unop ≫ w))).iso.hom =
          ((ℓ.left.app ⟨d'⟩).toFunctor.map natC.fst ≫
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} ℓ.left p_V u).obj
              ((c.app ⟨d⟩).toFunctor.obj (mkT w))).iso.hom) ≫
            (p_V.app ⟨d'⟩).toFunctor.map natC_inv.snd :=
        hstep1.trans (congrArg (· ≫ (p_V.app ⟨d'⟩).toFunctor.map natC_inv.snd) hnatC_w.symm)
      refine hstep2.trans ?_
      change ((ℓ.left.app ⟨d'⟩).toFunctor.map natC.fst ≫
          (ℓ.left.naturality u.toLoc).hom.toNatTrans.app ((cZ.app ⟨d⟩).toFunctor.obj (mkT w)) ≫
          (Vover.X.toSchPseudofunctor.map u.toLoc).toFunctor.map
            ((c.app ⟨d⟩).toFunctor.obj (mkT w)).iso.hom ≫
          (p_V.naturality u.toLoc).inv.toNatTrans.app ((cU.app ⟨d⟩).toFunctor.obj (mkT w))) ≫
        (p_V.app ⟨d'⟩).toFunctor.map natC_inv.snd =
        (cZℓ.naturality u.toLoc).hom.toNatTrans.app (mkT w) ≫
          (Vover.X.toSchPseudofunctor.map u.toLoc).toFunctor.map
            ((c.app ⟨d⟩).toFunctor.obj (mkT w)).iso.hom ≫
          (cUp.naturality u.toLoc).inv.toNatTrans.app (mkT w)
      rw [hcomp_f, hcomp_g]
      exact (Category.assoc _ _ _).trans (congrArg _ ((Category.assoc _ _ _).trans
        (congrArg _ (Category.assoc _ _ _)))) |>.trans (Category.assoc _ _ _).symm
    -- Build `u₁, u₂ : RZ.isomSpace ⟶ RV.isomSpace` over `yoneda.obj T`.
    let φ₁ : ∀ (d : Scheme.{u}ᵒᵖ) (r : RZ.isomSpace.obj d),
        (aV.app ⟨d⟩).toFunctor.obj (mkT (RZ.isomToBase.app d r)) ≅
          (bV.app ⟨d⟩).toFunctor.obj (mkT (RZ.isomToBase.app d r)) := fun d r =>
      (ℓ.left.app ⟨d⟩).toFunctor.mapIso (isomOf RZ d r) ≪≫
        ((b.app ⟨d⟩).toFunctor.obj (mkT (RZ.isomToBase.app d r))).iso
    have hφ₁_nat : ∀ {d d' : Scheme.{u}ᵒᵖ} (u : d ⟶ d') (r : RZ.isomSpace.obj d),
        castIso (RZ.isomToBase.naturality_apply u r) (φ₁ d' (RZ.isomSpace.map u r)) =
          pullIso u (φ₁ d r) := by
      intro d d' u r
      have h1 : castIso (RZ.isomToBase.naturality_apply u r)
            (isomOf RZ d' (RZ.isomSpace.map u r)) = pullIso u (isomOf RZ d r) :=
        isomOf_nat RZ u r
      have h2 : castIso (c₁ := bZ.vcomp ℓ.left) (c₂ := bV) (RZ.isomToBase.naturality_apply u r)
            ((b.app ⟨d'⟩).toFunctor.obj (mkT (RZ.isomToBase.app d' (RZ.isomSpace.map u r)))).iso =
          pullIso u ((b.app ⟨d⟩).toFunctor.obj (mkT (RZ.isomToBase.app d r))).iso :=
        (castIso_dep (c₁ := bZ.vcomp ℓ.left) (c₂ := bV)
          (fun w => ((b.app ⟨d'⟩).toFunctor.obj (mkT w)).iso)
          (RZ.isomToBase.naturality_apply u r)).trans
          (twoFibObj_iso_nat b u (RZ.isomToBase.app d r))
      dsimp only [φ₁]
      erw [castIso_isoTrans (c₁ := aZ.vcomp ℓ.left) (c₂ := bZ.vcomp ℓ.left) (c₃ := bU.vcomp p_V),
        ← castIso_map ℓ.left, h1, pullIso_map, h2]
      exact (pullIso_isoTrans (c₁ := aZ.vcomp ℓ.left) (c₂ := bZ.vcomp ℓ.left)
        (c₃ := bU.vcomp p_V) u _ _).symm
    let u₁_data := mkToIsomSpace RV RZ.isomToBase φ₁ hφ₁_nat
    let u₁ : RZ.isomSpace ⟶ RV.isomSpace := u₁_data.1
    have hu₁_base : u₁ ≫ RV.isomToBase = RZ.isomToBase := u₁_data.2.1
    let isoAU : ∀ (d : Scheme.{u}ᵒᵖ) (w : d.unop ⟶ T),
        (aU.app ⟨d⟩).toFunctor.obj (mkT w) ≅ (bU.app ⟨d⟩).toFunctor.obj (mkT w) :=
      fun d w => eqToIso (haU_eq_bU_obj d w)
    have hisoAU_nat : ∀ {d d' : Scheme.{u}ᵒᵖ} (u : d ⟶ d') (w : d.unop ⟶ T),
        isoAU d' (u.unop ≫ w) = pullIso u (isoAU d w) := by
      intro d d' u w
      ext
      exact Subsingleton.elim (α := ((aU.app ⟨d'⟩).toFunctor.obj (mkT (u.unop ≫ w))).down ⟶
        ((bU.app ⟨d'⟩).toFunctor.obj (mkT (u.unop ≫ w))).down) _ _
    let φ₂ : ∀ (d : Scheme.{u}ᵒᵖ) (r : RZ.isomSpace.obj d),
        (aV.app ⟨d⟩).toFunctor.obj (mkT (RZ.isomToBase.app d r)) ≅
          (bV.app ⟨d⟩).toFunctor.obj (mkT (RZ.isomToBase.app d r)) := fun d r =>
      ((a.app ⟨d⟩).toFunctor.obj (mkT (RZ.isomToBase.app d r))).iso ≪≫
        (p_V.app ⟨d⟩).toFunctor.mapIso (isoAU d (RZ.isomToBase.app d r))
    have hφ₂_nat : ∀ {d d' : Scheme.{u}ᵒᵖ} (u : d ⟶ d') (r : RZ.isomSpace.obj d),
        castIso (RZ.isomToBase.naturality_apply u r) (φ₂ d' (RZ.isomSpace.map u r)) =
          pullIso u (φ₂ d r) := by
      intro d d' u r
      have h1 : castIso (c₁ := aZ.vcomp ℓ.left) (c₂ := aU.vcomp p_V)
            (RZ.isomToBase.naturality_apply u r)
            ((a.app ⟨d'⟩).toFunctor.obj (mkT (RZ.isomToBase.app d' (RZ.isomSpace.map u r)))).iso =
          pullIso (c₁ := aZ.vcomp ℓ.left) (c₂ := aU.vcomp p_V) u
            ((a.app ⟨d⟩).toFunctor.obj (mkT (RZ.isomToBase.app d r))).iso :=
        (castIso_dep (c₁ := aZ.vcomp ℓ.left) (c₂ := aU.vcomp p_V)
          (fun w => ((a.app ⟨d'⟩).toFunctor.obj (mkT w)).iso)
          (RZ.isomToBase.naturality_apply u r)).trans
          (twoFibObj_iso_nat a u (RZ.isomToBase.app d r))
      have h2 : castIso (RZ.isomToBase.naturality_apply u r)
            (isoAU d' (RZ.isomToBase.app d' (RZ.isomSpace.map u r))) =
          pullIso u (isoAU d (RZ.isomToBase.app d r)) :=
        (castIso_dep (fun w => isoAU d' w) (RZ.isomToBase.naturality_apply u r)).trans
          (hisoAU_nat u (RZ.isomToBase.app d r))
      dsimp only [φ₂]
      erw [castIso_isoTrans (c₁ := aZ.vcomp ℓ.left) (c₂ := aU.vcomp p_V) (c₃ := bU.vcomp p_V),
        h1, ← castIso_map p_V, h2, pullIso_map]
      exact (pullIso_isoTrans (c₁ := aZ.vcomp ℓ.left) (c₂ := aU.vcomp p_V)
        (c₃ := bU.vcomp p_V) u _ _).symm
    let u₂_data := mkToIsomSpace RV RZ.isomToBase φ₂ hφ₂_nat
    let u₂ : RZ.isomSpace ⟶ RV.isomSpace := u₂_data.1
    have hu₂_base : u₂ ≫ RV.isomToBase = RZ.isomToBase := u₂_data.2.1
    -- Build `toZ : R.isomSpace ⟶ RZ.isomSpace` over `yoneda.obj T`.
    let toZ_data := mkToIsomSpace RZ R.isomToBase
      (fun d r => (fstP.app ⟨d⟩).toFunctor.mapIso (isomOf R d r))
      (fun {d d'} u r => by rw [← castIso_map fstP, isomOf_nat, pullIso_map])
    let toZ : R.isomSpace ⟶ RZ.isomSpace := toZ_data.1
    have htoZ_base : toZ ≫ RZ.isomToBase = R.isomToBase := toZ_data.2.1
    have htoZ_u : toZ ≫ u₁ = toZ ≫ u₂ := by
      ext d r
      let rZ := toZ.app d r
      have hw1 : RV.isomToBase.app d (u₁.app d rZ) = RZ.isomToBase.app d rZ :=
        congrArg (fun t : RZ.isomSpace ⟶ yoneda.obj T => t.app d rZ) hu₁_base
      have hw2 : RV.isomToBase.app d (u₂.app d rZ) = RZ.isomToBase.app d rZ :=
        congrArg (fun t : RZ.isomSpace ⟶ yoneda.obj T => t.app d rZ) hu₂_base
      have hwp : RZ.isomToBase.app d rZ = R.isomToBase.app d r :=
        congrArg (fun t : R.isomSpace ⟶ yoneda.obj T => t.app d r) htoZ_base
      have hφ_eq : φ₁ d rZ = φ₂ d rZ := by
        apply castIso_inj hwp
        have hZ_eq : castIso hwp (isomOf RZ d rZ) =
            (fstP.app ⟨d⟩).toFunctor.mapIso (isomOf R d r) :=
          toZ_data.2.2 d r
        have hU_eq : castIso hwp (isoAU d (RZ.isomToBase.app d rZ)) =
            (sndP.app ⟨d⟩).toFunctor.mapIso (isomOf R d r) := by
          rw [castIso_dep (fun w => isoAU d w) hwp]
          ext
          exact Subsingleton.elim (α := ((aU.app ⟨d⟩).toFunctor.obj (mkT (R.isomToBase.app d r))).down ⟶
            ((bU.app ⟨d⟩).toFunctor.obj (mkT (R.isomToBase.app d r))).down) _ _
        have hb_eq : castIso (c₁ := bZ.vcomp ℓ.left) (c₂ := bV) hwp
              ((b.app ⟨d⟩).toFunctor.obj (mkT (RZ.isomToBase.app d rZ))).iso =
            ((b.app ⟨d⟩).toFunctor.obj (mkT (R.isomToBase.app d r))).iso :=
          castIso_dep (c₁ := bZ.vcomp ℓ.left) (c₂ := bV)
            (fun w => ((b.app ⟨d⟩).toFunctor.obj (mkT w)).iso) hwp
        have ha_eq : castIso (c₁ := aV) (c₂ := aU.vcomp p_V) hwp
              ((a.app ⟨d⟩).toFunctor.obj (mkT (RZ.isomToBase.app d rZ))).iso =
            ((a.app ⟨d⟩).toFunctor.obj (mkT (R.isomToBase.app d r))).iso :=
          castIso_dep (c₁ := aV) (c₂ := aU.vcomp p_V)
            (fun w => ((a.app ⟨d⟩).toFunctor.obj (mkT w)).iso) hwp
        dsimp only [φ₁, φ₂]
        erw [castIso_isoTrans (c₁ := aV) (c₂ := bZ.vcomp ℓ.left) (c₃ := bV),
          castIso_isoTrans (c₁ := aV) (c₂ := aU.vcomp p_V) (c₃ := bV),
          ← castIso_map ℓ.left, ← castIso_map p_V, hZ_eq, hU_eq, hb_eq, ha_eq]
        ext
        exact (isomOf R d r).hom.w
      refine isomSpace_ext RV (hw1.trans hw2.symm) ?_
      apply castIso_inj hw2
      erw [castIso_trans, u₁_data.2.2 d rZ, u₂_data.2.2 d rZ, hφ_eq]
    -- Equalizer closed subfunctor `E = pullback (pullback.diagonal RV.isomToBase) ⟨u₁, u₂⟩`.
    let uPair : RZ.isomSpace ⟶ pullback RV.isomToBase RV.isomToBase :=
      pullback.lift u₁ u₂ (hu₁_base.trans hu₂_base.symm)
    let E := pullback (pullback.diagonal RV.isomToBase) uPair
    let j : E ⟶ RZ.isomSpace := pullback.snd (pullback.diagonal RV.isomToBase) uPair
    have : MorphismProperty.RespectsIso @AlgebraicGeometry.IsClosedImmersion.{u} :=
      MorphismProperty.IsStableUnderBaseChange.respectsIso
    have : MorphismProperty.IsStableUnderBaseChange
        (MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion.{u}) :=
      MorphismProperty.relative_isStableUnderBaseChange _
    have hj_cl : MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion j :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback
        (IsPullback.of_hasPullback (pullback.diagonal RV.isomToBase) uPair) hRV_prop.1
    have hAlgRZ : IsAlgebraicSpace RZ.isomSpace := isomSpace_isAlgSpace hZover.1 RZ
    have hAlgRV : IsAlgebraicSpace RV.isomSpace := isomSpace_isAlgSpace hVover.1 RV
    have hAlgE : IsAlgebraicSpace E :=
      isAlgebraicSpace_pullback (pullback.diagonal RV.isomToBase) uPair hAlgRV hAlgRZ
        (isAlgebraicSpace_pullback RV.isomToBase RV.isomToBase hAlgRV hAlgRV
          (IsAlgebraicSpace.yoneda_obj T))
    have hE_prop : IsProperHom (j ≫ RZ.isomToBase) :=
      isProperHom_comp_closedImmersion j RZ.isomToBase hAlgE hAlgRZ hj_cl hRZ_prop
    -- Build `toE : R.isomSpace ⟶ E` over `yoneda.obj T` and show it is an isomorphism.
    let toE : R.isomSpace ⟶ E :=
      pullback.lift (toZ ≫ u₁) toZ (by
        apply pullback.hom_ext
        · simp [uPair]
        · simp [uPair, htoZ_u])
    have htoE_base : toE ≫ j ≫ RZ.isomToBase = R.isomToBase := by
      rw [← Category.assoc, pullback.lift_snd, htoZ_base]
    have htoE_iso : IsIso toE := by
      rw [NatTrans.isIso_iff_isIso_app]
      intro d
      rw [isIso_iff_bijective]
      constructor
      · intro r₁ r₂ hEq
        have hZ : toZ.app d r₁ = toZ.app d r₂ := by
          have := congrArg (j.app d) hEq
          simpa [toE, j, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app] using this
        have hw : R.isomToBase.app d r₁ = R.isomToBase.app d r₂ := by
          have := congrArg (RZ.isomToBase.app d) hZ
          simpa [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, htoZ_base] using this
        refine isomSpace_ext R hw ?_
        have hfst : (fstP.app ⟨d⟩).toFunctor.mapIso (castIso hw (isomOf R d r₁)) =
            (fstP.app ⟨d⟩).toFunctor.mapIso (isomOf R d r₂) := by
          erw [castIso_map fstP, ← toZ_data.2.2 d r₁, ← toZ_data.2.2 d r₂, castIso_trans]
          exact castIso_isomOf_eq RZ hZ _ _
        have hsnd : (sndP.app ⟨d⟩).toFunctor.mapIso (castIso hw (isomOf R d r₁)) =
            (sndP.app ⟨d⟩).toFunctor.mapIso (isomOf R d r₂) := by
          ext
          exact Subsingleton.elim (α := ((aU.app ⟨d⟩).toFunctor.obj (mkT (R.isomToBase.app d r₂))).down ⟶
            ((bU.app ⟨d⟩).toFunctor.obj (mkT (R.isomToBase.app d r₂))).down) _ _
        ext
        apply CategoricalPullback.hom_ext
        · exact congrArg Iso.hom hfst
        · exact congrArg Iso.hom hsnd
      · intro e
        let rZ : RZ.isomSpace.obj d := j.app d e
        let w : d.unop ⟶ T := RZ.isomToBase.app d rZ
        have hu12 : u₁.app d rZ = u₂.app d rZ := by
          have hc1 := congrArg (fun t : E ⟶ RV.isomSpace => t.app d e)
            (congrArg (· ≫ pullback.fst RV.isomToBase RV.isomToBase)
              (pullback.condition (f := pullback.diagonal RV.isomToBase) (g := uPair)))
          have hc2 := congrArg (fun t : E ⟶ RV.isomSpace => t.app d e)
            (congrArg (· ≫ pullback.snd RV.isomToBase RV.isomToBase)
              (pullback.condition (f := pullback.diagonal RV.isomToBase) (g := uPair)))
          simp only [Category.assoc, pullback.diagonal_fst, pullback.diagonal_snd, Category.comp_id,
            uPair, pullback.lift_fst, pullback.lift_snd] at hc1 hc2
          exact hc1.symm.trans hc2
        have hφ_eq : φ₁ d rZ = φ₂ d rZ := by
          rw [← u₁_data.2.2 d rZ, ← u₂_data.2.2 d rZ]
          exact castIso_isomOf_eq RV hu12 _ _
        let isoR : (a.app ⟨d⟩).toFunctor.obj (mkT w) ≅ (b.app ⟨d⟩).toFunctor.obj (mkT w) :=
          CategoricalPullback.mkIso (isomOf RZ d rZ) (isoAU d w) (congrArg Iso.hom hφ_eq)
        let objR : CategoricalPullback (a.app ⟨d⟩).toFunctor (b.app ⟨d⟩).toFunctor :=
          ⟨mkT w, mkT w, isoR⟩
        have := R.isEquivalence
        let ER := (R.equiv d).asEquivalence
        let xR : R.space.obj d := pt R.space (T := d.unop) (ER.inverse.obj objR)
        have hxR_src : R.toSource.app d xR = w := hom_eq (yoneda.obj T) (ER.counitIso.app objR).hom.fst
        have hxR_base : R.toBase.app d xR = w := hom_eq (yoneda.obj T) (ER.counitIso.app objR).hom.snd
        have hxR_cond : (yonedaEquiv.symm xR : yoneda.obj d.unop ⟶ R.space) ≫ R.toSource =
            yonedaEquiv.symm xR ≫ R.toBase := by
          apply yonedaEquiv.injective
          rw [yonedaEquiv_comp, yonedaEquiv_comp]
          simpa only [Equiv.apply_symm_apply] using hxR_src.trans hxR_base.symm
        let r : R.isomSpace.obj d := yonedaEquiv (equalizer.lift (yonedaEquiv.symm xR) hxR_cond)
        have hr_x : (equalizer.ι R.toSource R.toBase).app d r = xR := by
          have h := congrArg yonedaEquiv (equalizer.lift_ι (yonedaEquiv.symm xR) hxR_cond)
          rw [yonedaEquiv_comp] at h
          exact h.trans (Equiv.apply_symm_apply _ xR)
        have hr_w : R.isomToBase.app d r = w := by
          change R.toBase.app d ((equalizer.ι R.toSource R.toBase).app d r) = w
          rw [hr_x]; exact hxR_base
        have hr_iso : castIso hr_w (isomOf R d r) = isoR :=
          isomOf_eq_of_iso R r hr_w isoR
            (eqToIso (congrArg (fun t => (R.equiv d).obj ⟨⟨t⟩⟩) hr_x) ≪≫ ER.counitIso.app objR)
        refine ⟨r, ?_⟩
        have htoZ_r : toZ.app d r = rZ := by
          have hb : RZ.isomToBase.app d (toZ.app d r) = w :=
            (congrArg (fun t : R.isomSpace ⟶ yoneda.obj T => t.app d r) htoZ_base).trans hr_w
          refine isomSpace_ext RZ hb ?_
          have h1 : castIso hb (isomOf RZ d (toZ.app d r)) =
              castIso hr_w (castIso (congrArg (fun t : R.isomSpace ⟶ yoneda.obj T => t.app d r) htoZ_base)
                (isomOf RZ d (toZ.app d r))) := (castIso_trans _ _ _).symm
          rw [h1, toZ_data.2.2 d r, ← castIso_map fstP, hr_iso]
          rfl
        have hj_mono : Mono j := by
          rw [NatTrans.mono_iff_mono_app]
          intro d'
          rw [mono_iff_injective]
          intro x y hxy
          have hu : (yonedaEquiv.symm x : yoneda.obj d'.unop ⟶ E) ≫ j =
              yonedaEquiv.symm y ≫ j := by
            apply yonedaEquiv.injective
            rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hxy]
          have : AlgebraicGeometry.IsClosedImmersion (hj_cl.rep.snd (yonedaEquiv.symm x ≫ j)) :=
            hj_cl.property_snd _
          have : Mono (hj_cl.rep.snd (yonedaEquiv.symm x ≫ j)) :=
            SurjectiveOnStalks.mono_of_injective
              (hj_cl.rep.snd _).isClosedEmbedding.isEmbedding.injective
          have hi1 : (yonedaEquiv.symm x : yoneda.obj d'.unop ⟶ E) ≫ j =
              yoneda.map (𝟙 d'.unop) ≫ (yonedaEquiv.symm x ≫ j) := by simp
          have hi2 : (yonedaEquiv.symm y : yoneda.obj d'.unop ⟶ E) ≫ j =
              yoneda.map (𝟙 d'.unop) ≫ (yonedaEquiv.symm x ≫ j) := by rw [← hu]; simp
          have hc : hj_cl.rep.lift (yonedaEquiv.symm x) (𝟙 d'.unop) hi1 =
              hj_cl.rep.lift (yonedaEquiv.symm y) (𝟙 d'.unop) hi2 := (cancel_mono (hj_cl.rep.snd _)).1
            ((hj_cl.rep.lift_snd _ _ hi1).trans (hj_cl.rep.lift_snd _ _ hi2).symm)
          have hxy' : (yonedaEquiv.symm x : yoneda.obj d'.unop ⟶ E) = yonedaEquiv.symm y := by
            rw [← hj_cl.rep.lift_fst (yonedaEquiv.symm x) (𝟙 d'.unop) hi1,
              ← hj_cl.rep.lift_fst (yonedaEquiv.symm y) (𝟙 d'.unop) hi2]
            exact congrArg (fun k => yoneda.map k ≫ hj_cl.rep.fst _) hc
          exact yonedaEquiv.symm.injective hxy'
        have hj_app_inj : Function.Injective (j.app d) :=
          (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1 hj_mono d)
        apply hj_app_inj
        have : j.app d (toE.app d r) = toZ.app d r :=
          congrArg (fun t : R.isomSpace ⟶ RZ.isomSpace => t.app d r) (pullback.lift_snd (toZ ≫ u₁) toZ _)
        exact this.trans htoZ_r
    exact (isProperHom_iff_of_iso (asIso toE) htoE_base).2 hE_prop

/-- The 2-fibre product stack `Z x_V U_V` is of finite type over `U_V`, when `Z` and `V` are
separated finite-type Deligne-Mumford stacks over a field. -/
private theorem fibre_product_stack_isFiniteType
    {K : Type u} [Field K]
    {Zover Vover : StackOver (Spec (CommRingCat.of K))}
    (hZover : IsDeligneMumford Zover.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Zover ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Zover)
    (hVover : IsDeligneMumford Vover.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Vover ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Vover)
    (ℓ : StackOver.Hom Zover Vover)
    {U_V : Scheme.{u}} (p_V : StackInGroupoids.Hom (schemeStack U_V) Vover.X)
    (hPdm : IsDeligneMumford (twoFibreProductStack ℓ.left p_V)) :
    dmFiniteTypeProperStacks.IsFiniteTypeStack
      ⟨twoFibreProductStack ℓ.left p_V, TauCeti.Stack.twoFiberProduct.snd ℓ.left p_V⟩ := by
    rw [dmFiniteTypeProperStacks_isFiniteTypeStack_iff]
    refine ⟨hPdm.isAlgebraicStack, ?_⟩
    classical
    obtain ⟨_, A, hUqc, hUlft⟩ := hZover.2.2
    let mk : ∀ {F : SchemePresheaf.{u}} {d : Scheme.{u}ᵒᵖ}, F.obj d →
        (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F).obj ⟨d⟩ :=
      fun x => (⟨⟨x⟩⟩ : ULift.{u + 1} (Discrete _))
    have h_str_map : ∀ {𝒳 : StackOver (Spec (CommRingCat.of K))} {U : Scheme.{u}}
        (c : StackInGroupoids.Hom (schemeStack U) 𝒳.X) {W : Scheme.{u}} (w : W ⟶ U),
        𝒳.str ((c.app (.mk (op W))).toFunctor.obj (mk (F := yoneda.obj U) w)) =
          w ≫ 𝒳.str ((c.app (.mk (op U))).toFunctor.obj (mk (F := yoneda.obj U) (𝟙 U))) := by
      intro 𝒳 U c W w
      have hpt : pt (yoneda.obj U) (T := W) (mk (F := yoneda.obj U) w) =
          pt (yoneda.obj U) (T := W)
            (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).map w.op.toLoc).toFunctor.obj
              (mk (F := yoneda.obj U) (𝟙 U))) :=
        (Category.comp_id w).symm.trans (pt_map (yoneda.obj U) w (mk (F := yoneda.obj U) (𝟙 U))).symm
      let h1 : mk (F := yoneda.obj U) w ⟶
          ((schemeStack U).toSchPseudofunctor.map w.op.toLoc).toFunctor.obj
            (mk (F := yoneda.obj U) (𝟙 U)) :=
        homOfEq (yoneda.obj U) (T := W) hpt
      let h2 : (c.app (.mk (op W))).toFunctor.obj (mk (F := yoneda.obj U) w) ⟶
          (𝒳.X.toSchPseudofunctor.map w.op.toLoc).toFunctor.obj
            ((c.app (.mk (op U))).toFunctor.obj (mk (F := yoneda.obj U) (𝟙 U))) :=
        (c.app (.mk (op W))).toFunctor.map h1 ≫
          (c.naturality w.op.toLoc).hom.toNatTrans.app (mk (F := yoneda.obj U) (𝟙 U))
      let h3 : (𝒳.toBase.app (.mk (op W))).toFunctor.obj
            ((c.app (.mk (op W))).toFunctor.obj (mk (F := yoneda.obj U) w)) ⟶
          ((schemeStack (Spec (CommRingCat.of K))).toSchPseudofunctor.map w.op.toLoc).toFunctor.obj
            ((𝒳.toBase.app (.mk (op U))).toFunctor.obj
              ((c.app (.mk (op U))).toFunctor.obj (mk (F := yoneda.obj U) (𝟙 U)))) :=
        (𝒳.toBase.app (.mk (op W))).toFunctor.map h2 ≫
          (𝒳.toBase.naturality w.op.toLoc).hom.toNatTrans.app
            ((c.app (.mk (op U))).toFunctor.obj (mk (F := yoneda.obj U) (𝟙 U)))
      exact (hom_eq (yoneda.obj (Spec (CommRingCat.of K))) h3).trans
        (pt_map (yoneda.obj (Spec (CommRingCat.of K))) w _)
    -- Step 1: Form `P = A.U ×_{Spec K} U_V`; `p₂ : P ⟶ U_V` is quasi-compact and lft.
    let uB : A.U ⟶ Spec (CommRingCat.of K) := Zover.atlasStr A
    let vB : U_V ⟶ Spec (CommRingCat.of K) :=
      Vover.str ((p_V.app (.mk (op U_V))).toFunctor.obj (mk (F := yoneda.obj U_V) (𝟙 U_V)))
    have : QuasiCompact uB := hUqc
    have : LocallyOfFiniteType uB := hUlft
    let P : Scheme.{u} := pullback uB vB
    let p₁ : P ⟶ A.U := pullback.fst uB vB
    let p₂ : P ⟶ U_V := pullback.snd uB vB
    have hPqc : QuasiCompact p₂ := inferInstance
    have hPlft : LocallyOfFiniteType p₂ := inferInstance
    let af : StackInGroupoids.Hom (schemeStack A.U) Vover.X :=
      Pseudofunctor.StrongTrans.vcomp A.map ℓ.left
    let bg : StackInGroupoids.Hom (schemeStack U_V) Vover.X :=
      Pseudofunctor.StrongTrans.vcomp (𝟙 (schemeStack U_V).toSchPseudofunctor) p_V
    let aP : StackInGroupoids.Hom (schemeStack P) Vover.X :=
      Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map p₁)) af
    let bP : StackInGroupoids.Hom (schemeStack P) Vover.X :=
      Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map p₂)) bg
    have hStrEq :
        Vover.str ((aP.app (.mk (op P))).toFunctor.obj (mk (F := yoneda.obj P) (𝟙 P))) =
        Vover.str ((bP.app (.mk (op P))).toFunctor.obj (mk (F := yoneda.obj P) (𝟙 P))) := by
      have ha : Vover.str ((aP.app (.mk (op P))).toFunctor.obj (mk (F := yoneda.obj P) (𝟙 P))) =
          p₁ ≫ uB := by
        change Vover.str ((ℓ.left.app (.mk (op P))).toFunctor.obj
          ((A.map.app (.mk (op P))).toFunctor.obj (mk (F := yoneda.obj A.U) (𝟙 P ≫ p₁)))) = p₁ ≫ uB
        rw [Category.id_comp, ℓ.str_app]
        exact h_str_map A.map p₁
      have hb : Vover.str ((bP.app (.mk (op P))).toFunctor.obj (mk (F := yoneda.obj P) (𝟙 P))) =
          p₂ ≫ vB := by
        change Vover.str ((p_V.app (.mk (op P))).toFunctor.obj
          (mk (F := yoneda.obj U_V) (𝟙 P ≫ p₂))) = p₂ ≫ vB
        rw [Category.id_comp]
        exact h_str_map p_V p₂
      rw [ha, hb]
      exact pullback.condition
    -- Step 2: Represent `R_V.isomSpace` by a scheme `Z` finite over `P`.
    obtain ⟨R_V, -⟩ := (hVover.1.isAlgebraicStack.diagonal P aP).2.2 P bP
    have hFinScheme : ∃ (Z : Scheme.{u}) (q : Z ⟶ P) (iso : yoneda.obj Z ≅ R_V.isomSpace),
        IsFinite q ∧ iso.hom ≫ R_V.isomToBase = yoneda.map q := by
      have hProp : IsProperHom R_V.isomToBase := hVover.2.1.2 P aP bP hStrEq R_V
      have hUnram : ∃ π : EtalePresentation R_V.isomSpace,
          FormallyUnramified (yoneda.preimage (π.a ≫ R_V.isomToBase)) ∧
            LocallyOfFiniteType (yoneda.preimage (π.a ≫ R_V.isomToBase)) :=
        (dm_etale_atlas_criterion Vover.X hVover.1.isAlgebraicStack).mpr hVover.1 P aP bP R_V
      have hAlgSpace : IsAlgebraicSpace R_V.isomSpace := by
        refine ⟨?_, ?_, ?_⟩
        · let F_sh : Sheaf Scheme.fppfTopology (Type u) := ⟨R_V.space, R_V.isAlgebraicSpace.isSheaf⟩
          let P_sh : Sheaf Scheme.fppfTopology (Type u) :=
            ⟨yoneda.obj P, (IsAlgebraicSpace.yoneda_obj P).isSheaf⟩
          let D : WalkingParallelPair ⥤ Sheaf Scheme.fppfTopology (Type u) :=
            parallelPair (⟨R_V.toSource⟩ : F_sh ⟶ P_sh) (⟨R_V.toBase⟩ : F_sh ⟶ P_sh)
          let eD : parallelPair R_V.toSource R_V.toBase ≅
              D ⋙ sheafToPresheaf Scheme.fppfTopology (Type u) :=
            parallelPairIsoMk (Iso.refl _) (Iso.refl _) (by simp [D]) (by simp [D])
          exact Sheaf.isSheaf_of_isLimit D
            ((Cone.postcompose eD.hom).obj (limit.cone (parallelPair R_V.toSource R_V.toBase)))
            ((IsLimit.postcomposeHomEquiv eD _).symm (limit.isLimit _))
        · rw [representableDiagonal_iff]
          intro U g
          let m : R_V.isomSpace ⟶ R_V.space := equalizer.ι R_V.toSource R_V.toBase
          have hm_mono : Mono m := inferInstanceAs (Mono (equalizer.ι R_V.toSource R_V.toBase))
          have hm_rep : yoneda.relativelyRepresentable (g ≫ m) :=
            R_V.isAlgebraicSpace.representableDiagonal.relativelyRepresentable (g ≫ m)
          intro W h
          obtain ⟨Q, snd, fst, hpb⟩ := hm_rep (h ≫ m)
          have hfac : fst ≫ g = yoneda.map snd ≫ h :=
            (cancel_mono m).1 (by rw [Category.assoc, Category.assoc]; exact hpb.w)
          refine ⟨Q, snd, fst, IsPullback.of_isLimit
            (PullbackCone.isLimitAux' (PullbackCone.mk fst (yoneda.map snd) hfac) fun s => ?_)⟩
          have hms : s.fst ≫ g ≫ m = s.snd ≫ h ≫ m := by
            rw [← Category.assoc, s.condition, Category.assoc]
          refine ⟨hpb.lift s.fst s.snd hms, hpb.lift_fst _ _ _, hpb.lift_snd _ _ _, fun hl₁ hl₂ => ?_⟩
          exact hpb.hom_ext (hl₁.trans (hpb.lift_fst _ _ _).symm) (hl₂.trans (hpb.lift_snd _ _ _).symm)
        · obtain ⟨π, _, _⟩ := hUnram
          exact ⟨π.U, π.a, π.isEtaleAtlas⟩
      have hLocFinPres := FiniteInertiaOfSeparated.etale_local_finite_presentation
        hAlgSpace R_V.isomToBase hProp hUnram
      have hLocFinScheme : ∀ x : P, ∃ (V : Scheme.{u}) (v : V ⟶ P),
          IsAffine V ∧ Etale v ∧ x ∈ Set.range v ∧
            ∃ (Z : Scheme.{u}) (q : Z ⟶ V)
              (iso : yoneda.obj Z ≅ pullback R_V.isomToBase (yoneda.map v)),
              IsFinite q ∧ iso.hom ≫ pullback.snd R_V.isomToBase (yoneda.map v) = yoneda.map q := by
        intro x
        obtain ⟨V, v, hV, hv, hx, hFinV⟩ := hLocFinPres x
        have hAlgV : IsAlgebraicSpace (pullback R_V.isomToBase (yoneda.map v)) :=
          isAlgebraicSpace_pullback R_V.isomToBase (yoneda.map v) hAlgSpace
            (IsAlgebraicSpace.yoneda_obj V) (IsAlgebraicSpace.yoneda_obj P)
        have hSepV : IsSeparatedHom (pullback.snd R_V.isomToBase (yoneda.map v)) := by
          let q := R_V.isomToBase
          let s := yoneda.map v
          let p := pullback.snd q s
          let mapPP : pullback p p ⟶ pullback q q :=
            pullback.lift (pullback.fst p p ≫ pullback.fst q s)
              (pullback.snd p p ≫ pullback.fst q s) (by
                rw [Category.assoc, pullback.condition, Category.assoc, pullback.condition,
                  ← Category.assoc, pullback.condition, Category.assoc])
          have hcomm_pb : pullback.fst q s ≫ pullback.diagonal q = pullback.diagonal p ≫ mapPP := by
            apply pullback.hom_ext <;> simp [mapPP, Category.assoc]
          have hpb : IsPullback (pullback.fst q s) (pullback.diagonal p) (pullback.diagonal q) mapPP := by
            refine IsPullback.of_isLimit
              (PullbackCone.isLimitAux' (PullbackCone.mk (pullback.fst q s) (pullback.diagonal p) hcomm_pb)
                fun c => ?_)
            have hc₁ : c.snd ≫ pullback.fst p p ≫ pullback.fst q s = c.fst := by
              have := congrArg (· ≫ pullback.fst q q) c.condition.symm
              simpa [mapPP, Category.assoc] using this
            have hc₂ : c.snd ≫ pullback.snd p p ≫ pullback.fst q s = c.fst := by
              have := congrArg (· ≫ pullback.snd q q) c.condition.symm
              simpa [mapPP, Category.assoc] using this
            refine ⟨c.snd ≫ pullback.fst p p, hc₁, ?_, ?_⟩
            · dsimp only [PullbackCone.mk_snd]
              apply pullback.hom_ext
              · simp [Category.assoc]
              · simp only [Category.assoc, pullback.diagonal_snd, Category.comp_id]
                apply pullback.hom_ext
                · simpa only [Category.assoc] using hc₁.trans hc₂.symm
                · simpa only [Category.assoc] using
                    congrArg (c.snd ≫ ·) (pullback.condition (f := p) (g := p))
            · intro l _ hl₂
              dsimp only [PullbackCone.mk_snd] at hl₂
              have := congrArg (· ≫ pullback.fst p p) hl₂
              simpa [Category.assoc] using this
          have : MorphismProperty.RespectsIso @AlgebraicGeometry.IsClosedImmersion.{u} :=
            MorphismProperty.IsStableUnderBaseChange.respectsIso
          have : MorphismProperty.IsStableUnderBaseChange
              (MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion.{u}) :=
            MorphismProperty.relative_isStableUnderBaseChange _
          have hq_sep : MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion.{u}
              (pullback.diagonal q) := hProp.1
          exact MorphismProperty.IsStableUnderBaseChange.of_isPullback hpb hq_sep
        obtain ⟨Z, q, iso, hq, hcomm⟩ :=
          FiniteInertiaOfSeparated.finite_scheme_of_separated_finite_presentation
            hAlgV (pullback.snd R_V.isomToBase (yoneda.map v)) hSepV hFinV
        exact ⟨V, v, hV, hv, hx, Z, q, iso, hq, hcomm⟩
      exact FiniteInertiaOfSeparated.finite_scheme_of_etale_local_finite_scheme
        hAlgSpace R_V.isomToBase hLocFinScheme
    obtain ⟨Z, q, iso, hqFin, hqComm⟩ := hFinScheme
    -- Step 3: Build a `SpaceRep` for `af` and `bg` with representing space `yoneda.obj Z`.
    let eqι : R_V.isomSpace ⟶ R_V.space := equalizer.ι R_V.toSource R_V.toBase
    let mZ : yoneda.obj Z ⟶ R_V.space := iso.hom ≫ eqι
    have hmZ_mono : Mono mZ := by
      have : Mono eqι := inferInstanceAs (Mono (equalizer.ι R_V.toSource R_V.toBase))
      exact mono_comp iso.hom eqι
    have hmZ_base : mZ ≫ R_V.toBase = yoneda.map q := by
      change (iso.hom ≫ eqι) ≫ R_V.toBase = yoneda.map q
      rw [Category.assoc]
      exact hqComm
    have hmZ_src : mZ ≫ R_V.toSource = yoneda.map q := by
      change iso.hom ≫ eqι ≫ R_V.toSource = yoneda.map q
      have hcond : eqι ≫ R_V.toSource = eqι ≫ R_V.toBase :=
        equalizer.condition R_V.toSource R_V.toBase
      rw [hcond]
      exact hqComm
    let mp₁Trans : (schemeStack P).toSchPseudofunctor ⟶ (schemeStack A.U).toSchPseudofunctor :=
      HodgeAtoms.Stack.ofPresheafHom (yoneda.map p₁)
    let mp₂Trans : (schemeStack P).toSchPseudofunctor ⟶ (schemeStack U_V).toSchPseudofunctor :=
      HodgeAtoms.Stack.ofPresheafHom (yoneda.map p₂)
    let mZTrans : (schemeStack Z).toSchPseudofunctor ⟶
        CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R_V.space :=
      HodgeAtoms.Stack.ofPresheafHom mZ
    have hThinDisc : ∀ {F : SchemePresheaf.{u}} (b : Scheme.{u}ᵒᵖ)
        (x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F).obj ⟨b⟩) (k l : x ⟶ y), k = l := by
      intro F b x y k l
      let x' : ULift.{u + 1} (Discrete (F.obj b)) := x
      let y' : ULift.{u + 1} (Discrete (F.obj b)) := y
      exact Subsingleton.elim (α := x'.down ⟶ y'.down) k l
    have hThinCP : ∀ (b : Scheme.{u}ᵒᵖ)
        (x y : CategoricalPullback (af.app ⟨b⟩).toFunctor (bg.app ⟨b⟩).toFunctor)
        (k l : x ⟶ y), k = l := by
      intro b x y k l
      ext
      · exact hThinDisc b _ _ _ _
      · exact hThinDisc b _ _ _ _
    let F_proj (b : Scheme.{u}ᵒᵖ) :
        CategoricalPullback (aP.app ⟨b⟩).toFunctor (bP.app ⟨b⟩).toFunctor ⥤
          CategoricalPullback (af.app ⟨b⟩).toFunctor (bg.app ⟨b⟩).toFunctor :=
      { obj := fun c =>
          { fst := (mp₁Trans.app ⟨b⟩).toFunctor.obj c.fst
            snd := (mp₂Trans.app ⟨b⟩).toFunctor.obj c.snd
            iso := c.iso }
        map := fun k =>
          { fst := (mp₁Trans.app ⟨b⟩).toFunctor.map k.fst
            snd := (mp₂Trans.app ⟨b⟩).toFunctor.map k.snd
            w := k.w }
        map_id := fun _ => hThinCP b _ _ _ _
        map_comp := fun _ _ => hThinCP b _ _ _ _ }
    let equivZ (b : Scheme.{u}ᵒᵖ) :
        (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj Z)).obj ⟨b⟩ ⥤
          CategoricalPullback (af.app ⟨b⟩).toFunctor (bg.app ⟨b⟩).toFunctor :=
      (mZTrans.app ⟨b⟩).toFunctor ⋙ R_V.equiv b ⋙ F_proj b
    have hEquivZ : ∀ b : Scheme.{u}ᵒᵖ, (equivZ b).IsEquivalence := by
      intro b
      have : (equivZ b).Faithful := ⟨fun {_ _ _ _} _ => hThinDisc b _ _ _ _⟩
      have : (equivZ b).Full := by
        refine ⟨fun {x y} k => ?_⟩
        let z₁ : b.unop ⟶ Z := pt (yoneda.obj Z) x
        let z₂ : b.unop ⟶ Z := pt (yoneda.obj Z) y
        let r₁ : R_V.space.obj b := mZ.app b z₁
        let r₂ : R_V.space.obj b := mZ.app b z₂
        let c₁ := (R_V.equiv b).obj ((mZTrans.app ⟨b⟩).toFunctor.obj x)
        let c₂ := (R_V.equiv b).obj ((mZTrans.app ⟨b⟩).toFunctor.obj y)
        have hc₁_fst : pt (yoneda.obj P) c₁.fst = z₁ ≫ q :=
          congrArg (fun η : yoneda.obj Z ⟶ yoneda.obj P => η.app b z₁) hmZ_src
        have hc₁_snd : pt (yoneda.obj P) c₁.snd = z₁ ≫ q :=
          congrArg (fun η : yoneda.obj Z ⟶ yoneda.obj P => η.app b z₁) hmZ_base
        have hc₂_fst : pt (yoneda.obj P) c₂.fst = z₂ ≫ q :=
          congrArg (fun η : yoneda.obj Z ⟶ yoneda.obj P => η.app b z₂) hmZ_src
        have hc₂_snd : pt (yoneda.obj P) c₂.snd = z₂ ≫ q :=
          congrArg (fun η : yoneda.obj Z ⟶ yoneda.obj P => η.app b z₂) hmZ_base
        have hp1_eq : (z₁ ≫ q) ≫ p₁ = (z₂ ≫ q) ≫ p₁ := by
          have hk := hom_eq (yoneda.obj A.U) k.fst
          change pt (yoneda.obj P) c₁.fst ≫ p₁ = pt (yoneda.obj P) c₂.fst ≫ p₁ at hk
          rwa [hc₁_fst, hc₂_fst] at hk
        have hp2_eq : (z₁ ≫ q) ≫ p₂ = (z₂ ≫ q) ≫ p₂ := by
          have hk := hom_eq (yoneda.obj U_V) k.snd
          change pt (yoneda.obj P) c₁.snd ≫ p₂ = pt (yoneda.obj P) c₂.snd ≫ p₂ at hk
          rwa [hc₁_snd, hc₂_snd] at hk
        have hzq : z₁ ≫ q = z₂ ≫ q := pullback.hom_ext hp1_eq hp2_eq
        let k₁ : c₁.fst ⟶ c₂.fst := homOfEq (yoneda.obj P) (by rw [hc₁_fst, hc₂_fst, hzq])
        let k₂ : c₁.snd ⟶ c₂.snd := homOfEq (yoneda.obj P) (by rw [hc₁_snd, hc₂_snd, hzq])
        have hk₁ : (mp₁Trans.app ⟨b⟩).toFunctor.map k₁ = k.fst := hThinDisc b _ _ _ _
        have hk₂ : (mp₂Trans.app ⟨b⟩).toFunctor.map k₂ = k.snd := hThinDisc b _ _ _ _
        let k_V : c₁ ⟶ c₂ :=
          { fst := k₁
            snd := k₂
            w := by
              change (af.app ⟨b⟩).toFunctor.map ((mp₁Trans.app ⟨b⟩).toFunctor.map k₁) ≫ c₂.iso.hom =
                c₁.iso.hom ≫ (bg.app ⟨b⟩).toFunctor.map ((mp₂Trans.app ⟨b⟩).toFunctor.map k₂)
              rw [hk₁, hk₂]
              exact k.w }
        have : (R_V.equiv b).IsEquivalence := R_V.isEquivalence b
        let hr : (mZTrans.app ⟨b⟩).toFunctor.obj x ⟶ (mZTrans.app ⟨b⟩).toFunctor.obj y :=
          (R_V.equiv b).preimage k_V
        have hr_eq : r₁ = r₂ := hom_eq R_V.space hr
        have hz_eq : z₁ = z₂ := by
          apply Functor.map_injective yoneda
          apply (cancel_mono mZ).1
          apply yonedaEquiv.injective
          simpa [yonedaEquiv_comp, yonedaEquiv, r₁, r₂] using hr_eq
        exact ⟨homOfEq (yoneda.obj Z) hz_eq, hThinCP b _ _ _ _⟩
      have : (equivZ b).EssSurj := by
        refine ⟨fun c => ?_⟩
        let w₁ : b.unop ⟶ A.U := pt (yoneda.obj A.U) c.fst
        let w₂ : b.unop ⟶ U_V := pt (yoneda.obj U_V) c.snd
        have hwb : w₁ ≫ uB = w₂ ≫ vB := by
          have hVeq : Vover.str ((af.app ⟨b⟩).toFunctor.obj c.fst) =
              Vover.str ((bg.app ⟨b⟩).toFunctor.obj c.snd) :=
            hom_eq (yoneda.obj (Spec (CommRingCat.of K)))
              ((Vover.toBase.app ⟨b⟩).toFunctor.map c.iso.hom)
          have h1 : Vover.str ((af.app ⟨b⟩).toFunctor.obj c.fst) = w₁ ≫ uB := by
            change Vover.str ((ℓ.left.app ⟨b⟩).toFunctor.obj
              ((A.map.app ⟨b⟩).toFunctor.obj (mk (F := yoneda.obj A.U) w₁))) = w₁ ≫ uB
            rw [ℓ.str_app]
            exact h_str_map A.map w₁
          have h2 : Vover.str ((bg.app ⟨b⟩).toFunctor.obj c.snd) = w₂ ≫ vB := by
            change Vover.str ((p_V.app ⟨b⟩).toFunctor.obj (mk (F := yoneda.obj U_V) w₂)) = w₂ ≫ vB
            exact h_str_map p_V w₂
          rw [← h1, ← h2]
          exact hVeq
        let w : b.unop ⟶ P := pullback.lift w₁ w₂ hwb
        have hw₁ : w ≫ p₁ = w₁ := pullback.lift_fst _ _ _
        have hw₂ : w ≫ p₂ = w₂ := pullback.lift_snd _ _ _
        let e₁_disc : (mp₁Trans.app ⟨b⟩).toFunctor.obj (mk (F := yoneda.obj P) w) ≅ c.fst :=
          { hom := homOfEq (yoneda.obj A.U) hw₁
            inv := homOfEq (yoneda.obj A.U) hw₁.symm
            hom_inv_id := hThinDisc b _ _ _ _
            inv_hom_id := hThinDisc b _ _ _ _ }
        let e₂_disc : (mp₂Trans.app ⟨b⟩).toFunctor.obj (mk (F := yoneda.obj P) w) ≅ c.snd :=
          { hom := homOfEq (yoneda.obj U_V) hw₂
            inv := homOfEq (yoneda.obj U_V) hw₂.symm
            hom_inv_id := hThinDisc b _ _ _ _
            inv_hom_id := hThinDisc b _ _ _ _ }
        let c_V : CategoricalPullback (aP.app ⟨b⟩).toFunctor (bP.app ⟨b⟩).toFunctor :=
          { fst := mk (F := yoneda.obj P) w
            snd := mk (F := yoneda.obj P) w
            iso := (af.app ⟨b⟩).toFunctor.mapIso e₁_disc ≪≫ c.iso ≪≫
              ((bg.app ⟨b⟩).toFunctor.mapIso e₂_disc).symm }
        have : (R_V.equiv b).IsEquivalence := R_V.isEquivalence b
        let x_V := (R_V.equiv b).objPreimage c_V
        let e_V : (R_V.equiv b).obj x_V ≅ c_V := (R_V.equiv b).objObjPreimageIso c_V
        let r : R_V.space.obj b := pt R_V.space x_V
        have hr_src : R_V.toSource.app b r = w := hom_eq (yoneda.obj P) e_V.hom.fst
        have hr_base : R_V.toBase.app b r = w := hom_eq (yoneda.obj P) e_V.hom.snd
        let r_hom : yoneda.obj b.unop ⟶ R_V.space := yonedaEquiv.symm r
        have hr_eq : r_hom ≫ R_V.toSource = r_hom ≫ R_V.toBase := by
          ext c' h'
          change R_V.toSource.app c' (R_V.space.map h'.op r) =
            R_V.toBase.app c' (R_V.space.map h'.op r)
          rw [NatTrans.naturality_apply R_V.toSource h'.op r,
            NatTrans.naturality_apply R_V.toBase h'.op r, hr_src, hr_base]
        let eqLift : yoneda.obj b.unop ⟶ R_V.isomSpace := equalizer.lift r_hom hr_eq
        let z_hom : yoneda.obj b.unop ⟶ yoneda.obj Z := eqLift ≫ iso.inv
        let z : b.unop ⟶ Z := yoneda.preimage z_hom
        have hmz : mZ.app b z = r := by
          have hcomp : yoneda.map z ≫ mZ = r_hom := by
            change yoneda.map (yoneda.preimage z_hom) ≫ iso.hom ≫ eqι = r_hom
            rw [yoneda.map_preimage]
            change (eqLift ≫ iso.inv) ≫ iso.hom ≫ eqι = r_hom
            rw [Category.assoc, Iso.inv_hom_id_assoc]
            exact equalizer.lift_ι r_hom hr_eq
          have h := congrArg yonedaEquiv hcomp
          simpa [r_hom, yonedaEquiv_comp, yonedaEquiv] using h
        let e_x : (mZTrans.app ⟨b⟩).toFunctor.obj (mk (F := yoneda.obj Z) z) ≅ x_V :=
          { hom := homOfEq R_V.space hmz
            inv := homOfEq R_V.space hmz.symm
            hom_inv_id := hThinDisc b _ _ _ _
            inv_hom_id := hThinDisc b _ _ _ _ }
        let e_proj : (F_proj b).obj c_V ≅ c :=
          CategoricalPullback.mkIso e₁_disc e₂_disc (by
            change (af.app ⟨b⟩).toFunctor.map e₁_disc.hom ≫ c.iso.hom =
              ((af.app ⟨b⟩).toFunctor.map e₁_disc.hom ≫ c.iso.hom ≫
                (bg.app ⟨b⟩).toFunctor.map e₂_disc.inv) ≫ (bg.app ⟨b⟩).toFunctor.map e₂_disc.hom
            rw [Category.assoc, Category.assoc, ← CategoryTheory.Functor.map_comp, e₂_disc.inv_hom_id,
              CategoryTheory.Functor.map_id, Category.comp_id])
        exact ⟨mk (F := yoneda.obj Z) z, ⟨(F_proj b).mapIso ((R_V.equiv b).mapIso e_x ≪≫ e_V) ≪≫ e_proj⟩⟩
      exact { }
    let R_Z : SpaceRep af bg :=
      { space := yoneda.obj Z
        isAlgebraicSpace := IsAlgebraicSpace.yoneda_obj Z
        equiv := equivZ
        isEquivalence := hEquivZ
        naturality := fun {b b'} u => by
          have hProjNat : TauCeti.Stack.twoFiberProduct.map.{u + 1, u} aP bP u ⋙ F_proj b' ≅
              F_proj b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} af bg u := by
            refine NatIso.ofComponents (fun c => ?_) (fun _ => hThinCP b' _ _ _ _)
            let eqFst : (mp₁Trans.app ⟨b'⟩).toFunctor.obj
                  (((schemeStack P).toSchPseudofunctor.map u.toLoc).toFunctor.obj c.fst) ≅
                ((schemeStack A.U).toSchPseudofunctor.map u.toLoc).toFunctor.obj
                  ((mp₁Trans.app ⟨b⟩).toFunctor.obj c.fst) :=
              { hom := homOfEq (yoneda.obj A.U) (by
                  change (u.unop ≫ pt (yoneda.obj P) c.fst) ≫ p₁ =
                    u.unop ≫ (pt (yoneda.obj P) c.fst ≫ p₁)
                  exact Category.assoc _ _ _)
                inv := homOfEq (yoneda.obj A.U) (by
                  change u.unop ≫ (pt (yoneda.obj P) c.fst ≫ p₁) =
                    (u.unop ≫ pt (yoneda.obj P) c.fst) ≫ p₁
                  exact (Category.assoc _ _ _).symm)
                hom_inv_id := hThinDisc b' _ _ _ _
                inv_hom_id := hThinDisc b' _ _ _ _ }
            let eqSnd : (mp₂Trans.app ⟨b'⟩).toFunctor.obj
                  (((schemeStack P).toSchPseudofunctor.map u.toLoc).toFunctor.obj c.snd) ≅
                ((schemeStack U_V).toSchPseudofunctor.map u.toLoc).toFunctor.obj
                  ((mp₂Trans.app ⟨b⟩).toFunctor.obj c.snd) :=
              { hom := homOfEq (yoneda.obj U_V) (by
                  change (u.unop ≫ pt (yoneda.obj P) c.snd) ≫ p₂ =
                    u.unop ≫ (pt (yoneda.obj P) c.snd ≫ p₂)
                  exact Category.assoc _ _ _)
                inv := homOfEq (yoneda.obj U_V) (by
                  change u.unop ≫ (pt (yoneda.obj P) c.snd ≫ p₂) =
                    (u.unop ≫ pt (yoneda.obj P) c.snd) ≫ p₂
                  exact (Category.assoc _ _ _).symm)
                hom_inv_id := hThinDisc b' _ _ _ _
                inv_hom_id := hThinDisc b' _ _ _ _ }
            refine CategoricalPullback.mkIso eqFst eqSnd ?_
            have hL : ((F_proj b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} af bg u).obj c).iso.hom =
                (af.naturality u.toLoc).hom.toNatTrans.app ((mp₁Trans.app ⟨b⟩).toFunctor.obj c.fst) ≫
                  (Vover.X.toSchPseudofunctor.map u.toLoc).toFunctor.map c.iso.hom ≫
                    (bg.naturality u.toLoc).inv.toNatTrans.app ((mp₂Trans.app ⟨b⟩).toFunctor.obj c.snd) :=
              twoFibreProduct_map_obj_iso_hom.{u, u + 1} af bg u ((F_proj b).obj c)
            have hR : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} aP bP u ⋙ F_proj b').obj c).iso.hom =
                (aP.naturality u.toLoc).hom.toNatTrans.app c.fst ≫
                  (Vover.X.toSchPseudofunctor.map u.toLoc).toFunctor.map c.iso.hom ≫
                    (bP.naturality u.toLoc).inv.toNatTrans.app c.snd :=
              twoFibreProduct_map_obj_iso_hom.{u, u + 1} aP bP u c
            have hCompNatHom : ∀ {F G H : SchPseudofunctor.{u}}
                (m : F.StrongTrans G) (g : G.StrongTrans H)
                {d d' : Scheme.{u}ᵒᵖ} (v : d ⟶ d') (x : F.obj ⟨d⟩)
                (e : (m.app ⟨d'⟩).toFunctor.obj ((F.map v.toLoc).toFunctor.obj x) ⟶
                  (G.map v.toLoc).toFunctor.obj ((m.app ⟨d⟩).toFunctor.obj x)),
                (m.naturality v.toLoc).hom.toNatTrans.app x = e →
                ((m.vcomp g).naturality v.toLoc).hom.toNatTrans.app x =
                  (g.app ⟨d'⟩).toFunctor.map e ≫
                    (g.naturality v.toLoc).hom.toNatTrans.app ((m.app ⟨d⟩).toFunctor.obj x) := by
              intro F G H m g d d' v x e he
              rw [← he]
              exact Pseudofunctor.StrongTrans.comp_naturality_hom_app m g v.toLoc x
            have haP_nat := hCompNatHom mp₁Trans af u c.fst eqFst.hom (hThinDisc b' _ _ _ _)
            have hCompNatInv : ∀ {F G H : SchPseudofunctor.{u}}
                (m : F.StrongTrans G) (g : G.StrongTrans H)
                {d d' : Scheme.{u}ᵒᵖ} (v : d ⟶ d') (x : F.obj ⟨d⟩)
                (e : (m.app ⟨d'⟩).toFunctor.obj ((F.map v.toLoc).toFunctor.obj x) ⟶
                  (G.map v.toLoc).toFunctor.obj ((m.app ⟨d⟩).toFunctor.obj x)),
                (m.naturality v.toLoc).hom.toNatTrans.app x = e →
                ((m.vcomp g).naturality v.toLoc).inv.toNatTrans.app x ≫
                    (g.app ⟨d'⟩).toFunctor.map e =
                  (g.naturality v.toLoc).inv.toNatTrans.app ((m.app ⟨d⟩).toFunctor.obj x) := by
              intro F G H m g d d' v x e he
              have hb_hom : ((m.vcomp g).naturality v.toLoc).hom.toNatTrans.app x =
                  (g.app ⟨d'⟩).toFunctor.map e ≫
                    (g.naturality v.toLoc).hom.toNatTrans.app ((m.app ⟨d⟩).toFunctor.obj x) := by
                rw [← he]
                exact Pseudofunctor.StrongTrans.comp_naturality_hom_app m g v.toLoc x
              have h_inv_hom : ((m.vcomp g).naturality v.toLoc).inv.toNatTrans.app x ≫
                  ((m.vcomp g).naturality v.toLoc).hom.toNatTrans.app x = 𝟙 _ :=
                (Cat.Hom.toNatIso ((m.vcomp g).naturality v.toLoc)).inv_hom_id_app x
              have h_g_inv_hom :
                  (g.naturality v.toLoc).inv.toNatTrans.app ((m.app ⟨d⟩).toFunctor.obj x) ≫
                    (g.naturality v.toLoc).hom.toNatTrans.app ((m.app ⟨d⟩).toFunctor.obj x) = 𝟙 _ :=
                (Cat.Hom.toNatIso (g.naturality v.toLoc)).inv_hom_id_app _
              have : Mono ((g.naturality v.toLoc).hom.toNatTrans.app
                  ((m.app ⟨d⟩).toFunctor.obj x)) :=
                inferInstanceAs (Mono ((Cat.Hom.toNatIso (g.naturality v.toLoc)).hom.app _))
              apply (cancel_mono ((g.naturality v.toLoc).hom.toNatTrans.app
                ((m.app ⟨d⟩).toFunctor.obj x))).1
              exact (Category.assoc _ _ _).trans
                ((congrArg (_ ≫ ·) hb_hom.symm).trans (h_inv_hom.trans h_g_inv_hom.symm))
            have hbP_nat := hCompNatInv mp₂Trans bg u c.snd eqSnd.hom (hThinDisc b' _ _ _ _)
            let f0 := (af.app ⟨b'⟩).toFunctor.map eqFst.hom
            let f1 := (af.naturality u.toLoc).hom.toNatTrans.app
              ((mp₁Trans.app ⟨b⟩).toFunctor.obj c.fst)
            let fM : (Vover.X.toSchPseudofunctor.map u.toLoc).toFunctor.obj
                ((af.app ⟨b⟩).toFunctor.obj ((mp₁Trans.app ⟨b⟩).toFunctor.obj c.fst)) ⟶
              (Vover.X.toSchPseudofunctor.map u.toLoc).toFunctor.obj
                ((bg.app ⟨b⟩).toFunctor.obj ((mp₂Trans.app ⟨b⟩).toFunctor.obj c.snd)) :=
              (Vover.X.toSchPseudofunctor.map u.toLoc).toFunctor.map c.iso.hom
            let f2 := (bg.naturality u.toLoc).inv.toNatTrans.app
              ((mp₂Trans.app ⟨b⟩).toFunctor.obj c.snd)
            let f2' := (bP.naturality u.toLoc).inv.toNatTrans.app c.snd
            let f3 := (bg.app ⟨b'⟩).toFunctor.map eqSnd.hom
            have hStep1 : f0 ≫ ((F_proj b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} af bg u).obj c).iso.hom =
                (aP.naturality u.toLoc).hom.toNatTrans.app c.fst ≫ (fM ≫ f2) :=
              (congrArg (f0 ≫ ·) hL).trans
                ((Category.assoc f0 f1 (fM ≫ f2)).symm.trans
                  (congrArg (· ≫ (fM ≫ f2)) haP_nat.symm))
            have hStep2 : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} aP bP u ⋙ F_proj b').obj c).iso.hom ≫ f3 =
                (aP.naturality u.toLoc).hom.toNatTrans.app c.fst ≫ (fM ≫ f2) :=
              (congrArg (· ≫ f3) hR).trans
                ((Category.assoc ((aP.naturality u.toLoc).hom.toNatTrans.app c.fst)
                    (fM ≫ f2') f3).trans
                  ((congrArg (((aP.naturality u.toLoc).hom.toNatTrans.app c.fst) ≫ ·)
                      (Category.assoc fM f2' f3)).trans
                    (congrArg (fun t => (aP.naturality u.toLoc).hom.toNatTrans.app c.fst ≫ (fM ≫ t))
                      hbP_nat)))
            exact hStep1.trans hStep2.symm
          have hMZNat : ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj Z)).map u.toLoc).toFunctor ⋙
                (mZTrans.app ⟨b'⟩).toFunctor ≅
              (mZTrans.app ⟨b⟩).toFunctor ⋙
                ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R_V.space).map u.toLoc).toFunctor :=
            Cat.Hom.toNatIso (mZTrans.naturality u.toLoc)
          exact (Functor.associator _ _ _).symm ≪≫
            Functor.isoWhiskerRight hMZNat _ ≪≫
            Functor.associator _ _ _ ≪≫
            Functor.isoWhiskerLeft _ ((Functor.associator _ _ _).symm ≪≫
              Functor.isoWhiskerRight (R_V.naturality u) _ ≪≫
              Functor.associator _ _ _ ≪≫
              Functor.isoWhiskerLeft _ hProjNat ≪≫
              (Functor.associator _ _ _).symm) ≪≫
            (Functor.associator _ _ _).symm }
    -- Step 4: Smooth surjective atlas from `Z` to `Z ×_V h_{U_V}` and its map to `U_V`.
    have hIdSm : IsRepresentableWith (HoldsViaSome @Smooth)
        (𝟙 (schemeStack U_V).toSchPseudofunctor) :=
      stackIdentity_isRepresentableWithSmooth (schemeStack U_V)
    have hIdSurj : IsRepresentableWith (HoldsViaSome @Surjective)
        (𝟙 (schemeStack U_V).toSchPseudofunctor) := by
      refine IsRepresentableWith.of_fiberwiseEquiv (𝟙 (schemeStack U_V))
        (StackInGroupoids.Hom.isFiberwiseEquiv_id (schemeStack U_V)) _ ?_
      intro T
      refine ⟨⟨T, 𝟙 (yoneda.obj T), EtaleAtlas.of_isIso _⟩, ?_⟩
      have hid : yoneda.preimage (𝟙 (yoneda.obj T) ≫ 𝟙 (yoneda.obj T)) = 𝟙 T := by simp
      rw [hid]
      exact inferInstanceAs (Surjective (𝟙 T))
    obtain ⟨c, -, e₂, -, hcSm, hcSurj⟩ :=
      twoFibreProduct_atlasComparison_smoothSurj ℓ.left p_V A.map
        (𝟙 (schemeStack U_V).toSchPseudofunctor)
        A.isSmooth A.isSurjective hIdSm hIdSurj R_Z
    let A_Z : SmoothAtlas (twoFibreProductStack ℓ.left p_V).toSchPseudofunctor :=
      { U := Z
        map := c
        isSmooth := hcSm
        isSurjective := hcSurj }
    have hStrZ : (⟨twoFibreProductStack ℓ.left p_V,
          TauCeti.Stack.twoFiberProduct.snd ℓ.left p_V⟩ : StackOver U_V).atlasStr A_Z =
        q ≫ p₂ := by
      let x₀ : (schemeStack Z).toSchPseudofunctor.obj (.mk (op Z)) :=
        mk (F := yoneda.obj Z) (𝟙 Z)
      have h1 : (⟨twoFibreProductStack ℓ.left p_V,
            TauCeti.Stack.twoFiberProduct.snd ℓ.left p_V⟩ : StackOver U_V).atlasStr A_Z =
          pt (yoneda.obj U_V)
            (((c ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ℓ.left p_V).app
              (.mk (op Z))).toFunctor.obj x₀) := rfl
      have h2 : pt (yoneda.obj U_V)
            (((c ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ℓ.left p_V).app
              (.mk (op Z))).toFunctor.obj x₀) =
          pt (yoneda.obj U_V)
            (((R_Z.bicategoricalEquivalence.hom ≫
              (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} af bg ≫
                𝟙 (schemeStack U_V).toSchPseudofunctor)).app (.mk (op Z))).toFunctor.obj x₀) :=
        hom_eq (yoneda.obj U_V)
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e₂ (.mk (op Z)))).hom.app x₀)
      have h3 : pt (yoneda.obj U_V)
            (((R_Z.bicategoricalEquivalence.hom ≫
              (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} af bg ≫
                𝟙 (schemeStack U_V).toSchPseudofunctor)).app (.mk (op Z))).toFunctor.obj x₀) =
          q ≫ p₂ := by
        change R_V.toBase.app (op Z) (mZ.app (op Z) (𝟙 Z)) ≫ p₂ = q ≫ p₂
        have h := congrArg (fun η : yoneda.obj Z ⟶ yoneda.obj P => η.app (op Z) (𝟙 Z)) hmZ_base
        change R_V.toBase.app (op Z) (mZ.app (op Z) (𝟙 Z)) = 𝟙 Z ≫ q at h
        rw [h, Category.id_comp]
      rw [h1, h2, h3]
    have : IsFinite q := hqFin
    exact ⟨A_Z, by rw [hStrZ]; infer_instance, by rw [hStrZ]; infer_instance⟩

/-- The 2-fibre product stack `Z x_V U_V` is Deligne-Mumford, separated and of
finite type over `U_V`, when `Z` and `V` are separated finite-type
Deligne-Mumford stacks over a field. -/
private theorem fibre_product_stack_properties
    {K : Type u} [Field K]
    {Zover Vover : StackOver (Spec (CommRingCat.of K))}
    (hZover : IsDeligneMumford Zover.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Zover ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Zover)
    (hVover : IsDeligneMumford Vover.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Vover ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Vover)
    (ℓ : StackOver.Hom Zover Vover)
    {U_V : Scheme.{u}} (p_V : StackInGroupoids.Hom (schemeStack U_V) Vover.X) :
    IsDeligneMumford (twoFibreProductStack ℓ.left p_V) ∧
      dmFiniteTypeProperStacks.IsSeparatedStack
        ⟨twoFibreProductStack ℓ.left p_V, TauCeti.Stack.twoFiberProduct.snd ℓ.left p_V⟩ ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack
        ⟨twoFibreProductStack ℓ.left p_V, TauCeti.Stack.twoFiberProduct.snd ℓ.left p_V⟩ := by
  have hPdm : IsDeligneMumford (twoFibreProductStack ℓ.left p_V) :=
    dmStackFibreProduct_isDeligneMumford _ _ hZover.1 hVover.1 (schemeStack_isDeligneMumford U_V)
  exact ⟨hPdm,
    fibre_product_stack_isSeparated hZover hVover ℓ p_V hPdm,
    fibre_product_stack_isFiniteType hZover hVover ℓ p_V hPdm⟩

/-- Compatibility of the two projections of a point of the fibre product: after
composing its first projection with the lift to `V`, the result is the image under
`p_V` of its second projection. -/
private theorem fibre_height_ge_transfer_aux
    {Zstack Vstack : StackInGroupoids.{u}}
    {ℓ : StackInGroupoids.Hom Zstack Vstack}
    {U_V As : Scheme.{u}}
    (p_V : StackInGroupoids.Hom (schemeStack U_V) Vstack)
    (ψ : As ⟶ U_V)
    (qA : StackInGroupoids.Hom (schemeStack As) (twoFibreProductStack ℓ p_V))
    (_hqAsnd : Nonempty (qA ≫ TauCeti.Stack.twoFiberProduct.snd ℓ p_V ≅ schemeStackMap ψ))
    (a : As) :
    ∀ a' : As, ψ a' = ψ a →
      stackPointsMap ℓ
        (stackPointsMap (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ℓ p_V)
          (StackPoints.ofScheme qA a')) = StackPoints.ofScheme p_V (ψ a) := by
  -- Abbreviations for the fibre product and its projections.
  let fstP : StackInGroupoids.Hom (twoFibreProductStack ℓ p_V) Zstack :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ℓ p_V
  let sndP : StackInGroupoids.Hom (twoFibreProductStack ℓ p_V) (schemeStack U_V) :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ℓ p_V
  let Pover : StackOver U_V := ⟨twoFibreProductStack ℓ p_V, sndP⟩
  let t : U_V := ψ a
  have hPover : Pover = ⟨twoFibreProductStack ℓ p_V,
      TauCeti.Stack.twoFiberProduct.snd ℓ p_V⟩ := rfl
  -- Scheme points are unchanged by precomposition with the identity chart.
  have hofScheme : ∀ {T : Scheme.{u}} {Y' : StackInGroupoids.{u}}
      (χ : (schemeStack T).Hom Y') (s : T),
      StackPoints.ofScheme χ s =
        stackPointsMap χ
          (StackPoints.ofScheme
            (Pseudofunctor.StrongTrans.id (schemeStack T).toSchPseudofunctor) s) := by
    intro T Y' χ s
    have hκ : IsSpecOfField (Spec (T.residueField s)) :=
      ⟨T.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩
    have hobj : ((schemeStack T).toSchPseudofunctor.map
          (T.fromSpecResidueField s).op.toLoc).toFunctor.obj
          (ULift.up (Discrete.mk (𝟙 T))) =
        ULift.up (Discrete.mk (T.fromSpecResidueField s)) := by
      change ULift.up (Discrete.mk ((T.fromSpecResidueField s) ≫ 𝟙 T)) =
        ULift.up (Discrete.mk (T.fromSpecResidueField s))
      rw [Category.comp_id]
    have hidof : StackPoints.ofScheme
          (Pseudofunctor.StrongTrans.id (schemeStack T).toSchPseudofunctor) s =
        Quot.mk _ ⟨Spec (T.residueField s), hκ,
          ULift.up (Discrete.mk (T.fromSpecResidueField s))⟩ := by
      rw [StackPoints.ofScheme, StackPoints.ofObj]
      show StackPoints.mk ⟨Spec (T.residueField s), hκ,
          ((schemeStack T).toSchPseudofunctor.map
            (T.fromSpecResidueField s).op.toLoc).toFunctor.obj
            (ULift.up (Discrete.mk (𝟙 T)))⟩ =
        StackPoints.mk ⟨Spec (T.residueField s), hκ,
          ULift.up (Discrete.mk (T.fromSpecResidueField s))⟩
      rw [hobj]
    have iso1 : (Y'.toSchPseudofunctor.map (𝟙 (Spec (T.residueField s))).op.toLoc).toFunctor.obj
          ((Y'.toSchPseudofunctor.map (T.fromSpecResidueField s).op.toLoc).toFunctor.obj
            ((χ.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))))) ≅
        (Y'.toSchPseudofunctor.map (T.fromSpecResidueField s).op.toLoc).toFunctor.obj
          ((χ.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))) :=
      (Cat.Hom.toNatIso (Y'.toSchPseudofunctor.mapId ⟨op (Spec (T.residueField s))⟩)).app _
    have iso2 : (Y'.toSchPseudofunctor.map (T.fromSpecResidueField s).op.toLoc).toFunctor.obj
          ((χ.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))) ≅
        (χ.app ⟨op (Spec (T.residueField s))⟩).toFunctor.obj
          (((schemeStack T).toSchPseudofunctor.map
            (T.fromSpecResidueField s).op.toLoc).toFunctor.obj
            (ULift.up (Discrete.mk (𝟙 T)))) :=
      ((Cat.Hom.toNatIso (χ.naturality (T.fromSpecResidueField s).op.toLoc)).app
        (ULift.up (Discrete.mk (𝟙 T)))).symm
    have iso3 : (χ.app ⟨op (Spec (T.residueField s))⟩).toFunctor.obj
          (((schemeStack T).toSchPseudofunctor.map
            (T.fromSpecResidueField s).op.toLoc).toFunctor.obj
            (ULift.up (Discrete.mk (𝟙 T)))) ≅
        (χ.app ⟨op (Spec (T.residueField s))⟩).toFunctor.obj
          (ULift.up (Discrete.mk (T.fromSpecResidueField s))) :=
      eqToIso (congrArg (χ.app ⟨op (Spec (T.residueField s))⟩).toFunctor.obj hobj)
    have iso4 : (χ.app ⟨op (Spec (T.residueField s))⟩).toFunctor.obj
          (ULift.up (Discrete.mk (T.fromSpecResidueField s))) ≅
        (Y'.toSchPseudofunctor.map (𝟙 (Spec (T.residueField s))).op.toLoc).toFunctor.obj
          ((χ.app ⟨op (Spec (T.residueField s))⟩).toFunctor.obj
            (ULift.up (Discrete.mk (T.fromSpecResidueField s)))) :=
      ((Cat.Hom.toNatIso (Y'.toSchPseudofunctor.mapId ⟨op (Spec (T.residueField s))⟩)).app
        ((χ.app ⟨op (Spec (T.residueField s))⟩).toFunctor.obj
          (ULift.up (Discrete.mk (T.fromSpecResidueField s))))).symm
    have step1 : StackPoints.ofScheme χ s =
        StackPoints.mk ⟨Spec (T.residueField s), hκ,
          (Y'.toSchPseudofunctor.map (T.fromSpecResidueField s).op.toLoc).toFunctor.obj
            ((χ.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))))⟩ := rfl
    have step2 : StackPoints.mk ⟨Spec (T.residueField s), hκ,
          (Y'.toSchPseudofunctor.map (T.fromSpecResidueField s).op.toLoc).toFunctor.obj
            ((χ.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))))⟩ =
        StackPoints.mk ⟨Spec (T.residueField s), hκ,
          (χ.app ⟨op (Spec (T.residueField s))⟩).toFunctor.obj
            (ULift.up (Discrete.mk (T.fromSpecResidueField s)))⟩ :=
      StackPoints.mk_eq_of_pullback_iso hκ hκ hκ (𝟙 _) (𝟙 _) (iso1 ≪≫ iso2 ≪≫ iso3 ≪≫ iso4)
    have step3 : StackPoints.mk ⟨Spec (T.residueField s), hκ,
          (χ.app ⟨op (Spec (T.residueField s))⟩).toFunctor.obj
            (ULift.up (Discrete.mk (T.fromSpecResidueField s)))⟩ =
        stackPointsMap χ (Quot.mk _ ⟨Spec (T.residueField s), hκ,
          ULift.up (Discrete.mk (T.fromSpecResidueField s))⟩) :=
      (stackPointsMap_mk χ _ hκ _).symm
    have step4 : stackPointsMap χ (Quot.mk _ ⟨Spec (T.residueField s), hκ,
          ULift.up (Discrete.mk (T.fromSpecResidueField s))⟩) =
        stackPointsMap χ (StackPoints.ofScheme
          (Pseudofunctor.StrongTrans.id (schemeStack T).toSchPseudofunctor) s) := by
      rw [hidof]
    exact step1.trans (step2.trans (step3.trans step4))
  -- The second projection of the `qA`-image of a point of `As`.
  have hsnd : ∀ a' : As, stackPointsMap sndP (StackPoints.ofScheme qA a') =
      StackPoints.ofScheme (Pseudofunctor.StrongTrans.id (schemeStack U_V).toSchPseudofunctor)
        (ψ a') := by
    intro a'
    obtain ⟨e⟩ := _hqAsnd
    have hpre : StackPoints.ofScheme ((HodgeAtoms.schemeStackMap ψ).vcomp
        (Pseudofunctor.StrongTrans.id (schemeStack U_V).toSchPseudofunctor)) a' =
        StackPoints.ofScheme
          (Pseudofunctor.StrongTrans.id (schemeStack U_V).toSchPseudofunctor) (ψ a') := by
      rw [HodgeAtoms.schemeStackMap_def]
      exact StackPoints.ofScheme_precomp
        (Pseudofunctor.StrongTrans.id (schemeStack U_V).toSchPseudofunctor) ψ a'
    rw [stackPointsMap_ofScheme_comp, hofScheme (qA.vcomp sndP) a', ← hpre,
      hofScheme ((HodgeAtoms.schemeStackMap ψ).vcomp
        (Pseudofunctor.StrongTrans.id (schemeStack U_V).toSchPseudofunctor)) a']
    have hvcompid : (HodgeAtoms.schemeStackMap ψ).vcomp
        (Pseudofunctor.StrongTrans.id (schemeStack U_V).toSchPseudofunctor) =
        HodgeAtoms.schemeStackMap ψ := by
      apply HodgeAtoms.cat_strongTrans_ext
      · intro T
        rfl
      · intro a b u x
        simp only [Pseudofunctor.StrongTrans.vcomp]
        aesop_cat
    rw [hvcompid]
    exact ((congrFun (stackPointsMap_comp_of_iso qA sndP _ (Iso.refl _)) _).symm).trans
      (congrFun (stackPointsMap_comp_of_iso qA sndP _ e) _)
  -- Points of `As` over `t` map under `ℓ ∘ fst` to the point of `V` below `t`.
  have hcomp2 : ∀ a' : As, ψ a' = t →
      stackPointsMap ℓ (stackPointsMap fstP (StackPoints.ofScheme qA a')) =
        StackPoints.ofScheme p_V t := by
    intro a' ha'
    have h1 := congrFun (stackPointsMap_comp_of_iso fstP ℓ
      (Pseudofunctor.StrongTrans.vcomp sndP p_V)
      (TauCeti.Stack.twoFiberProduct.iso ℓ p_V)) (StackPoints.ofScheme qA a')
    have h2 : stackPointsMap p_V (stackPointsMap sndP (StackPoints.ofScheme qA a')) =
        stackPointsMap (Pseudofunctor.StrongTrans.vcomp sndP p_V)
          (StackPoints.ofScheme qA a') :=
      congrFun (stackPointsMap_comp_of_iso sndP p_V
        (Pseudofunctor.StrongTrans.vcomp sndP p_V) (Iso.refl _)) (StackPoints.ofScheme qA a')
    rw [show stackPointsMap ℓ (stackPointsMap fstP (StackPoints.ofScheme qA a')) =
        stackPointsMap (Pseudofunctor.StrongTrans.vcomp sndP p_V)
          (StackPoints.ofScheme qA a') from h1,
      ← h2, hsnd a', ← hofScheme p_V (ψ a'), ha']
  intro a' ha'
  exact hcomp2 a' ha'

/-- A stack fibre of an inverse-image component has a maximal generization of height at
most the pure relative dimension. -/
private theorem stack_fibre_height_ge_transfer_aux
    (K : Type u) [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (f : StackOver.Hom X Y) (hf : IsFlatMorphismDMStacks f.left)
    (n : ℕ) (hn : IsPureRelativeDimensionDMStacks f.left n)
    (k : ℤ) (V : IntegralClosedSubstack Y)
    (hV : V.dimension = WithBot.some (Int.toNat k : ℕ∞)) (hk : 0 ≤ k)
    (Z : IntegralClosedSubstack X) (hZ : IsInverseImageComponent f V Z)
    (liftZV : StackInGroupoids.Hom Z.W.toStack V.W.toStack)
    (hlift : liftZV ≫ (V.W.inclusionOver Y).left =
      (Z.W.inclusionOver X).left ≫ f.left)
    (v : StackPoints V.W.toStack) (z₀ : StackPoints Z.W.toStack)
    (hz₀ : stackPointsMap liftZV z₀ = v) :
    ∃ (z : StackPoints Z.W.toStack)
      (hz : stackPointsMap liftZV z = v),
      (⟨z, hz⟩ : {ξ : StackPoints Z.W.toStack // stackPointsMap liftZV ξ = v}) ⤳
        ⟨z₀, hz₀⟩ ∧
      (∀ z' : {ξ : StackPoints Z.W.toStack // stackPointsMap liftZV ξ = v},
        z' ⤳ ⟨z, hz⟩ → z' = ⟨z, hz⟩) ∧
      @Order.height _ (specializationPreorder _)
        (⟨z, hz⟩ : {ξ : StackPoints Z.W.toStack // stackPointsMap liftZV ξ = v}) ≤
        (n : ℕ∞) := by
  exact stackFibreHeightLePureRelativeDimension K hX hY f hf n hn k V hV hk Z hZ liftZV hlift v z₀ hz₀

/-- The scheme-theoretic fibre of the restricted inverse-image atlas has height at least
`n` at every point maximal in that fibre. -/
private theorem flat_inverse_image_scheme_fibre_height_ge
    (K : Type u) [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (f : StackOver.Hom X Y) (hf : IsFlatMorphismDMStacks f.left)
    (n : ℕ) (hn : IsPureRelativeDimensionDMStacks f.left n)
    (k : ℤ) (V : IntegralClosedSubstack Y)
    (hV : V.dimension = WithBot.some (Int.toNat k : ℕ∞)) (hk : 0 ≤ k)
    (Z : IntegralClosedSubstack X) (hZ : IsInverseImageComponent f V Z)
    (U_V : Scheme.{u}) (p_V : StackInGroupoids.Hom (schemeStack U_V) V.W.toStack)
    (Ws As : Scheme.{u}) (i : As ⟶ Ws) (φ : Ws ⟶ U_V) (ψ : As ⟶ U_V)
    (qA : StackInGroupoids.Hom (schemeStack As)
      (twoFibreProductStack
        (ClosedSubstack.liftOver Z.W V.W f (by
          intro T w
          exact (isContainedInInverseImage_iff f.left V.W Z.W).mp hZ.1 T w.obj w.property)).left
        p_V))
    (_hi : AlgebraicGeometry.IsClosedImmersion i) (_hcomm : i ≫ φ = ψ)
    (_hφpure : TauCeti.AlgebraicGeometry.PureRelativeDimension n φ)
    (_hφLFT : LocallyOfFiniteType φ) (_hψLFT : LocallyOfFiniteType ψ)
    (_hqAE : IsRepresentableWith (HoldsViaSome @Etale) qA)
    (_hqAS : IsRepresentableWith (HoldsViaSome @Surjective) qA)
    (_hqAsnd : Nonempty (qA ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
        (ClosedSubstack.liftOver Z.W V.W f (by
          intro T w
          exact (isContainedInInverseImage_iff f.left V.W Z.W).mp hZ.1 T w.obj
            w.property)).left p_V ≅ schemeStackMap ψ))
    (a : As) (ha : ∀ a' : As, ψ a' = ψ a → a' ⤳ a → a' = a) :
    (n : ℕ∞) ≤ Order.height (ψ.asFiber a) := by
  exact flatInverseImageSchemeFibreHeightGe K hX hY f hf n hn k V hV hk Z hZ U_V p_V Ws As i φ ψ qA
    _hi _hcomm _hφpure _hφLFT _hψLFT _hqAE _hqAS _hqAsnd a ha

/-- Transfer along the etale surjective atlas `qA`: a point `a` of `A` maximal in its
`ψ`-fibre gives a point `z` of `Z`, maximal in its fibre over the point of `V` below
`ψ a`, with the same fibre height. Step of `flat_inverse_image_fibre_height_eq`. -/
@[blueprint "flat_inverse_image_fibre_height_ge_transfer"]
theorem flat_inverse_image_fibre_height_ge_transfer
    (K : Type u) [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (f : StackOver.Hom X Y) (hf : IsFlatMorphismDMStacks f.left)
    (n : ℕ) (hn : IsPureRelativeDimensionDMStacks f.left n)
    (k : ℤ) (V : IntegralClosedSubstack Y)
    (hV : V.dimension = WithBot.some (Int.toNat k : ℕ∞)) (hk : 0 ≤ k)
    (Z : IntegralClosedSubstack X) (hZ : IsInverseImageComponent f V Z)
    (U_V : Scheme.{u}) (p_V : StackInGroupoids.Hom (schemeStack U_V) V.W.toStack)
    (sV : U_V ⟶ Spec (CommRingCat.of K))
    (Ws As : Scheme.{u}) (i : As ⟶ Ws) (φ : Ws ⟶ U_V) (ψ : As ⟶ U_V)
    (qA : StackInGroupoids.Hom (schemeStack As)
      (twoFibreProductStack
        (ClosedSubstack.liftOver Z.W V.W f (by
          intro T w
          exact (isContainedInInverseImage_iff f.left V.W Z.W).mp hZ.1 T w.obj w.property)).left
        p_V))
    (_hi : AlgebraicGeometry.IsClosedImmersion i) (_hcomm : i ≫ φ = ψ)
    (_hφpure : TauCeti.AlgebraicGeometry.PureRelativeDimension n φ)
    (_hφLFT : LocallyOfFiniteType φ) (_hψLFT : LocallyOfFiniteType ψ)
    (_hqAE : IsRepresentableWith (HoldsViaSome @Etale) qA)
    (_hqAS : IsRepresentableWith (HoldsViaSome @Surjective) qA)
    (_hqAsnd : Nonempty (qA ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
        (ClosedSubstack.liftOver Z.W V.W f (by
          intro T w
          exact (isContainedInInverseImage_iff f.left V.W Z.W).mp hZ.1 T w.obj
            w.property)).left
        p_V ≅ schemeStackMap ψ)) :
    ∀ a : As, (∀ a' : As, ψ a' = ψ a → a' ⤳ a → a' = a) →
      ∃ (z : StackPoints Z.W.toStack)
        (hz : stackPointsMap
          (ClosedSubstack.liftOver Z.W V.W f (by
            intro T w
            exact (isContainedInInverseImage_iff f.left V.W Z.W).mp hZ.1 T w.obj
              w.property)).left z = StackPoints.ofScheme p_V (ψ a)),
        (∀ z' : {ξ : StackPoints Z.W.toStack // stackPointsMap
            (ClosedSubstack.liftOver Z.W V.W f (by
              intro T w
              exact (isContainedInInverseImage_iff f.left V.W Z.W).mp hZ.1 T w.obj
                w.property)).left ξ = StackPoints.ofScheme p_V (ψ a)},
          z' ⤳ (⟨z, hz⟩ : {ξ : StackPoints Z.W.toStack // stackPointsMap
              (ClosedSubstack.liftOver Z.W V.W f (by
                intro T w
                exact (isContainedInInverseImage_iff f.left V.W Z.W).mp hZ.1 T w.obj
                  w.property)).left ξ = StackPoints.ofScheme p_V (ψ a)}) →
            z' = ⟨z, hz⟩) ∧
        Order.height (ψ.asFiber a) =
          @Order.height _ (specializationPreorder _)
            (⟨z, hz⟩ : {ξ : StackPoints Z.W.toStack // stackPointsMap
              (ClosedSubstack.liftOver Z.W V.W f (by
                intro T w
                exact (isContainedInInverseImage_iff f.left V.W Z.W).mp hZ.1 T w.obj
                  w.property)).left ξ = StackPoints.ofScheme p_V (ψ a)}) := by
  intro a ha
  let φZV : StackInGroupoids.Hom Z.W.toStack Y.X :=
    (Z.W.inclusionOver X).left.vcomp f.left
  have hφmem : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (w : Z.W.toStack.toSchPseudofunctor.obj T),
      V.W.objects.prop T ((φZV.app T).toFunctor.obj w) :=
    fun T w => isContainedInInverseImage_apply hZ.1 T w.obj w.property
  have hlift : (ClosedSubstack.liftOver Z.W V.W f (by
        intro T w
        exact (isContainedInInverseImage_iff f.left V.W Z.W).mp hZ.1 T w.obj w.property)).left ≫
      (V.W.inclusionOver Y).left = (Z.W.inclusionOver X).left ≫ f.left :=
    V.W.lift_comp_inclusion φZV hφmem
  let liftZV : StackInGroupoids.Hom Z.W.toStack V.W.toStack :=
    (ClosedSubstack.liftOver Z.W V.W f (by
      intro T w
      exact (isContainedInInverseImage_iff f.left V.W Z.W).mp hZ.1 T w.obj w.property)).left
  let fstP : StackInGroupoids.Hom
      (twoFibreProductStack liftZV p_V) Z.W.toStack :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} liftZV p_V
  have hz₀ : stackPointsMap liftZV (stackPointsMap fstP (StackPoints.ofScheme qA a)) =
      StackPoints.ofScheme p_V (ψ a) := by
    exact fibre_height_ge_transfer_aux p_V ψ qA _hqAsnd a a rfl
  obtain ⟨z, hz, _hzgen, hzmax, hstackle⟩ :=
    stack_fibre_height_ge_transfer_aux K hX hY f hf n hn k V hV hk Z hZ
      liftZV hlift (StackPoints.ofScheme p_V (ψ a)) (stackPointsMap fstP
        (StackPoints.ofScheme qA a)) hz₀
  have hstackge := flatInverseImageComponent_fibre_height_ge K hX hY f hf n hn k V hV hk Z hZ
    liftZV hlift (StackPoints.ofScheme p_V (ψ a)) z hz hzmax
  have hstackeq : @Order.height _ (specializationPreorder _)
      (⟨z, hz⟩ : {ξ : StackPoints Z.W.toStack //
        stackPointsMap liftZV ξ = StackPoints.ofScheme p_V (ψ a)}) = (n : ℕ∞) :=
    le_antisymm hstackle hstackge
  have hschemege := flat_inverse_image_scheme_fibre_height_ge K hX hY f hf n hn k V hV hk Z hZ
    U_V p_V Ws As i φ ψ qA _hi _hcomm _hφpure _hφLFT _hψLFT _hqAE _hqAS _hqAsnd a ha
  haveI : AlgebraicGeometry.IsClosedImmersion i := _hi
  haveI : TauCeti.AlgebraicGeometry.PureRelativeDimension n φ := _hφpure
  have hfiber_closed : ∀ t : U_V, AlgebraicGeometry.IsClosedImmersion
      (Stacks.Flatness.fiberHom i φ t) := by
    intro t
    exact Stacks.Cohomology.ClosedImmersionBaseChange.isClosedImmersion_of_isPullback
      (Stacks.Flatness.isPullback_fiberHom i φ t)
  have hfiber_asFiber : ∀ (a : As), Stacks.Flatness.fiberHom i φ ((i ≫ φ) a)
        ((i ≫ φ).asFiber a) = φ.asFiber (i a) := by
    intro a
    apply (φ.fiberι _).isEmbedding.injective
    have h2 := congrArg (fun u : (i ≫ φ).fiber ((i ≫ φ) a) ⟶ Ws =>
      u ((i ≫ φ).asFiber a)) (Stacks.Flatness.fiberHom_fiberι i φ ((i ≫ φ) a))
    simp only [Scheme.Hom.comp_apply, Scheme.Hom.fiberι_asFiber] at h2
    exact h2.trans (Scheme.Hom.fiberι_asFiber φ (i a)).symm
  have hheight_eq : Order.height (ψ.asFiber a) = Order.height (φ.asFiber (i a)) := by
    haveI := hfiber_closed ((i ≫ φ) a)
    have h2 : Order.height ((i ≫ φ).asFiber a) =
        Order.height (Stacks.Flatness.fiberHom i φ ((i ≫ φ) a) ((i ≫ φ).asFiber a)) :=
      (Scheme.Hom.height_apply_eq_height _ _).symm
    rw [← _hcomm]
    exact h2.trans (congrArg Order.height (hfiber_asFiber a))
  have hleW : (Order.height (φ.asFiber (i a)) : WithBot ℕ∞) ≤ (n : WithBot ℕ∞) :=
    (TauCeti.height_le_topologicalKrullDim _).trans
      (RelativeDimensionLE.topologicalKrullDim_fiber_le (f := φ) (φ (i a)))
  have hschemele : Order.height (ψ.asFiber a) ≤ (n : ℕ∞) := by
    rw [hheight_eq]
    exact_mod_cast hleW
  have hschemeeq : Order.height (ψ.asFiber a) = (n : ℕ∞) :=
    le_antisymm hschemele hschemege
  refine ⟨z, hz, hzmax, ?_⟩
  rw [hschemeeq]
  exact hstackeq.symm

end HodgeAtoms.Stack
