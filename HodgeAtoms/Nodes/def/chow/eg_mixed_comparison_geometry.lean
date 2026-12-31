module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.dimension_at_geometric_point
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed
import HodgeAtoms.Nodes.«def».chow.represented_slice_comparison
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp.scheme_flat_pure_dim_comp
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_test_point_arrow_public.projectiveBundlePoint
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice_is_stack
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor_affine
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.cg_hom_comp_iota_map
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.iota_map_comp_cg_hom
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_dm
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_torsor_identification
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_scheme
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.torsorTotalSpace
import HodgeAtoms.Nodes.Concepts.torsor_total_space_cartesian_square
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.space_rep_of_atlas.unique
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.equivalence_invariance.finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.equivalence_invariance.separated
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.representability_for_artin_clauses_transport.api.comp_section
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.product_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.product_separated_dm_stack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_stack_over_dm_ft
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_comparison_pullback_public.cat_strongTrans_nat_comp_app
import HodgeAtoms.Nodes.«def».stack_layer.scheme_action_equivariant_maps
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack_hom_t
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack_hom_t.api
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.rigid_atlas.finite_diagonal.stable_map_slice_finite_isom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.rigid_atlas.finite_diagonal.stable_map_slice_finite_isom.api
import Mathlib.AlgebraicGeometry.Noetherian
import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.SmoothLocalAtSource
import StacksFrontier.AlgebraicGeometry.Descent.FppfLocalOnBase.Smoothness
import StacksFrontier.AlgebraicGeometry.Morphisms.FppfSourceLocality
import StacksFrontier.AlgebraicGeometry.Spaces.Diagonal
import StacksFrontier.CategoryTheory.FiberedInGroupoids.Fibrewise
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct.RightEquiv
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite TauCeti TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

variable {K : Type u} [Field K]

local notation "S" => Spec (CommRingCat.of K)
local notation "Point" => Over.mk (𝟙 S)
local notation "Tgrp" t => TauCeti.SplitTorus.groupScheme K (ULift (Fin t))
local notation "T" t => Grp.X (Tgrp t)
local notation "BT" t => quotientStackOver (T t) Point

/-- Abstract 2-Yoneda uniqueness for strong transformations out of a discrete representable
pseudofunctor `P`, keeping `P` abstract so Lean does not unfold `schemeStack`. -/
private def strongTrans_iso_of_discrete_gen {B : Scheme.{u}} {P Z : SchPseudofunctor.{u}}
    (idB : P.obj ⟨op B⟩)
    (ptObj : ∀ (U : Scheme.{u}ᵒᵖ), P.obj ⟨U⟩ → (U.unop ⟶ B))
    (hmap : ∀ (U : Scheme.{u}ᵒᵖ) (a : P.obj ⟨U⟩),
      (P.map (ptObj U a).op.toLoc).toFunctor.obj idB = a)
    (hcomp : ∀ {U V : Scheme.{u}ᵒᵖ} (u : (⟨U⟩ : LocallyDiscrete Scheme.{u}ᵒᵖ) ⟶ ⟨V⟩) (a : P.obj ⟨U⟩),
      (ptObj U a).op.toLoc ≫ u = (ptObj V ((P.map u).toFunctor.obj a)).op.toLoc)
    (heq : ∀ (U : Scheme.{u}ᵒᵖ) {a b : P.obj ⟨U⟩}, (a ⟶ b) → a = b)
    (hsub : ∀ (U : Scheme.{u}ᵒᵖ) (a b : P.obj ⟨U⟩), Subsingleton (a ⟶ b))
    (f g : P ⟶ Z)
    (α : (f.app ⟨op B⟩).toFunctor.obj idB ≅ (g.app ⟨op B⟩).toFunctor.obj idB) :
    f ≅ g := by
  let compIso (U : Scheme.{u}ᵒᵖ) (a : P.obj ⟨U⟩) :
      (f.app ⟨U⟩).toFunctor.obj a ≅ (g.app ⟨U⟩).toFunctor.obj a :=
    (f.app ⟨U⟩).toFunctor.mapIso (eqToIso (hmap U a).symm) ≪≫
      ((Cat.Hom.toNatIso (f.naturality (ptObj U a).op.toLoc)).app idB) ≪≫
      (Z.map (ptObj U a).op.toLoc).toFunctor.mapIso α ≪≫
      ((Cat.Hom.toNatIso (g.naturality (ptObj U a).op.toLoc)).app idB).symm ≪≫
      (g.app ⟨U⟩).toFunctor.mapIso (eqToIso (hmap U a))
  let appNatIso (U : LocallyDiscrete Scheme.{u}ᵒᵖ) :
      (f.app U).toFunctor ≅ (g.app U).toFunctor :=
    NatIso.ofComponents (fun a => compIso U.as a) (by
      intro a b k
      have hab : a = b := heq U.as k
      subst hab
      have hk : k = 𝟙 a := (hsub U.as a a).elim _ _
      subst hk
      simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id])
  have hnat : ∀ {U V : LocallyDiscrete Scheme.{u}ᵒᵖ} (u : U ⟶ V),
      P.map u ◁ (Cat.Hom.isoMk (appNatIso V)).hom ≫ (g.naturality u).hom =
        (f.naturality u).hom ≫ (Cat.Hom.isoMk (appNatIso U)).hom ▷ Z.map u := by
    intro ⟨U⟩ ⟨V⟩ u
    apply Cat.Hom₂.ext
    ext a
    let x := (ptObj U a).op.toLoc
    let a' := (P.map u).toFunctor.obj a
    let y := (ptObj V a').op.toLoc
    have hxy : x ≫ u = y := hcomp u a
    have hstep_gen : ∀ (k : (⟨op B⟩ : LocallyDiscrete Scheme.{u}ᵒᵖ) ⟶ ⟨V⟩)
        (hk : k = x ≫ u) (hmk : (P.map k).toFunctor.obj idB = a'),
        (f.app ⟨V⟩).toFunctor.map (eqToIso hmk.symm).hom ≫
          (f.naturality k).hom.toNatTrans.app idB ≫
          (Z.map k).toFunctor.map α.hom ≫
          (g.naturality k).inv.toNatTrans.app idB ≫
          (g.app ⟨V⟩).toFunctor.map (eqToIso hmk).hom ≫
          (g.naturality u).hom.toNatTrans.app a =
        (f.naturality u).hom.toNatTrans.app a ≫
          (Z.map u).toFunctor.map (compIso U a).hom := by
      intro k hk hmk
      subst hk
      have hEqP :
          (eqToIso hmk.symm).hom ≫ (P.mapComp x u).hom.toNatTrans.app idB =
          (P.map u).toFunctor.map (eqToIso (hmap U a).symm).hom :=
        (hsub V _ _).elim _ _
      have hEqP' :
          (P.mapComp x u).inv.toNatTrans.app idB ≫ (eqToIso hmk).hom =
          (P.map u).toFunctor.map (eqToIso (hmap U a)).hom :=
        (hsub V _ _).elim _ _
      have hf_step :
          (f.app ⟨V⟩).toFunctor.map (eqToIso hmk.symm).hom ≫
            (f.naturality (x ≫ u)).hom.toNatTrans.app idB ≫
            (Z.mapComp x u).hom.toNatTrans.app ((f.app ⟨op B⟩).toFunctor.obj idB) =
          (f.naturality u).hom.toNatTrans.app a ≫
            (Z.map u).toFunctor.map ((f.app ⟨U⟩).toFunctor.map (eqToIso (hmap U a).symm).hom) ≫
            (Z.map u).toFunctor.map ((f.naturality x).hom.toNatTrans.app idB) := by
        rw [cat_strongTrans_nat_comp_app f x u idB, ← Category.assoc, ← Category.assoc,
          ← CategoryTheory.Functor.map_comp, hEqP]
        have hfnat := (f.naturality u).hom.toNatTrans.naturality (eqToIso (hmap U a).symm).hom
        erw [hfnat, Category.assoc]
        rfl
      have hg_inv_step :
          (Z.mapComp x u).inv.toNatTrans.app ((g.app ⟨op B⟩).toFunctor.obj idB) ≫
            (g.naturality (x ≫ u)).inv.toNatTrans.app idB ≫
            (g.app ⟨V⟩).toFunctor.map (eqToIso hmk).hom ≫
            (g.naturality u).hom.toNatTrans.app a =
          (Z.map u).toFunctor.map ((g.naturality x).inv.toNatTrans.app idB) ≫
            (Z.map u).toFunctor.map ((g.app ⟨U⟩).toFunctor.map (eqToIso (hmap U a)).hom) := by
        have hg_iso :
            ((Cat.Hom.toNatIso (g.naturality (x ≫ u))).app idB) ≪≫
              ((Cat.Hom.toNatIso (Z.mapComp x u)).app ((g.app ⟨op B⟩).toFunctor.obj idB)) =
            (g.app ⟨V⟩).toFunctor.mapIso ((Cat.Hom.toNatIso (P.mapComp x u)).app idB) ≪≫
              ((Cat.Hom.toNatIso (g.naturality u)).app ((P.map x).toFunctor.obj idB)) ≪≫
              (Z.map u).toFunctor.mapIso ((Cat.Hom.toNatIso (g.naturality x)).app idB) := by
          apply Iso.ext
          simpa [Category.assoc] using cat_strongTrans_nat_comp_app g x u idB
        have hg_inv := congrArg Iso.inv hg_iso
        dsimp only [Iso.trans_inv, Functor.mapIso_inv, Cat.Hom.toNatIso] at hg_inv
        rw [← Category.assoc]
        erw [hg_inv]
        simp only [Category.assoc]
        rw [← Category.assoc ((g.app ⟨V⟩).toFunctor.map _),
          ← CategoryTheory.Functor.map_comp]
        erw [hEqP']
        have hgnat := (g.naturality u).hom.toNatTrans.naturality (eqToIso (hmap U a)).hom
        erw [hgnat]
        have hcancel :
            (g.naturality u).inv.toNatTrans.app ((P.map x).toFunctor.obj idB) ≫
              (g.naturality u).hom.toNatTrans.app ((P.map x).toFunctor.obj idB) = 𝟙 _ :=
          ((Cat.Hom.toNatIso (g.naturality u)).app ((P.map x).toFunctor.obj idB)).inv_hom_id
        erw [← Category.assoc ((Cat.Hom.toNatIso (g.naturality u)).inv.app _), hcancel,
          Category.id_comp]
        rfl
      have hZnat := (Z.mapComp x u).hom.toNatTrans.naturality α.hom
      dsimp at hZnat
      have hZcancel :
          (Z.map (x ≫ u)).toFunctor.map α.hom =
            (Z.mapComp x u).hom.toNatTrans.app ((f.app ⟨op B⟩).toFunctor.obj idB) ≫
              (Z.map u).toFunctor.map ((Z.map x).toFunctor.map α.hom) ≫
              (Z.mapComp x u).inv.toNatTrans.app ((g.app ⟨op B⟩).toFunctor.obj idB) := by
        rw [← Category.assoc, ← hZnat, Category.assoc]
        have hc : (Z.mapComp x u).hom.toNatTrans.app ((g.app ⟨op B⟩).toFunctor.obj idB) ≫
            (Z.mapComp x u).inv.toNatTrans.app ((g.app ⟨op B⟩).toFunctor.obj idB) = 𝟙 _ :=
          ((Cat.Hom.toNatIso (Z.mapComp x u)).app ((g.app ⟨op B⟩).toFunctor.obj idB)).hom_inv_id
        rw [hc, Category.comp_id]
      rw [hZcancel]
      calc
        (f.app ⟨V⟩).toFunctor.map (eqToIso hmk.symm).hom ≫
            (f.naturality (x ≫ u)).hom.toNatTrans.app idB ≫
            ((Z.mapComp x u).hom.toNatTrans.app ((f.app ⟨op B⟩).toFunctor.obj idB) ≫
              (Z.map u).toFunctor.map ((Z.map x).toFunctor.map α.hom) ≫
              (Z.mapComp x u).inv.toNatTrans.app ((g.app ⟨op B⟩).toFunctor.obj idB)) ≫
            (g.naturality (x ≫ u)).inv.toNatTrans.app idB ≫
            (g.app ⟨V⟩).toFunctor.map (eqToIso hmk).hom ≫
            (g.naturality u).hom.toNatTrans.app a
        _ = ((f.app ⟨V⟩).toFunctor.map (eqToIso hmk.symm).hom ≫
              (f.naturality (x ≫ u)).hom.toNatTrans.app idB ≫
              (Z.mapComp x u).hom.toNatTrans.app ((f.app ⟨op B⟩).toFunctor.obj idB)) ≫
            (Z.map u).toFunctor.map ((Z.map x).toFunctor.map α.hom) ≫
            ((Z.mapComp x u).inv.toNatTrans.app ((g.app ⟨op B⟩).toFunctor.obj idB) ≫
              (g.naturality (x ≫ u)).inv.toNatTrans.app idB ≫
              (g.app ⟨V⟩).toFunctor.map (eqToIso hmk).hom ≫
              (g.naturality u).hom.toNatTrans.app a) := by
          simp only [Category.assoc]
        _ = ((f.naturality u).hom.toNatTrans.app a ≫
              (Z.map u).toFunctor.map ((f.app ⟨U⟩).toFunctor.map (eqToIso (hmap U a).symm).hom) ≫
              (Z.map u).toFunctor.map ((f.naturality x).hom.toNatTrans.app idB)) ≫
            (Z.map u).toFunctor.map ((Z.map x).toFunctor.map α.hom) ≫
            ((Z.map u).toFunctor.map ((g.naturality x).inv.toNatTrans.app idB) ≫
              (Z.map u).toFunctor.map ((g.app ⟨U⟩).toFunctor.map (eqToIso (hmap U a)).hom)) := by
          rw [hf_step, hg_inv_step]
        _ = _ := by
          simp only [compIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
            CategoryTheory.Functor.map_comp, Category.assoc]
          rfl
    change (compIso V a').hom ≫ (g.naturality u).hom.toNatTrans.app a =
      (f.naturality u).hom.toNatTrans.app a ≫ (Z.map u).toFunctor.map (compIso U a).hom
    have hfin := hstep_gen y hxy.symm (hmap V a')
    dsimp [compIso, Cat.Hom.toNatIso] at hfin ⊢
    simpa only [Category.assoc] using hfin
  exact Pseudofunctor.StrongTrans.isoMk (fun U => Cat.Hom.isoMk (appNatIso U)) (fun u => hnat u)

/-- Two strong transformations from `schemeStack B` into a pseudofunctor `Z` whose values on
`𝟙 B` are isomorphic are isomorphic as strong transformations. -/
private def schemeStack_strongTrans_iso_of_id {B : Scheme.{u}} {Z : SchPseudofunctor.{u}}
    (f g : (schemeStack B).toSchPseudofunctor ⟶ Z)
    (α : (f.app ⟨op B⟩).toFunctor.obj ⟨⟨𝟙 B⟩⟩ ≅ (g.app ⟨op B⟩).toFunctor.obj ⟨⟨𝟙 B⟩⟩) :
    f ≅ g :=
  strongTrans_iso_of_discrete_gen
    (B := B) (P := (schemeStack B).toSchPseudofunctor) (Z := Z)
    (idB := ⟨⟨𝟙 B⟩⟩)
    (ptObj := fun _ a => a.down.as)
    (hmap := fun U a => by
      rcases a with ⟨⟨x⟩⟩
      change (⟨⟨x ≫ 𝟙 B⟩⟩ : ULift.{u + 1} (Discrete (U.unop ⟶ B))) = ⟨⟨x⟩⟩
      rw [Category.comp_id])
    (hcomp := fun {_ _} u a => by
      rcases a with ⟨⟨x⟩⟩
      rfl)
    (heq := fun _ {a b} k => by
      rcases a with ⟨⟨x⟩⟩
      rcases b with ⟨⟨y⟩⟩
      have hxy : x = y := Discrete.eq_of_hom k
      subst hxy
      rfl)
    (hsub := fun _ _ _ => ⟨fun k l => by cases k; cases l; rfl⟩)
    f g α

/-- Opaque existence wrapper for `schemeStack_strongTrans_iso_of_id` so downstream kernels
never unfold `schemeStack_strongTrans_iso_of_id`. -/
private theorem schemeStack_strongTrans_iso_exists {B : Scheme.{u}} {Z : SchPseudofunctor.{u}}
    (f g : (schemeStack B).toSchPseudofunctor ⟶ Z)
    (hα : Nonempty ((f.app ⟨op B⟩).toFunctor.obj ⟨⟨𝟙 B⟩⟩ ≅
      (g.app ⟨op B⟩).toFunctor.obj ⟨⟨𝟙 B⟩⟩)) :
    Nonempty (f ≅ g) :=
  ⟨schemeStack_strongTrans_iso_of_id f g hα.some⟩

/-- The isomorphism produced by `schemeStack_strongTrans_iso_of_id` agrees with `α` at `𝟙 B`. -/
private lemma schemeStack_strongTrans_iso_of_id_app_id {B : Scheme.{u}} {Z : SchPseudofunctor.{u}}
    (f g : (schemeStack B).toSchPseudofunctor ⟶ Z)
    (α : (f.app ⟨op B⟩).toFunctor.obj ⟨⟨𝟙 B⟩⟩ ≅ (g.app ⟨op B⟩).toFunctor.obj ⟨⟨𝟙 B⟩⟩) :
    ((schemeStack_strongTrans_iso_of_id f g α).hom.as.app ⟨op B⟩).toNatTrans.app ⟨⟨𝟙 B⟩⟩ = α.hom := by
  let P := (schemeStack B).toSchPseudofunctor
  let idB : P.obj ⟨op B⟩ := ⟨⟨𝟙 B⟩⟩
  have hmapId : (P.map (𝟙 ⟨op B⟩)).toFunctor.obj idB = idB := by
    change (⟨⟨𝟙 B ≫ 𝟙 B⟩⟩ : ULift.{u + 1} (Discrete (B ⟶ B))) = ⟨⟨𝟙 B⟩⟩
    rw [Category.comp_id]
  have hPeq : (eqToIso hmapId.symm).hom = (P.mapId ⟨op B⟩).inv.toNatTrans.app idB := by
    cases (eqToIso hmapId.symm).hom; cases (P.mapId ⟨op B⟩).inv.toNatTrans.app idB; rfl
  have hfId := congrArg (fun m => m.toNatTrans.app idB) (f.naturality_id ⟨op B⟩)
  have hgId := congrArg (fun m => m.toNatTrans.app idB) (g.naturality_id ⟨op B⟩)
  dsimp [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app] at hfId hgId
  simp only [Category.comp_id] at hfId hgId
  have hf_simp : (f.app ⟨op B⟩).toFunctor.map (eqToIso hmapId.symm).hom ≫
      (f.naturality (𝟙 ⟨op B⟩)).hom.toNatTrans.app idB =
      (Z.mapId ⟨op B⟩).inv.toNatTrans.app ((f.app ⟨op B⟩).toFunctor.obj idB) := by
    have hPinv : (eqToIso hmapId.symm).hom ≫ (P.mapId ⟨op B⟩).hom.toNatTrans.app idB = 𝟙 idB := by
      cases (eqToIso hmapId.symm).hom; cases (P.mapId ⟨op B⟩).hom.toNatTrans.app idB; rfl
    have h1 : ((f.app ⟨op B⟩).toFunctor.map (eqToIso hmapId.symm).hom ≫
        (f.naturality (𝟙 ⟨op B⟩)).hom.toNatTrans.app idB) ≫
        (Z.mapId ⟨op B⟩).hom.toNatTrans.app ((f.app ⟨op B⟩).toFunctor.obj idB) = 𝟙 _ := by
      rw [Category.assoc, hfId, ← CategoryTheory.Functor.map_comp, hPinv,
        CategoryTheory.Functor.map_id]
    have hcan : (Z.mapId ⟨op B⟩).hom.toNatTrans.app ((f.app ⟨op B⟩).toFunctor.obj idB) ≫
        (Z.mapId ⟨op B⟩).inv.toNatTrans.app ((f.app ⟨op B⟩).toFunctor.obj idB) =
        𝟙 ((Z.map (𝟙 ⟨op B⟩)).toFunctor.obj ((f.app ⟨op B⟩).toFunctor.obj idB)) :=
      ((Cat.Hom.toNatIso (Z.mapId ⟨op B⟩)).app ((f.app ⟨op B⟩).toFunctor.obj idB)).hom_inv_id
    calc
      (f.app ⟨op B⟩).toFunctor.map (eqToIso hmapId.symm).hom ≫
          (f.naturality (𝟙 ⟨op B⟩)).hom.toNatTrans.app idB
      _ = ((f.app ⟨op B⟩).toFunctor.map (eqToIso hmapId.symm).hom ≫
            (f.naturality (𝟙 ⟨op B⟩)).hom.toNatTrans.app idB) ≫
            𝟙 ((Z.map (𝟙 ⟨op B⟩)).toFunctor.obj ((f.app ⟨op B⟩).toFunctor.obj idB)) :=
        (Category.comp_id _).symm
      _ = ((f.app ⟨op B⟩).toFunctor.map (eqToIso hmapId.symm).hom ≫
            (f.naturality (𝟙 ⟨op B⟩)).hom.toNatTrans.app idB) ≫
            (Z.mapId ⟨op B⟩).hom.toNatTrans.app ((f.app ⟨op B⟩).toFunctor.obj idB) ≫
            (Z.mapId ⟨op B⟩).inv.toNatTrans.app ((f.app ⟨op B⟩).toFunctor.obj idB) := by
        rw [← hcan]
      _ = 𝟙 ((f.app ⟨op B⟩).toFunctor.obj idB) ≫
            (Z.mapId ⟨op B⟩).inv.toNatTrans.app ((f.app ⟨op B⟩).toFunctor.obj idB) := by
        rw [← Category.assoc, h1]
      _ = (Z.mapId ⟨op B⟩).inv.toNatTrans.app ((f.app ⟨op B⟩).toFunctor.obj idB) :=
        Category.id_comp _
  have hg_simp : (g.naturality (𝟙 ⟨op B⟩)).inv.toNatTrans.app idB ≫
      (g.app ⟨op B⟩).toFunctor.map (eqToIso hmapId).hom =
      (Z.mapId ⟨op B⟩).hom.toNatTrans.app ((g.app ⟨op B⟩).toFunctor.obj idB) := by
    have hP2 : (P.mapId ⟨op B⟩).hom.toNatTrans.app idB = (eqToIso hmapId).hom := by
      cases (P.mapId ⟨op B⟩).hom.toNatTrans.app idB; cases (eqToIso hmapId).hom; rfl
    have h1' : (g.naturality (𝟙 ⟨op B⟩)).hom.toNatTrans.app idB ≫
        (Z.mapId ⟨op B⟩).hom.toNatTrans.app ((g.app ⟨op B⟩).toFunctor.obj idB) =
        (g.app ⟨op B⟩).toFunctor.map (eqToIso hmapId).hom := by
      rw [hgId, hP2]
    have hcan : (g.naturality (𝟙 (⟨op B⟩ : LocallyDiscrete Scheme.{u}ᵒᵖ))).inv.toNatTrans.app idB ≫
        (g.naturality (𝟙 (⟨op B⟩ : LocallyDiscrete Scheme.{u}ᵒᵖ))).hom.toNatTrans.app idB =
        𝟙 ((g.app ⟨op B⟩ ≫ Z.map (𝟙 (⟨op B⟩ : LocallyDiscrete Scheme.{u}ᵒᵖ))).toFunctor.obj idB) :=
      ((Cat.Hom.toNatIso (g.naturality (𝟙 (⟨op B⟩ : LocallyDiscrete Scheme.{u}ᵒᵖ)))).app idB).inv_hom_id
    calc
      (g.naturality (𝟙 ⟨op B⟩)).inv.toNatTrans.app idB ≫
          (g.app ⟨op B⟩).toFunctor.map (eqToIso hmapId).hom
      _ = (g.naturality (𝟙 ⟨op B⟩)).inv.toNatTrans.app idB ≫
            (g.naturality (𝟙 ⟨op B⟩)).hom.toNatTrans.app idB ≫
            (Z.mapId ⟨op B⟩).hom.toNatTrans.app ((g.app ⟨op B⟩).toFunctor.obj idB) := by
        rw [← h1']
      _ = (Z.mapId ⟨op B⟩).hom.toNatTrans.app ((g.app ⟨op B⟩).toFunctor.obj idB) := by
        rw [← Category.assoc, hcan]
        exact Category.id_comp _
  have hZnat : (Z.map (𝟙 ⟨op B⟩)).toFunctor.map α.hom ≫
      (Z.mapId ⟨op B⟩).hom.toNatTrans.app ((g.app ⟨op B⟩).toFunctor.obj idB) =
      (Z.mapId ⟨op B⟩).hom.toNatTrans.app ((f.app ⟨op B⟩).toFunctor.obj idB) ≫ α.hom :=
    (Z.mapId ⟨op B⟩).hom.toNatTrans.naturality α.hom
  have hZcan : (Z.mapId ⟨op B⟩).inv.toNatTrans.app ((f.app ⟨op B⟩).toFunctor.obj idB) ≫
      (Z.mapId ⟨op B⟩).hom.toNatTrans.app ((f.app ⟨op B⟩).toFunctor.obj idB) =
      𝟙 ((f.app ⟨op B⟩).toFunctor.obj idB) :=
    ((Cat.Hom.toNatIso (Z.mapId ⟨op B⟩)).app ((f.app ⟨op B⟩).toFunctor.obj idB)).inv_hom_id
  change (f.app ⟨op B⟩).toFunctor.map (eqToIso hmapId.symm).hom ≫
      (f.naturality (𝟙 ⟨op B⟩)).hom.toNatTrans.app idB ≫
      (Z.map (𝟙 ⟨op B⟩)).toFunctor.map α.hom ≫
      (g.naturality (𝟙 ⟨op B⟩)).inv.toNatTrans.app idB ≫
      (g.app ⟨op B⟩).toFunctor.map (eqToIso hmapId).hom = α.hom
  calc
    (f.app ⟨op B⟩).toFunctor.map (eqToIso hmapId.symm).hom ≫
        (f.naturality (𝟙 ⟨op B⟩)).hom.toNatTrans.app idB ≫
        (Z.map (𝟙 ⟨op B⟩)).toFunctor.map α.hom ≫
        (g.naturality (𝟙 ⟨op B⟩)).inv.toNatTrans.app idB ≫
        (g.app ⟨op B⟩).toFunctor.map (eqToIso hmapId).hom
    _ = ((f.app ⟨op B⟩).toFunctor.map (eqToIso hmapId.symm).hom ≫
          (f.naturality (𝟙 ⟨op B⟩)).hom.toNatTrans.app idB) ≫
          ((Z.map (𝟙 ⟨op B⟩)).toFunctor.map α.hom ≫
          ((g.naturality (𝟙 ⟨op B⟩)).inv.toNatTrans.app idB ≫
            (g.app ⟨op B⟩).toFunctor.map (eqToIso hmapId).hom)) := by
      simp only [Category.assoc]
    _ = (Z.mapId ⟨op B⟩).inv.toNatTrans.app ((f.app ⟨op B⟩).toFunctor.obj idB) ≫
          ((Z.map (𝟙 ⟨op B⟩)).toFunctor.map α.hom ≫
          (Z.mapId ⟨op B⟩).hom.toNatTrans.app ((g.app ⟨op B⟩).toFunctor.obj idB)) := by
      rw [hf_simp, hg_simp]
    _ = ((Z.mapId ⟨op B⟩).inv.toNatTrans.app ((f.app ⟨op B⟩).toFunctor.obj idB) ≫
          (Z.mapId ⟨op B⟩).hom.toNatTrans.app ((f.app ⟨op B⟩).toFunctor.obj idB)) ≫ α.hom := by
      rw [hZnat, ← Category.assoc]
    _ = α.hom := by
      rw [hZcan]
      exact Category.id_comp _

/-- Fppf descent of flatness and pure relative dimension along a single flat, surjective,
locally finitely presented scheme morphism. -/
private theorem flat_and_pureRelativeDimension_of_fppf_pullback {U W W' : Scheme.{u}}
    (u : U ⟶ W) (π : W' ⟶ W) [AlgebraicGeometry.Flat π] [LocallyOfFinitePresentation π] [Surjective π]
    (d : ℕ) [AlgebraicGeometry.Flat (pullback.snd u π)] [LocallyOfFiniteType (pullback.snd u π)]
    [PureRelativeDimension d (pullback.snd u π)] :
    AlgebraicGeometry.Flat u ∧ PureRelativeDimension d u := by
  have hcov : Presieve.singleton π ∈ Scheme.fppfPrecoverage W :=
    π.singleton_mem_fppfPrecoverage
  have hFlat : AlgebraicGeometry.Flat u :=
    MorphismProperty.IsLocalAtTarget.of_forall_pullbackSnd (K := Scheme.fppfPrecoverage) hcov
      (fun h => by cases h; exact inferInstance)
  have hLFT : LocallyOfFiniteType u :=
    MorphismProperty.IsLocalAtTarget.of_forall_pullbackSnd (K := Scheme.fppfPrecoverage) hcov
      (fun h => by cases h; exact inferInstance)
  have hSq := IsPullback.of_hasPullback u π
  have hRelLE : RelativeDimensionLE d u := by
    refine ⟨fun y => ?_⟩
    obtain ⟨y', hy'⟩ := ‹Surjective π›.surj y
    subst hy'
    have : LocallyOfFiniteType (u.fiberToSpecResidueField (π y')) :=
      inferInstanceAs (LocallyOfFiniteType (pullback.snd u (W.fromSpecResidueField (π y'))))
    let := (π.residueFieldMap y').hom.toAlgebra
    have hpb := isPullback_fiberToSpecResidueField_of_isPullback hSq y'
    have hdim_eq :
        topologicalKrullDim (pullback (u.fiberToSpecResidueField (π y'))
          (Spec.map (CommRingCat.ofHom (algebraMap (W.residueField (π y')) (W'.residueField y')))) :
            Scheme.{u}) =
        topologicalKrullDim (u.fiber (π y')) :=
      topologicalKrullDim_pullback_Spec_map_of_field (K := W.residueField (π y'))
        (L := W'.residueField y') (u.fiberToSpecResidueField (π y'))
    rw [← hdim_eq]
    erw [← hpb.isoPullback.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq]
    exact RelativeDimensionLE.topologicalKrullDim_fiber_le (f := pullback.snd u π) y'
  have hPure : PureRelativeDimension d u := by
    refine (pureRelativeDimension_iff_relativeDimensionLE_and_isPureDimensional_fiber u).mpr
      ⟨hRelLE, fun y => ?_⟩
    obtain ⟨y', hy'⟩ := ‹Surjective π›.surj y
    subst hy'
    have : LocallyOfFiniteType (u.fiberToSpecResidueField (π y')) :=
      inferInstanceAs (LocallyOfFiniteType (pullback.snd u (W.fromSpecResidueField (π y'))))
    let := (π.residueFieldMap y').hom.toAlgebra
    have hpb := isPullback_fiberToSpecResidueField_of_isPullback hSq y'
    have hp' : IsPureDimensional d ((pullback.snd u π).fiber y') :=
      PureRelativeDimension.isPureDimensional_fiber (pullback.snd u π) y'
    have hp_pb : IsPureDimensional d
        (pullback (u.fiberToSpecResidueField (π y'))
          (Spec.map (CommRingCat.ofHom (algebraMap (W.residueField (π y')) (W'.residueField y')))) :
            Scheme.{u}) :=
      hpb.isoPullback.hom.homeomorph.isPureDimensional_iff.mp hp'
    exact (isPureDimensional_pullback_Spec_map_iff_of_field
      (K := W.residueField (π y')) (L := W'.residueField y')
      (u.fiberToSpecResidueField (π y'))).mp hp_pb
  exact ⟨hFlat, hPure⟩

/-- Pasting transport of an étale surjective scheme atlas on `(P ×_Y Y') ×_P h_T` to
`Y' ×_Y h_T` preserving the underlying scheme morphism to `T`. -/
theorem fst_atlas_transport {P Y Y' : SchPseudofunctor.{u}}
    (pL : P ⟶ Y) (gL : Y' ⟶ Y) (hY' : IsGroupoidValued Y')
    {W U : Scheme.{u}} (t : (schemeStack W).toSchPseudofunctor ⟶ P)
    (a : (schemeStack U).toSchPseudofunctor ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u}
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pL gL) t)
    (haE : IsRepresentableWith (HoldsViaSome @Etale) a)
    (haS : IsRepresentableWith (HoldsViaSome @Surjective) a) :
    ∃ a' : (schemeStack U).toSchPseudofunctor ⟶
        TauCeti.Stack.twoFiberProduct.{u + 1, u} gL (t ≫ pL),
      IsRepresentableWith (HoldsViaSome @Etale) a' ∧
      IsRepresentableWith (HoldsViaSome @Surjective) a' ∧
      yoneda.preimage (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj W)
        (a.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pL gL) t))) =
      yoneda.preimage (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj W)
        (a'.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} gL (t ≫ pL)))) := by
  let ψ : TauCeti.Stack.twoFiberProduct.{u + 1, u}
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pL gL) t ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} gL (t ≫ pL) :=
    (TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} _ _ ≫
      TauCeti.Stack.twoFiberProduct.pullbackRightPullbackFst.{u + 1, u} pL gL t) ≫
      TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} _ _
  have hψ : ∀ b : LocallyDiscrete Scheme.{u}ᵒᵖ, (ψ.app b).toFunctor.IsEquivalence := fun ⟨b⟩ => by
    show (((TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} _ _).app ⟨b⟩).toFunctor ⋙
      ((TauCeti.Stack.twoFiberProduct.pullbackRightPullbackFst.{u + 1, u} pL gL t).app ⟨b⟩).toFunctor ⋙
      ((TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} _ _).app ⟨b⟩).toFunctor).IsEquivalence
    infer_instance
  let E := @Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence _ _ _ _ ψ hψ
  have hGpd : IsGroupoidValued (TauCeti.Stack.twoFiberProduct.{u + 1, u} gL (t ≫ pL)) := by
    intro W'
    have := hY' W'
    infer_instance
  refine ⟨a ≫ ψ, ?_, ?_, ?_⟩
  · refine isRepresentableWith_comp_of_section (HoldsViaSome @Etale) a ψ E.inv ?_ E.counit hGpd haE
    intro b
    have := hψ ⟨b⟩
    exact ⟨inferInstance, inferInstance⟩
  · refine isRepresentableWith_comp_of_section (HoldsViaSome @Surjective) a ψ E.inv ?_ E.counit hGpd haS
    intro b
    have := hψ ⟨b⟩
    exact ⟨inferInstance, inferInstance⟩
  · let eSnd : ψ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} gL (t ≫ pL) ≅
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pL gL) t :=
      (α_ _ _ _) ≪≫
        Bicategory.whiskerLeftIso _
          (TauCeti.Stack.twoFiberProduct.swapCompSnd.{u + 1, u} (t ≫ pL) gL) ≪≫
        (α_ _ _ _) ≪≫
        Bicategory.whiskerLeftIso _
          (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} (t ≫ pL) gL _ _ _) ≪≫
        TauCeti.Stack.twoFiberProduct.swapCompFst.{u + 1, u} _ _
    have hIso : (a ≫ ψ) ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} gL (t ≫ pL) ≅
        a ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pL gL) t :=
      (α_ _ _ _) ≪≫ Bicategory.whiskerLeftIso a eSnd
    exact (congrArg yoneda.preimage (homOfStrongTrans_functorial.2.2 hIso)).symm

/-- Swap-and-pasting transport of an étale surjective scheme atlas on `(P ×_Y Y') ×_{Y'} h_T` to
`P ×_Y h_T` preserving the underlying scheme morphism to `T`. -/
private theorem snd_atlas_transport {P Y Y' : SchPseudofunctor.{u}}
    (pL : P ⟶ Y) (gL : Y' ⟶ Y) (hP : IsGroupoidValued P) (hY' : IsGroupoidValued Y')
    {W U : Scheme.{u}} (t : (schemeStack W).toSchPseudofunctor ⟶ Y')
    (a : (schemeStack U).toSchPseudofunctor ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u}
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} pL gL) t)
    (haE : IsRepresentableWith (HoldsViaSome @Etale) a)
    (haS : IsRepresentableWith (HoldsViaSome @Surjective) a) :
    ∃ a' : (schemeStack U).toSchPseudofunctor ⟶
        TauCeti.Stack.twoFiberProduct.{u + 1, u} pL (t ≫ gL),
      IsRepresentableWith (HoldsViaSome @Etale) a' ∧
      IsRepresentableWith (HoldsViaSome @Surjective) a' ∧
      yoneda.preimage (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj W)
        (a.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} pL gL) t))) =
      yoneda.preimage (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj W)
        (a'.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} pL (t ≫ gL)))) := by
  let sw := TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} pL gL
  let eSw : TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} pL gL ≅
      sw ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} gL pL :=
    (TauCeti.Stack.twoFiberProduct.swapCompFst.{u + 1, u} pL gL).symm
  let σ : TauCeti.Stack.twoFiberProduct.{u + 1, u}
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} pL gL) t ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u}
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} gL pL) t :=
    TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} _ _ ≫
      TauCeti.Stack.twoFiberProduct.mapRight.{u + 1, u} t sw eSw ≫
      TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} _ _
  have hσ : ∀ b : LocallyDiscrete Scheme.{u}ᵒᵖ, (σ.app b).toFunctor.IsEquivalence := fun ⟨b⟩ => by
    show (((TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} _ _).app ⟨b⟩).toFunctor ⋙
      ((TauCeti.Stack.twoFiberProduct.mapRight.{u + 1, u} t sw eSw).app ⟨b⟩).toFunctor ⋙
      ((TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} _ _).app ⟨b⟩).toFunctor).IsEquivalence
    infer_instance
  let E := @Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence _ _ _ _ σ hσ
  have hGpd : IsGroupoidValued
      (TauCeti.Stack.twoFiberProduct.{u + 1, u}
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} gL pL) t) := by
    intro W'
    have := hP W'
    have := hY' W'
    infer_instance
  have haE1 : IsRepresentableWith (HoldsViaSome @Etale) (a ≫ σ) := by
    refine isRepresentableWith_comp_of_section (HoldsViaSome @Etale) a σ E.inv ?_ E.counit hGpd haE
    intro b
    have := hσ ⟨b⟩
    exact ⟨inferInstance, inferInstance⟩
  have haS1 : IsRepresentableWith (HoldsViaSome @Surjective) (a ≫ σ) := by
    refine isRepresentableWith_comp_of_section (HoldsViaSome @Surjective) a σ E.inv ?_ E.counit hGpd haS
    intro b
    have := hσ ⟨b⟩
    exact ⟨inferInstance, inferInstance⟩
  obtain ⟨a', ha'E, ha'S, heq⟩ := fst_atlas_transport gL pL hP t (a ≫ σ) haE1 haS1
  refine ⟨a', ha'E, ha'S, ?_⟩
  rw [← heq]
  let eSnd : σ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} gL pL) t ≅
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} pL gL) t :=
    (α_ _ _ _) ≪≫
      Bicategory.whiskerLeftIso _
        ((α_ _ _ _) ≪≫
          Bicategory.whiskerLeftIso _
            (TauCeti.Stack.twoFiberProduct.swapCompSnd.{u + 1, u} t _) ≪≫
          TauCeti.Stack.twoFiberProduct.mapRightCompFst.{u + 1, u} t sw eSw) ≪≫
      TauCeti.Stack.twoFiberProduct.swapCompFst.{u + 1, u} _ _
  have hIso : (a ≫ σ) ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} gL pL) t ≅
      a ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} pL gL) t :=
    (α_ _ _ _) ≪≫ Bicategory.whiskerLeftIso a eSnd
  exact (congrArg yoneda.preimage (homOfStrongTrans_functorial.2.2 hIso)).symm

/-- Trivialization isomorphism `G ⊗ B ≅ Q.E` in `Over S` determined by a section `s : B ⟶ Q.E`
of an fppf `G`-torsor `Q` over `B`. -/
private def torsorTrivIsoOfSection {G B : Over S} [GrpObj G]
    (Q : QuotientStackObj G Point B) (s : B ⟶ Q.E) (hs : s ≫ Q.π = 𝟙 B) :
    letI := Q.act
    MonoidalCategory.tensorObj G B ≅ Q.E :=
  letI := Q.act
  quotientTrivIso Q s hs


/-- An isomorphism in `QuotientStackObj G Point B` between two fppf `G`-torsors over `B`
equipped with sections `s₁` and `s₂`, sending `s₁` to `s₂`. -/
private def torsorIsoOfSections {G B : Over S} [GrpObj G]
    (Q₁ Q₂ : QuotientStackObj G Point B)
    (s₁ : B ⟶ Q₁.E) (hs₁ : s₁ ≫ Q₁.π = 𝟙 B)
    (s₂ : B ⟶ Q₂.E) (hs₂ : s₂ ≫ Q₂.π = 𝟙 B) :
    Q₁ ≅ Q₂ := by
  letI := Q₁.act
  letI := Q₂.act
  let e₁ := torsorTrivIsoOfSection Q₁ s₁ hs₁
  let e₂ := torsorTrivIsoOfSection Q₂ s₂ hs₂
  have hpi : ∀ (Q : QuotientStackObj G Point B) (s : B ⟶ Q.E) (hs : s ≫ Q.π = 𝟙 B),
      (torsorTrivIsoOfSection Q s hs).hom ≫ Q.π = CartesianMonoidalCategory.snd G B := by
    intro Q s hs
    letI := Q.act
    dsimp only [torsorTrivIsoOfSection]
    rw [quotientTrivIso_hom]
    rw [Category.assoc, Q.isTorsor.actOver, ← Category.assoc,
      CartesianMonoidalCategory.whiskerLeft_snd, Category.assoc, hs, Category.comp_id]
  have heq : ∀ (Q : QuotientStackObj G Point B) (s : B ⟶ Q.E) (hs : s ≫ Q.π = 𝟙 B),
      MonoidalCategory.whiskerLeft G (torsorTrivIsoOfSection Q s hs).hom ≫ γ[G, Q.E] =
        (MonoidalCategory.associator G G B).inv ≫
          MonoidalCategory.whiskerRight μ[G] B ≫ (torsorTrivIsoOfSection Q s hs).hom := by
    intro Q s hs
    letI := Q.act
    dsimp only [torsorTrivIsoOfSection]
    rw [quotientTrivIso_hom]
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    have hA : MonoidalCategory.whiskerLeft G γ[G, Q.E] ≫ γ[G, Q.E] =
        (MonoidalCategory.associator G G Q.E).inv ≫
          MonoidalCategory.whiskerRight μ[G] Q.E ≫ γ[G, Q.E] :=
      ModObj.assoc_flip Q.E
    rw [hA, MonoidalCategory.associator_inv_naturality_right_assoc,
      ← MonoidalCategory.whisker_exchange_assoc]
  have hhom_over : (e₁.inv ≫ e₂.hom) ≫ Q₂.π = Q₁.π := by
    rw [Category.assoc, hpi Q₂ s₂ hs₂, ← hpi Q₁ s₁ hs₁, Iso.inv_hom_id_assoc]
  have hhom_mod : IsModHom G (e₁.inv ≫ e₂.hom) := by
    refine ⟨?_⟩
    have h1 := heq Q₁ s₁ hs₁
    have h2 := heq Q₂ s₂ hs₂
    have hinv : MonoidalCategory.whiskerLeft G e₁.inv ≫
        (MonoidalCategory.associator G G B).inv ≫ MonoidalCategory.whiskerRight μ[G] B =
        γ[G, Q₁.E] ≫ e₁.inv := by
      rw [Iso.eq_comp_inv]
      calc
        (MonoidalCategory.whiskerLeft G e₁.inv ≫
            (MonoidalCategory.associator G G B).inv ≫ MonoidalCategory.whiskerRight μ[G] B) ≫
            e₁.hom
        _ = MonoidalCategory.whiskerLeft G e₁.inv ≫
              MonoidalCategory.whiskerLeft G e₁.hom ≫ γ[G, Q₁.E] := by
          simp only [Category.assoc]
          rw [← h1]
        _ = γ[G, Q₁.E] := by
          rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id,
            MonoidalCategory.whiskerLeft_id, Category.id_comp]
    calc
      γ[G, Q₁.E] ≫ (e₁.inv ≫ e₂.hom)
      _ = (γ[G, Q₁.E] ≫ e₁.inv) ≫ e₂.hom := (Category.assoc _ _ _).symm
      _ = MonoidalCategory.whiskerLeft G e₁.inv ≫
            (MonoidalCategory.associator G G B).inv ≫ MonoidalCategory.whiskerRight μ[G] B ≫
            e₂.hom := by
        rw [← hinv, Category.assoc, Category.assoc]
      _ = MonoidalCategory.whiskerLeft G e₁.inv ≫
            MonoidalCategory.whiskerLeft G e₂.hom ≫ γ[G, Q₂.E] := by
        rw [← h2]
      _ = MonoidalCategory.whiskerLeft G (e₁.inv ≫ e₂.hom) ≫ γ[G, Q₂.E] := by
        rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
  let φ : Q₁ ⟶ Q₂ :=
    { u := e₁.inv ≫ e₂.hom
      overT := hhom_over
      isIso := inferInstance
      equivariant := hhom_mod
      commutes := Over.mkIdTerminal.hom_ext _ _ }
  exact @asIso _ _ _ _ φ (IsGroupoid.all_isIso φ)

/-- The inverse of `torsorIsoOfSections` sends the second section `s₂` back to `s₁`. -/
private lemma torsorIsoOfSections_inv_section {G B : Over S} [GrpObj G]
    (Q₁ Q₂ : QuotientStackObj G Point B)
    (s₁ : B ⟶ Q₁.E) (hs₁ : s₁ ≫ Q₁.π = 𝟙 B)
    (s₂ : B ⟶ Q₂.E) (hs₂ : s₂ ≫ Q₂.π = 𝟙 B) :
    s₂ ≫ (torsorIsoOfSections Q₁ Q₂ s₁ hs₁ s₂ hs₂).inv.u = s₁ := by
  let := Q₁.act
  let := Q₂.act
  have htriv : ∀ (Q : QuotientStackObj G Point B) (s : B ⟶ Q.E) (hs : s ≫ Q.π = 𝟙 B),
      (MonoidalCategory.leftUnitor B).inv ≫ MonoidalCategory.whiskerRight η[G] B ≫
        (torsorTrivIsoOfSection Q s hs).hom = s := by
    intro Q s hs
    letI := Q.act
    dsimp only [torsorTrivIsoOfSection]
    rw [quotientTrivIso_hom]
    rw [← Category.assoc (MonoidalCategory.whiskerRight η[G] B),
      ← MonoidalCategory.whisker_exchange, Category.assoc,
      ← Category.assoc (MonoidalCategory.leftUnitor B).inv,
      ← MonoidalCategory.leftUnitor_inv_naturality, Category.assoc]
    have hone : MonoidalCategory.whiskerRight η[G] Q.E ≫ γ[G, Q.E] =
        (MonoidalCategory.leftUnitor Q.E).hom := ModObj.one_smul Q.E
    rw [hone, Iso.inv_hom_id, Category.comp_id]
  have hhom : s₁ ≫ (torsorIsoOfSections Q₁ Q₂ s₁ hs₁ s₂ hs₂).hom.u = s₂ := by
    let e₁ := torsorTrivIsoOfSection Q₁ s₁ hs₁
    let e₂ := torsorTrivIsoOfSection Q₂ s₂ hs₂
    change s₁ ≫ e₁.inv ≫ e₂.hom = s₂
    have hs1 : s₁ ≫ e₁.inv =
        (MonoidalCategory.leftUnitor B).inv ≫ MonoidalCategory.whiskerRight η[G] B := by
      rw [Iso.comp_inv_eq, Category.assoc]
      exact (htriv Q₁ s₁ hs₁).symm
    rw [← Category.assoc, hs1, Category.assoc]
    exact htriv Q₂ s₂ hs₂
  have hcan : (torsorIsoOfSections Q₁ Q₂ s₁ hs₁ s₂ hs₂).hom.u ≫
      (torsorIsoOfSections Q₁ Q₂ s₁ hs₁ s₂ hs₂).inv.u = 𝟙 Q₁.E :=
    congrArg QuotientStackHom.u (torsorIsoOfSections Q₁ Q₂ s₁ hs₁ s₂ hs₂).hom_inv_id
  calc
    s₂ ≫ (torsorIsoOfSections Q₁ Q₂ s₁ hs₁ s₂ hs₂).inv.u
    _ = (s₁ ≫ (torsorIsoOfSections Q₁ Q₂ s₁ hs₁ s₂ hs₂).hom.u) ≫
          (torsorIsoOfSections Q₁ Q₂ s₁ hs₁ s₂ hs₂).inv.u :=
      congrArg (· ≫ (torsorIsoOfSections Q₁ Q₂ s₁ hs₁ s₂ hs₂).inv.u) hhom.symm
    _ = s₁ ≫ (torsorIsoOfSections Q₁ Q₂ s₁ hs₁ s₂ hs₂).hom.u ≫
          (torsorIsoOfSections Q₁ Q₂ s₁ hs₁ s₂ hs₂).inv.u := Category.assoc _ _ _
    _ = s₁ := by rw [hcan, Category.comp_id]

/-- Two morphisms `Q₁ ⟶ Q₂` of fppf `G`-torsors over `B` that agree on a section `s : B ⟶ Q₁.E`
are equal. -/
private lemma torsorHom_eq_of_section {G B : Over S} [GrpObj G]
    {Q₁ Q₂ : QuotientStackObj G Point B} (s : B ⟶ Q₁.E) (hs : s ≫ Q₁.π = 𝟙 B)
    (φ ψ : Q₁ ⟶ Q₂) (h : s ≫ φ.u = s ≫ ψ.u) : φ = ψ := by
  letI := Q₁.act
  letI := Q₂.act
  apply QuotientStackHom.ext
  let e₁ := torsorTrivIsoOfSection Q₁ s hs
  apply (cancel_epi e₁.hom).mp
  dsimp only [e₁, torsorTrivIsoOfSection]
  rw [quotientTrivIso_hom]
  have hφ : γ[G, Q₁.E] ≫ φ.u = MonoidalCategory.whiskerLeft G φ.u ≫ γ[G, Q₂.E] :=
    φ.equivariant.smul_hom
  have hψ : γ[G, Q₁.E] ≫ ψ.u = MonoidalCategory.whiskerLeft G ψ.u ≫ γ[G, Q₂.E] :=
    ψ.equivariant.smul_hom
  rw [Category.assoc, hφ, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, h,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, ← hψ, ← Category.assoc]

/-- Every morphism `k : x ⟶ y` in the CoGrothendieck category of `quotientSlice G.X Point`
induces a pullback square on total spaces in `Over S`. -/
private lemma torsorTotalSpace_isPullback {G : Grp (Over S)}
    {x y : (quotientSlice G.X Point).CoGrothendieck} (k : x ⟶ y) :
    IsPullback ((torsorTotalSpace G).map k).hom x.fiber.π y.fiber.π k.base :=
  torsorTotalSpaceCartesianSquare G k

/-- A morphism `φ : Q₁ ⟶ Q₂` in `QuotientStackObj G Point (Over.mk g)` induces a morphism
`SliceExtension.mk g Q₁ ⟶ SliceExtension.mk g Q₂` in the fibre over `V` of `quotientStackOver`. -/
private def sliceExtensionQuotientIso {G : Over S} [GrpObj G] [IsAffineHom G.hom]
    {V : Scheme.{u}} {g : V ⟶ S} {Q₁ Q₂ : QuotientStackObj G Point (Over.mk g)}
    (e : Q₁ ≅ Q₂) :
    (SliceExtension.mk (F := quotientSlice G Point) g Q₁) ≅
      (SliceExtension.mk (F := quotientSlice G Point) g Q₂) :=
  (inclFibre (F := quotientSlice G Point) V g).mapIso e

/-- The total-space morphism of the inverse of `sliceExtensionQuotientIso e` is `e.inv.u`. -/
private lemma sliceExtensionQuotientIso_torsorTotalSpace_inv {G : Grp (Over S)}
    [IsAffineHom G.X.hom] {V : Scheme.{u}} {g : V ⟶ S}
    {Q₁ Q₂ : QuotientStackObj G.X Point (Over.mk g)} (e : Q₁ ≅ Q₂) :
    ((torsorTotalSpace G).map (sliceExtensionQuotientIso (G := G.X) e).inv.1).hom = e.inv.u := by
  let F := quotientSlice G.X Point
  change (e.inv.u ≫ ((QuotientStack.pullbackIdIso (G := G.X) (P := Point) (Over.mk g)).app Q₁).inv.u) ≫
    pullback.fst Q₁.π (𝟙 (Over.mk g)) = e.inv.u
  have hid : ((torsorTotalSpace G).map (𝟙 (⟨Over.mk g, Q₁⟩ : F.CoGrothendieck))).hom = 𝟙 Q₁.E := by
    rw [CategoryTheory.Functor.map_id]; rfl
  erw [Category.assoc]
  exact (congrArg (e.inv.u ≫ ·) hid).trans (Category.comp_id _)

/-- Two morphisms `φ ψ : a ⟶ b` in the fibre of `quotientStackOver G.X Point` over `V`
are equal once they induce the same morphism on torsor total spaces. -/
private lemma quotientStackOver_hom_ext_of_torsorTotalSpace {G : Grp (Over S)}
    [IsAffineHom G.X.hom] {V : Scheme.{u}}
    {a b : (quotientStackOver G.X Point).X.toSchPseudofunctor.obj ⟨op V⟩}
    (φ ψ : a ⟶ b)
    (h : ((torsorTotalSpace G).map φ.1).hom = ((torsorTotalSpace G).map ψ.1).hom) :
    φ = ψ := by
  apply Subtype.ext
  have hb : φ.1.base = ψ.1.base := by
    apply Over.OverMorphism.ext
    have := φ.2
    have := ψ.2
    have h1 := IsHomLift.fac' (totalProj (quotientSlice G.X Point)) (𝟙 V) φ.1
    have h2 := IsHomLift.fac' (totalProj (quotientSlice G.X Point)) (𝟙 V) ψ.1
    exact h1.trans h2.symm
  rcases φ with ⟨⟨fb, ff⟩, hφ⟩
  rcases ψ with ⟨⟨gb, gf⟩, hψ⟩
  dsimp only at hb h
  subst hb
  let m₁ : a.1.fiber ⟶ QuotientStack.pullbackObj fb b.1.fiber := ff
  let m₂ : a.1.fiber ⟶ QuotientStack.pullbackObj fb b.1.fiber := gf
  have huf : m₁.u = m₂.u := by
    apply pullback.hom_ext
    · exact h
    · exact m₁.overT.trans m₂.overT.symm
  have hfeq : m₁ = m₂ := QuotientStackHom.ext huf
  change (⟨fb, m₁⟩ : a.1 ⟶ b.1) = ⟨fb, m₂⟩
  rw [hfeq]

/-- Two morphisms `φ ψ : ⟨B₁, Q₁⟩ ⟶ ⟨B₂, Q₂⟩` in `(quotientSlice G.X Point).CoGrothendieck` with
the same base morphism are equal once their total-space morphisms agree on a section of `Q₁`. -/
private lemma quotientSlice_hom_ext_of_section {G : Grp (Over S)}
    {B₁ B₂ : Over S} {Q₁ : QuotientStackObj G.X Point B₁} {Q₂ : QuotientStackObj G.X Point B₂}
    (s : B₁ ⟶ Q₁.E) (hs : s ≫ Q₁.π = 𝟙 B₁)
    (φ ψ : (⟨B₁, Q₁⟩ : (quotientSlice G.X Point).CoGrothendieck) ⟶ ⟨B₂, Q₂⟩)
    (hb : φ.base = ψ.base)
    (hsec : s ≫ ((torsorTotalSpace G).map φ).hom = s ≫ ((torsorTotalSpace G).map ψ).hom) :
    φ = ψ := by
  rcases φ with ⟨fb, ff⟩
  rcases ψ with ⟨gb, gf⟩
  dsimp only at hb hsec
  subst hb
  let m₁ : Q₁ ⟶ QuotientStack.pullbackObj fb Q₂ := ff
  let m₂ : Q₁ ⟶ QuotientStack.pullbackObj fb Q₂ := gf
  have hsec_u : s ≫ m₁.u = s ≫ m₂.u := by
    apply (IsPullback.of_hasPullback Q₂.π fb).hom_ext
    · have h1 : (s ≫ m₁.u) ≫ pullback.fst Q₂.π fb = s ≫ m₁.u ≫ pullback.fst Q₂.π fb :=
        Category.assoc _ _ _
      have h2 : (s ≫ m₂.u) ≫ pullback.fst Q₂.π fb = s ≫ m₂.u ≫ pullback.fst Q₂.π fb :=
        Category.assoc _ _ _
      exact h1.trans (hsec.trans h2.symm)
    · have h1 : (s ≫ m₁.u) ≫ pullback.snd Q₂.π fb = s ≫ Q₁.π :=
        (Category.assoc _ _ _).trans (congrArg (s ≫ ·) m₁.overT)
      have h2 : (s ≫ m₂.u) ≫ pullback.snd Q₂.π fb = s ≫ Q₁.π :=
        (Category.assoc _ _ _).trans (congrArg (s ≫ ·) m₂.overT)
      exact h1.trans h2.symm
  have hmeq : m₁ = m₂ := torsorHom_eq_of_section s hs m₁ m₂ hsec_u
  change (⟨fb, m₁⟩ : (⟨B₁, Q₁⟩ : (quotientSlice G.X Point).CoGrothendieck) ⟶ ⟨B₂, Q₂⟩) = ⟨fb, m₂⟩
  rw [hmeq]

/-- Point `f : V ⟶ T₀` viewed in `(Pseudofunctor.ofPresheaf (yoneda.obj T₀)).obj ⟨op V⟩`. -/
private def ptObj {T₀ V : Scheme.{u}} (f : V ⟶ T₀) :
    (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T₀)).obj ⟨op V⟩ := ⟨⟨f⟩⟩

private lemma ptObj_eq {T₀ V : Scheme.{u}} {f₁ f₂ : V ⟶ T₀} (h : f₁ = f₂) :
    ptObj f₁ = ptObj f₂ :=
  congrArg ptObj h

/-- The strong transformation `ofPresheaf (yoneda.obj V') ⟶ ofPresheaf (yoneda.obj V)`
induced by a scheme morphism `φ : V' ⟶ V`. -/
private def presheafMap {V' V : Scheme.{u}} (φ : V' ⟶ V) :
    Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj V') ⟶
      Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj V) :=
  CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map φ)

/-- Image of a cartesian morphism `⟨g, 𝟙 _⟩` from `ofPresheaf (yoneda.obj B)` under
`CoGrothendieck.map w` (generic in `Q` so `whnf` never unfolds specific target stacks). -/
private lemma coGroth_map_mk_id {B : Scheme.{u}} {Q : LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (w : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B) ⟶ Q)
    {V' V : Scheme.{u}} (g : V' ⟶ V) (f : V ⟶ B) :
    (Pseudofunctor.CoGrothendieck.map w).map
        (⟨g, 𝟙 (ptObj (g ≫ f))⟩ :
          (⟨V', ptObj (g ≫ f)⟩ :
            (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B)).CoGrothendieck) ⟶ ⟨V, ptObj f⟩) =
      Pseudofunctor.CoGrothendieck.Hom.mk g ((w.naturality g.op.toLoc).hom.toNatTrans.app (ptObj f)) := by
  fapply Pseudofunctor.CoGrothendieck.Hom.ext
  · rfl
  · have h1 : (w.app ⟨op V'⟩).toFunctor.map (𝟙 (ptObj (g ≫ f))) =
        𝟙 ((w.app ⟨op V'⟩).toFunctor.obj (ptObj (g ≫ f))) :=
      CategoryTheory.Functor.map_id _ _
    change (w.app ⟨op V'⟩).toFunctor.map (𝟙 (ptObj (g ≫ f))) ≫
        (w.naturality g.op.toLoc).hom.toNatTrans.app (ptObj f) =
      (w.naturality g.op.toLoc).hom.toNatTrans.app (ptObj f) ≫ 𝟙 _
    erw [h1, Category.id_comp, Category.comp_id]

/-- Image of a morphism `⟨g, eqToHom h⟩` from `ofPresheaf (yoneda.obj B)` under
`CoGrothendieck.map w` (generic in `Q` so `whnf` never unfolds specific target stacks). -/
private lemma coGroth_map_mk_eq {B : Scheme.{u}} {Q : LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (w : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B) ⟶ Q)
    {V' V : Scheme.{u}} (g : V' ⟶ V) (f : V ⟶ B) (f' : V' ⟶ B) (hf : f' = g ≫ f) :
    (Pseudofunctor.CoGrothendieck.map w).map
        (⟨g, eqToHom (ptObj_eq hf)⟩ :
          (⟨V', ptObj f'⟩ :
            (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B)).CoGrothendieck) ⟶ ⟨V, ptObj f⟩) =
      Pseudofunctor.CoGrothendieck.Hom.mk g
        ((w.app ⟨op V'⟩).toFunctor.map (eqToIso (ptObj_eq hf)).hom ≫
          (w.naturality g.op.toLoc).hom.toNatTrans.app (ptObj f)) := by
  fapply Pseudofunctor.CoGrothendieck.Hom.ext
  · rfl
  · change (w.app ⟨op V'⟩).toFunctor.map (eqToHom (ptObj_eq hf)) ≫
        (w.naturality g.op.toLoc).hom.toNatTrans.app (ptObj f) =
      ((w.app ⟨op V'⟩).toFunctor.map (eqToIso (ptObj_eq hf)).hom ≫
        (w.naturality g.op.toLoc).hom.toNatTrans.app (ptObj f)) ≫ 𝟙 _
    erw [Category.comp_id]
    rfl

/-- Convert a fibre naturality square over an abstract pseudofunctor `Q` into a commutative
square in `Q.CoGrothendieck`. Kept generic in `Q` so `whnf` never unfolds `sliceExtension`. -/
private lemma coGroth_square_of_nat {B₁ B₂ V' V : Scheme.{u}}
    {Q : LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (w₁ : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B₁) ⟶ Q)
    (w₂ : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B₂) ⟶ Q)
    (g : V' ⟶ V) (f1 : V ⟶ B₁) (f2 : V ⟶ B₂) (f2' : V' ⟶ B₂) (hf2 : f2' = g ≫ f2)
    (i : (w₁.app ⟨op V⟩).toFunctor.obj (ptObj f1) ≅ (w₂.app ⟨op V⟩).toFunctor.obj (ptObj f2))
    (i' : (w₁.app ⟨op V'⟩).toFunctor.obj (ptObj (g ≫ f1)) ≅ (w₂.app ⟨op V'⟩).toFunctor.obj (ptObj f2'))
    (hnat : (w₁.naturality g.op.toLoc).hom.toNatTrans.app (ptObj f1) ≫
        (Q.map g.op.toLoc).toFunctor.map i.hom =
      i'.hom ≫
        (w₂.app ⟨op V'⟩).toFunctor.map (eqToIso (ptObj_eq hf2)).hom ≫
        (w₂.naturality g.op.toLoc).hom.toNatTrans.app (ptObj f2)) :
    (Pseudofunctor.CoGrothendieck.ι Q V').map i'.inv ≫
        (Pseudofunctor.CoGrothendieck.map w₁).map
          (⟨g, 𝟙 (ptObj (g ≫ f1))⟩ :
            (⟨V', ptObj (g ≫ f1)⟩ :
              (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B₁)).CoGrothendieck) ⟶
              ⟨V, ptObj f1⟩) =
      (Pseudofunctor.CoGrothendieck.map w₂).map
          (⟨g, eqToHom (ptObj_eq hf2)⟩ :
            (⟨V', ptObj f2'⟩ :
              (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B₂)).CoGrothendieck) ⟶
              ⟨V, ptObj f2⟩) ≫
        (Pseudofunctor.CoGrothendieck.ι Q V).map i.inv := by
  let J := (Q.map g.op.toLoc).toFunctor.mapIso i
  let f' : (w₁.app ⟨op V'⟩).toFunctor.obj (ptObj (g ≫ f1)) ⟶
      (Q.map g.op.toLoc).toFunctor.obj
        ((w₁.app ⟨op V⟩).toFunctor.obj (ptObj f1)) :=
    (w₁.naturality g.op.toLoc).hom.toNatTrans.app (ptObj f1)
  let g' : _ ⟶ (Q.map g.op.toLoc).toFunctor.obj
      ((w₂.app ⟨op V⟩).toFunctor.obj (ptObj f2)) :=
    (w₂.app ⟨op V'⟩).toFunctor.map (eqToIso (ptObj_eq hf2)).hom ≫
      (w₂.naturality g.op.toLoc).hom.toNatTrans.app (ptObj f2)
  have hnat' : f' ≫ J.hom = i'.hom ≫ g' := hnat
  have hFibreSq0 : i'.inv ≫ f' = g' ≫ J.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← hnat', Category.assoc, J.hom_inv_id,
      Category.comp_id]
  have hk1 := coGroth_map_mk_id w₁ g f1
  have hk2 := coGroth_map_mk_eq w₂ g f2 f2' hf2
  erw [hk1, hk2, HodgeAtoms.Stack.ι_map_comp_cgHom, HodgeAtoms.Stack.cgHom_comp_ι_map]
  fapply Pseudofunctor.CoGrothendieck.Hom.ext
  · rfl
  · exact hFibreSq0.trans (Category.comp_id _).symm

private lemma twoFiberProduct_liftIso_hom {P₁ P₂ Q R : LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (w₁ : P₁ ⟶ Q) (w₂ : P₂ ⟶ Q) (ψ₁ : R ⟶ P₁) (ψ₂ : R ⟶ P₂)
    (eψ : ψ₁ ≫ w₁ ≅ ψ₂ ≫ w₂) (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : R.obj V) :
    (TauCeti.Stack.twoFiberProduct.liftIso.{u + 1, u} w₁ w₂ ψ₁ ψ₂ eψ V x).hom =
      (eψ.hom.as.app V).toNatTrans.app x := rfl

private lemma twoFiberProduct_lift_iso_hom {P₁ P₂ Q R : LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (w₁ : P₁ ⟶ Q) (w₂ : P₂ ⟶ Q) (ψ₁ : R ⟶ P₁) (ψ₂ : R ⟶ P₂)
    (eψ : ψ₁ ≫ w₁ ≅ ψ₂ ≫ w₂) (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : R.obj V) :
    (((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} w₁ w₂ ψ₁ ψ₂ eψ).app V).toFunctor.obj x).iso.hom =
      (TauCeti.Stack.twoFiberProduct.liftIso.{u + 1, u} w₁ w₂ ψ₁ ψ₂ eψ V x).hom := rfl

private lemma twoFiberProduct_map_iso_hom {P₁ P₂ Q : LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (w₁ : P₁ ⟶ Q) (w₂ : P₂ ⟶ Q) {V U : Scheme.{u}} (g : V ⟶ U)
    (y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} w₁ w₂).obj ⟨op U⟩) :
    (((TauCeti.Stack.twoFiberProduct.{u + 1, u} w₁ w₂).map g.op.toLoc).toFunctor.obj y).iso.hom =
      (w₁.naturality g.op.toLoc).hom.toNatTrans.app y.fst ≫
        (Q.map g.op.toLoc).toFunctor.map y.iso.hom ≫
        (w₂.naturality g.op.toLoc).inv.toNatTrans.app y.snd := rfl

/-- CoGrothendieck naturality square relating `liftIso eψ` at `g : V ⟶ Z` (reassociated on the
second factor) to its value `eRaw` at `𝟙 Z` (generic in `Q` so `whnf` never unfolds `sliceExtension`). -/
private lemma presheaf_liftIso_nat {Z B₁ B₂ E₂ V : Scheme.{u}}
    {Q : LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (w₁ : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B₁) ⟶ Q)
    (w₂ : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B₂) ⟶ Q)
    (f₁ : Z ⟶ B₁) (f₂a : Z ⟶ E₂) (f₂b : E₂ ⟶ B₂)
    (eψ : presheafMap f₁ ≫ w₁ ≅ presheafMap (f₂a ≫ f₂b) ≫ w₂)
    (eRaw : (w₁.app ⟨op Z⟩).toFunctor.obj (ptObj f₁) ≅
      (w₂.app ⟨op Z⟩).toFunctor.obj (ptObj (f₂a ≫ f₂b)))
    (heId : (TauCeti.Stack.twoFiberProduct.liftIso.{u + 1, u} w₁ w₂
        (presheafMap f₁) (presheafMap (f₂a ≫ f₂b)) eψ ⟨op Z⟩ (ptObj (𝟙 Z))).hom =
      (w₁.app ⟨op Z⟩).toFunctor.map (eqToIso (ptObj_eq (Category.id_comp f₁))).hom ≫
        eRaw.hom ≫
        (w₂.app ⟨op Z⟩).toFunctor.map (eqToIso (ptObj_eq (Category.id_comp (f₂a ≫ f₂b))).symm).hom)
    (g : V ⟶ Z) :
    (Pseudofunctor.CoGrothendieck.ι Q V).map
        (TauCeti.Stack.twoFiberProduct.liftIso.{u + 1, u} w₁ w₂
            (presheafMap f₁) (presheafMap (f₂a ≫ f₂b)) eψ ⟨op V⟩ (ptObj g) ≪≫
          (w₂.app ⟨op V⟩).toFunctor.mapIso (eqToIso (ptObj_eq (Category.assoc g f₂a f₂b).symm))).inv ≫
        (Pseudofunctor.CoGrothendieck.map w₁).map
          (⟨g, 𝟙 (ptObj (g ≫ f₁))⟩ :
            (⟨V, ptObj (g ≫ f₁)⟩ :
              (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B₁)).CoGrothendieck) ⟶
              ⟨Z, ptObj f₁⟩) =
      (Pseudofunctor.CoGrothendieck.map w₂).map
          (⟨g, eqToHom (ptObj_eq (Category.assoc g f₂a f₂b))⟩ :
            (⟨V, ptObj ((g ≫ f₂a) ≫ f₂b)⟩ :
              (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B₂)).CoGrothendieck) ⟶
              ⟨Z, ptObj (f₂a ≫ f₂b)⟩) ≫
        (Pseudofunctor.CoGrothendieck.ι Q Z).map eRaw.inv := by
  refine coGroth_square_of_nat w₁ w₂ g f₁ (f₂a ≫ f₂b) ((g ≫ f₂a) ≫ f₂b)
    (Category.assoc g f₂a f₂b) eRaw _ ?_
  let f₂ := f₂a ≫ f₂b
  let ψ₁ := presheafMap f₁
  let ψ₂ := presheafMap f₂
  have hIdZ : ptObj (g ≫ 𝟙 Z) = ptObj g := ptObj_eq (Category.comp_id g)
  have hId1 : ptObj (𝟙 Z ≫ f₁) = ptObj f₁ := ptObj_eq (Category.id_comp f₁)
  have hId2 : ptObj (𝟙 Z ≫ f₂) = ptObj f₂ := ptObj_eq (Category.id_comp f₂)
  have hId1V : ptObj ((g ≫ 𝟙 Z) ≫ f₁) = ptObj (g ≫ f₁) := ptObj_eq (by rw [Category.comp_id])
  have hId2V : ptObj ((g ≫ 𝟙 Z) ≫ f₂) = ptObj (g ≫ f₂) := ptObj_eq (by rw [Category.comp_id])
  have hnat0 :
      (w₁.app ⟨op V⟩).toFunctor.map ((ψ₁.naturality g.op.toLoc).hom.toNatTrans.app (ptObj (𝟙 Z))) ≫
        (w₁.naturality g.op.toLoc).hom.toNatTrans.app (ptObj (𝟙 Z ≫ f₁)) ≫
        (Q.map g.op.toLoc).toFunctor.map
          ((w₁.app ⟨op Z⟩).toFunctor.map (eqToIso hId1).hom ≫
            eRaw.hom ≫
            (w₂.app ⟨op Z⟩).toFunctor.map (eqToIso hId2.symm).hom) =
      (TauCeti.Stack.twoFiberProduct.liftIso.{u + 1, u} w₁ w₂ ψ₁ ψ₂ eψ ⟨op V⟩ (ptObj (g ≫ 𝟙 Z))).hom ≫
        (w₂.app ⟨op V⟩).toFunctor.map ((ψ₂.naturality g.op.toLoc).hom.toNatTrans.app (ptObj (𝟙 Z))) ≫
        (w₂.naturality g.op.toLoc).hom.toNatTrans.app (ptObj (𝟙 Z ≫ f₂)) := by
    have h := congrArg (fun m => m.toNatTrans.app (ptObj (𝟙 Z))) (eψ.hom.as.naturality g.op.toLoc)
    simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
      Pseudofunctor.StrongTrans.comp_naturality_hom_app] at h
    have h' := (h.trans (Category.assoc _ _ _)).symm
    rw [← twoFiberProduct_liftIso_hom w₁ w₂ ψ₁ ψ₂ eψ ⟨op Z⟩ (ptObj (𝟙 Z)),
      ← twoFiberProduct_liftIso_hom w₁ w₂ ψ₁ ψ₂ eψ ⟨op V⟩, heId] at h'
    exact h'
  have hwn1 : (w₁.app ⟨op V⟩).toFunctor.map
        (((Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B₁)).map g.op.toLoc).toFunctor.map
          (eqToIso hId1).hom) ≫
      (w₁.naturality g.op.toLoc).hom.toNatTrans.app (ptObj f₁) =
    (w₁.naturality g.op.toLoc).hom.toNatTrans.app (ptObj (𝟙 Z ≫ f₁)) ≫
      (Q.map g.op.toLoc).toFunctor.map ((w₁.app ⟨op Z⟩).toFunctor.map (eqToIso hId1).hom) :=
    (w₁.naturality g.op.toLoc).hom.toNatTrans.naturality (eqToIso hId1).hom
  have hwn2 : (w₂.app ⟨op V⟩).toFunctor.map
        (((Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B₂)).map g.op.toLoc).toFunctor.map
          (eqToIso hId2).hom) ≫
      (w₂.naturality g.op.toLoc).hom.toNatTrans.app (ptObj f₂) =
    (w₂.naturality g.op.toLoc).hom.toNatTrans.app (ptObj (𝟙 Z ≫ f₂)) ≫
      (Q.map g.op.toLoc).toFunctor.map ((w₂.app ⟨op Z⟩).toFunctor.map (eqToIso hId2).hom) :=
    (w₂.naturality g.op.toLoc).hom.toNatTrans.naturality (eqToIso hId2).hom
  have hLnat := ((eψ.hom.as.app ⟨op V⟩).toNatTrans).naturality (eqToIso hIdZ).hom
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp] at hnat0
  have hstep := congrArg (· ≫ (Q.map g.op.toLoc).toFunctor.map
    ((w₂.app ⟨op Z⟩).toFunctor.map (eqToIso hId2).hom)) hnat0
  have hZ2can : (Q.map g.op.toLoc).toFunctor.map
        ((w₂.app ⟨op Z⟩).toFunctor.map (eqToIso hId2.symm).hom) ≫
      (Q.map g.op.toLoc).toFunctor.map
        ((w₂.app ⟨op Z⟩).toFunctor.map (eqToIso hId2).hom) = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
    have : (eqToIso hId2.symm).hom ≫ (eqToIso hId2).hom = 𝟙 _ := by apply Subsingleton.elim
    rw [this, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  have hLHS :
      ((w₁.app ⟨op V⟩).toFunctor.map ((ψ₁.naturality g.op.toLoc).hom.toNatTrans.app (ptObj (𝟙 Z))) ≫
        (w₁.naturality g.op.toLoc).hom.toNatTrans.app (ptObj (𝟙 Z ≫ f₁)) ≫
        (Q.map g.op.toLoc).toFunctor.map ((w₁.app ⟨op Z⟩).toFunctor.map (eqToIso hId1).hom) ≫
        (Q.map g.op.toLoc).toFunctor.map eRaw.hom ≫
        (Q.map g.op.toLoc).toFunctor.map ((w₂.app ⟨op Z⟩).toFunctor.map (eqToIso hId2.symm).hom)) ≫
      (Q.map g.op.toLoc).toFunctor.map ((w₂.app ⟨op Z⟩).toFunctor.map (eqToIso hId2).hom) =
      (w₁.app ⟨op V⟩).toFunctor.map (eqToIso hId1V).hom ≫
        (w₁.naturality g.op.toLoc).hom.toNatTrans.app (ptObj f₁) ≫
        (Q.map g.op.toLoc).toFunctor.map eRaw.hom := by
    have hm1 : (w₁.app ⟨op V⟩).toFunctor.map ((ψ₁.naturality g.op.toLoc).hom.toNatTrans.app (ptObj (𝟙 Z))) ≫
        (w₁.app ⟨op V⟩).toFunctor.map
          (((Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B₁)).map g.op.toLoc).toFunctor.map
            (eqToIso hId1).hom) =
        (w₁.app ⟨op V⟩).toFunctor.map (eqToIso hId1V).hom := by
      let m1a : ptObj ((g ≫ 𝟙 Z) ≫ f₁) ⟶ ptObj (g ≫ 𝟙 Z ≫ f₁) :=
        (ψ₁.naturality g.op.toLoc).hom.toNatTrans.app (ptObj (𝟙 Z))
      let m1b : ptObj (g ≫ 𝟙 Z ≫ f₁) ⟶ ptObj (g ≫ f₁) :=
        ((Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B₁)).map g.op.toLoc).toFunctor.map (eqToIso hId1).hom
      change (w₁.app ⟨op V⟩).toFunctor.map m1a ≫ (w₁.app ⟨op V⟩).toFunctor.map m1b = _
      exact (CategoryTheory.Functor.map_comp _ m1a m1b).symm.trans
        (congrArg (w₁.app ⟨op V⟩).toFunctor.map (Subsingleton.elim _ _))
    calc
      _ = (w₁.app ⟨op V⟩).toFunctor.map ((ψ₁.naturality g.op.toLoc).hom.toNatTrans.app (ptObj (𝟙 Z))) ≫
            ((w₁.naturality g.op.toLoc).hom.toNatTrans.app (ptObj (𝟙 Z ≫ f₁)) ≫
              (Q.map g.op.toLoc).toFunctor.map ((w₁.app ⟨op Z⟩).toFunctor.map (eqToIso hId1).hom)) ≫
            (Q.map g.op.toLoc).toFunctor.map eRaw.hom ≫
            ((Q.map g.op.toLoc).toFunctor.map ((w₂.app ⟨op Z⟩).toFunctor.map (eqToIso hId2.symm).hom) ≫
              (Q.map g.op.toLoc).toFunctor.map ((w₂.app ⟨op Z⟩).toFunctor.map (eqToIso hId2).hom)) := by
            exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
              ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
                ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _)))).trans
                (Category.assoc _ _ _).symm)))
      _ = ((w₁.app ⟨op V⟩).toFunctor.map ((ψ₁.naturality g.op.toLoc).hom.toNatTrans.app (ptObj (𝟙 Z))) ≫
            (w₁.app ⟨op V⟩).toFunctor.map
              (((Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B₁)).map g.op.toLoc).toFunctor.map
                (eqToIso hId1).hom)) ≫
            (w₁.naturality g.op.toLoc).hom.toNatTrans.app (ptObj f₁) ≫
            (Q.map g.op.toLoc).toFunctor.map eRaw.hom := by
            erw [hZ2can, Category.comp_id, ← hwn1, Category.assoc, Category.assoc]; rfl
      _ = _ := by erw [hm1]; rfl
  have hRHS :
      ((TauCeti.Stack.twoFiberProduct.liftIso.{u + 1, u} w₁ w₂ ψ₁ ψ₂ eψ ⟨op V⟩ (ptObj (g ≫ 𝟙 Z))).hom ≫
        (w₂.app ⟨op V⟩).toFunctor.map ((ψ₂.naturality g.op.toLoc).hom.toNatTrans.app (ptObj (𝟙 Z))) ≫
        (w₂.naturality g.op.toLoc).hom.toNatTrans.app (ptObj (𝟙 Z ≫ f₂))) ≫
      (Q.map g.op.toLoc).toFunctor.map ((w₂.app ⟨op Z⟩).toFunctor.map (eqToIso hId2).hom) =
      (TauCeti.Stack.twoFiberProduct.liftIso.{u + 1, u} w₁ w₂ ψ₁ ψ₂ eψ ⟨op V⟩ (ptObj (g ≫ 𝟙 Z))).hom ≫
        (w₂.app ⟨op V⟩).toFunctor.map (eqToIso hId2V).hom ≫
        (w₂.naturality g.op.toLoc).hom.toNatTrans.app (ptObj f₂) := by
    have hm2 : (w₂.app ⟨op V⟩).toFunctor.map ((ψ₂.naturality g.op.toLoc).hom.toNatTrans.app (ptObj (𝟙 Z))) ≫
        (w₂.app ⟨op V⟩).toFunctor.map
          (((Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B₂)).map g.op.toLoc).toFunctor.map
            (eqToIso hId2).hom) =
        (w₂.app ⟨op V⟩).toFunctor.map (eqToIso hId2V).hom := by
      let m2a : ptObj ((g ≫ 𝟙 Z) ≫ f₂) ⟶ ptObj (g ≫ 𝟙 Z ≫ f₂) :=
        (ψ₂.naturality g.op.toLoc).hom.toNatTrans.app (ptObj (𝟙 Z))
      let m2b : ptObj (g ≫ 𝟙 Z ≫ f₂) ⟶ ptObj (g ≫ f₂) :=
        ((Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B₂)).map g.op.toLoc).toFunctor.map (eqToIso hId2).hom
      change (w₂.app ⟨op V⟩).toFunctor.map m2a ≫ (w₂.app ⟨op V⟩).toFunctor.map m2b = _
      exact (CategoryTheory.Functor.map_comp _ m2a m2b).symm.trans
        (congrArg (w₂.app ⟨op V⟩).toFunctor.map (Subsingleton.elim _ _))
    calc
      _ = (TauCeti.Stack.twoFiberProduct.liftIso.{u + 1, u} w₁ w₂ ψ₁ ψ₂ eψ ⟨op V⟩ (ptObj (g ≫ 𝟙 Z))).hom ≫
            (w₂.app ⟨op V⟩).toFunctor.map ((ψ₂.naturality g.op.toLoc).hom.toNatTrans.app (ptObj (𝟙 Z))) ≫
            ((w₂.naturality g.op.toLoc).hom.toNatTrans.app (ptObj (𝟙 Z ≫ f₂)) ≫
              (Q.map g.op.toLoc).toFunctor.map ((w₂.app ⟨op Z⟩).toFunctor.map (eqToIso hId2).hom)) :=
            (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))
      _ = (TauCeti.Stack.twoFiberProduct.liftIso.{u + 1, u} w₁ w₂ ψ₁ ψ₂ eψ ⟨op V⟩ (ptObj (g ≫ 𝟙 Z))).hom ≫
            ((w₂.app ⟨op V⟩).toFunctor.map ((ψ₂.naturality g.op.toLoc).hom.toNatTrans.app (ptObj (𝟙 Z))) ≫
              (w₂.app ⟨op V⟩).toFunctor.map
                (((Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B₂)).map g.op.toLoc).toFunctor.map
                  (eqToIso hId2).hom)) ≫
            (w₂.naturality g.op.toLoc).hom.toNatTrans.app (ptObj f₂) := by
            erw [← hwn2, Category.assoc]; rfl
      _ = _ := by erw [hm2]; rfl
  have hstep' :
      (w₁.app ⟨op V⟩).toFunctor.map (eqToIso hId1V).hom ≫
        (w₁.naturality g.op.toLoc).hom.toNatTrans.app (ptObj f₁) ≫
        (Q.map g.op.toLoc).toFunctor.map eRaw.hom =
      (TauCeti.Stack.twoFiberProduct.liftIso.{u + 1, u} w₁ w₂ ψ₁ ψ₂ eψ ⟨op V⟩ (ptObj (g ≫ 𝟙 Z))).hom ≫
        (w₂.app ⟨op V⟩).toFunctor.map (eqToIso hId2V).hom ≫
        (w₂.naturality g.op.toLoc).hom.toNatTrans.app (ptObj f₂) :=
    hLHS.symm.trans (hstep.trans hRHS)
  have hLnat' :
      (w₁.app ⟨op V⟩).toFunctor.map (eqToIso hId1V).hom ≫
        (TauCeti.Stack.twoFiberProduct.liftIso.{u + 1, u} w₁ w₂ ψ₁ ψ₂ eψ ⟨op V⟩ (ptObj g)).hom =
      (TauCeti.Stack.twoFiberProduct.liftIso.{u + 1, u} w₁ w₂ ψ₁ ψ₂ eψ ⟨op V⟩ (ptObj (g ≫ 𝟙 Z))).hom ≫
        (w₂.app ⟨op V⟩).toFunctor.map (eqToIso hId2V).hom := by
    have hL' : (w₁.app ⟨op V⟩).toFunctor.map ((ψ₁.app ⟨op V⟩).toFunctor.map (eqToIso hIdZ).hom) ≫
        (TauCeti.Stack.twoFiberProduct.liftIso.{u + 1, u} w₁ w₂ ψ₁ ψ₂ eψ ⟨op V⟩ (ptObj g)).hom =
      (TauCeti.Stack.twoFiberProduct.liftIso.{u + 1, u} w₁ w₂ ψ₁ ψ₂ eψ ⟨op V⟩ (ptObj (g ≫ 𝟙 Z))).hom ≫
        (w₂.app ⟨op V⟩).toFunctor.map ((ψ₂.app ⟨op V⟩).toFunctor.map (eqToIso hIdZ).hom) :=
      hLnat
    have ha : (ψ₁.app ⟨op V⟩).toFunctor.map (eqToIso hIdZ).hom = (eqToIso hId1V).hom := by
      apply Subsingleton.elim
    have hb : (ψ₂.app ⟨op V⟩).toFunctor.map (eqToIso hIdZ).hom = (eqToIso hId2V).hom := by
      apply Subsingleton.elim
    rw [ha, hb] at hL'
    exact hL'
  have hBase : (w₁.naturality g.op.toLoc).hom.toNatTrans.app (ptObj f₁) ≫
        (Q.map g.op.toLoc).toFunctor.map eRaw.hom =
      (TauCeti.Stack.twoFiberProduct.liftIso.{u + 1, u} w₁ w₂ ψ₁ ψ₂ eψ ⟨op V⟩ (ptObj g)).hom ≫
        (w₂.naturality g.op.toLoc).hom.toNatTrans.app (ptObj f₂) := by
    apply (cancel_epi ((w₁.app ⟨op V⟩).toFunctor.map (eqToIso hId1V).hom)).mp
    exact hstep'.trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (w₂.naturality g.op.toLoc).hom.toNatTrans.app (ptObj f₂)) hLnat'.symm).trans
        (Category.assoc _ _ _)))
  have hid : (eqToIso (ptObj_eq (Category.assoc g f₂a f₂b).symm)).hom ≫
      (eqToIso (ptObj_eq (Category.assoc g f₂a f₂b))).hom = 𝟙 _ := by
    apply Subsingleton.elim
  dsimp only [Iso.trans_hom, Functor.mapIso_hom]
  erw [hBase, Category.assoc, ← Category.assoc ((w₂.app ⟨op V⟩).toFunctor.map _),
    ← CategoryTheory.Functor.map_comp, hid, CategoryTheory.Functor.map_id, Category.id_comp]
  rfl

/-- Comparison between `(ψ.app U').obj (ptObj φ)`'s conjugated iso and `liftIso eψ`
(generic in `Q` so `whnf` never unfolds `sliceExtension`). -/
private lemma twoFiberProduct_lift_conj_iso {Z B₁ B₂ E₂ U' : Scheme.{u}}
    {Q : LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (w₁ : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B₁) ⟶ Q)
    (w₂ : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B₂) ⟶ Q)
    (f₁ : Z ⟶ B₁) (f₂a : Z ⟶ E₂) (f₂b : E₂ ⟶ B₂)
    (eψ : presheafMap f₁ ≫ w₁ ≅ presheafMap (f₂a ≫ f₂b) ≫ w₂)
    (φ : U' ⟶ Z) (f1U' : U' ⟶ B₁) (u' : U' ⟶ E₂)
    (hf1 : f1U' = φ ≫ f₁) (hφ₂ : φ ≫ f₂a = u')
    (qZ : (TauCeti.Stack.twoFiberProduct.{u + 1, u} w₁ w₂).obj ⟨op U'⟩)
    (hF : qZ.fst = ptObj f1U') (hS : qZ.snd = ptObj (u' ≫ f₂b))
    (hqZ : qZ = ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} w₁ w₂
        (presheafMap f₁) (presheafMap (f₂a ≫ f₂b)) eψ).app ⟨op U'⟩).toFunctor.obj (ptObj φ)) :
    ((w₁.app ⟨op U'⟩).toFunctor.mapIso (eqToIso hF.symm) ≪≫ qZ.iso ≪≫
      (w₂.app ⟨op U'⟩).toFunctor.mapIso (eqToIso hS)).hom =
    (w₁.app ⟨op U'⟩).toFunctor.map (eqToIso (ptObj_eq hf1)).hom ≫
      (TauCeti.Stack.twoFiberProduct.liftIso.{u + 1, u} w₁ w₂
        (presheafMap f₁) (presheafMap (f₂a ≫ f₂b)) eψ ⟨op U'⟩ (ptObj φ) ≪≫
        (w₂.app ⟨op U'⟩).toFunctor.mapIso (eqToIso (ptObj_eq (Category.assoc φ f₂a f₂b).symm))).hom ≫
      (w₂.app ⟨op U'⟩).toFunctor.map (eqToIso (ptObj_eq (congrArg (· ≫ f₂b) hφ₂))).hom := by
  subst hqZ
  dsimp only [Iso.trans_hom, Functor.mapIso_hom]
  rw [twoFiberProduct_lift_iso_hom]
  have h1 : (eqToIso hF.symm).hom = (eqToIso (ptObj_eq hf1)).hom := by apply Subsingleton.elim
  have h2 : (eqToIso hS).hom =
      (eqToIso (ptObj_eq (Category.assoc φ f₂a f₂b).symm)).hom ≫
      (eqToIso (ptObj_eq (congrArg (· ≫ f₂b) hφ₂))).hom := by apply Subsingleton.elim
  conv_lhs => erw [h1, h2, CategoryTheory.Functor.map_comp]
  exact congrArg ((w₁.app ⟨op U'⟩).toFunctor.map _ ≫ ·) (Category.assoc _ _ _).symm

/-- Generic-in-`Q` construction of a commuting 2-isomorphism `presheafMap πU ≫ p ≅ presheafMap φ ≫ ψ`
from agreement of the two conjugated fibre isomorphisms at `U'`. -/
private theorem twoFiberProduct_presheaf_liftIso_exists {Z B₁ B₂ E₂ U U' : Scheme.{u}}
    {Q : LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (w₁ : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B₁) ⟶ Q)
    (w₂ : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B₂) ⟶ Q)
    (p : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U) ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} w₁ w₂)
    (f₁ : Z ⟶ B₁) (f₂a : Z ⟶ E₂) (f₂b : E₂ ⟶ B₂)
    (eψ : presheafMap f₁ ≫ w₁ ≅ presheafMap (f₂a ≫ f₂b) ≫ w₂)
    (πU : U' ⟶ U) (φ : U' ⟶ Z) (u' : U' ⟶ E₂)
    (hpU'_snd : ((p.app ⟨op U'⟩).toFunctor.obj (ptObj πU)).snd = ptObj (u' ≫ f₂b))
    (hf1 : ((p.app ⟨op U'⟩).toFunctor.obj (ptObj πU)).fst.down.as = φ ≫ f₁)
    (hφ₂ : φ ≫ f₂a = u')
    (hiso :
      (((w₁.app ⟨op U'⟩).toFunctor.mapIso (eqToIso rfl) ≪≫
          ((p.app ⟨op U'⟩).toFunctor.obj (ptObj πU)).iso ≪≫
          (w₂.app ⟨op U'⟩).toFunctor.mapIso (eqToIso hpU'_snd)).hom) =
      (w₁.app ⟨op U'⟩).toFunctor.map (eqToIso (ptObj_eq hf1)).hom ≫
        (TauCeti.Stack.twoFiberProduct.liftIso.{u + 1, u} w₁ w₂
          (presheafMap f₁) (presheafMap (f₂a ≫ f₂b)) eψ ⟨op U'⟩ (ptObj φ) ≪≫
          (w₂.app ⟨op U'⟩).toFunctor.mapIso (eqToIso (ptObj_eq (Category.assoc φ f₂a f₂b).symm))).hom ≫
        (w₂.app ⟨op U'⟩).toFunctor.map (eqToIso (ptObj_eq (congrArg (· ≫ f₂b) hφ₂))).hom) :
    Nonempty (presheafMap πU ≫ p ≅
      presheafMap φ ≫ TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} w₁ w₂
        (presheafMap f₁) (presheafMap (f₂a ≫ f₂b)) eψ) := by
  let ψ := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} w₁ w₂
    (presheafMap f₁) (presheafMap (f₂a ≫ f₂b)) eψ
  let pU' := (p.app ⟨op U'⟩).toFunctor.obj (ptObj πU)
  let f1U' : U' ⟶ B₁ := pU'.fst.down.as
  have hEqFst1 : (((presheafMap πU ≫ p).app ⟨op U'⟩).toFunctor.obj (ptObj (𝟙 U'))).fst =
      ptObj f1U' := by
    change ((p.app ⟨op U'⟩).toFunctor.obj (ptObj (𝟙 U' ≫ πU))).fst = ptObj f1U'
    rw [Category.id_comp]; rfl
  have hEqFst2 : (((presheafMap φ ≫ ψ).app ⟨op U'⟩).toFunctor.obj (ptObj (𝟙 U'))).fst =
      ptObj f1U' := by
    change ptObj ((𝟙 U' ≫ φ) ≫ f₁) = ptObj f1U'
    exact ptObj_eq ((congrArg (· ≫ f₁) (Category.id_comp φ)).trans hf1.symm)
  have hEqSnd1 : (((presheafMap πU ≫ p).app ⟨op U'⟩).toFunctor.obj (ptObj (𝟙 U'))).snd =
      ptObj (u' ≫ f₂b) := by
    change ((p.app ⟨op U'⟩).toFunctor.obj (ptObj (𝟙 U' ≫ πU))).snd = ptObj (u' ≫ f₂b)
    rw [Category.id_comp]; exact hpU'_snd
  have hEqSnd2 : (((presheafMap φ ≫ ψ).app ⟨op U'⟩).toFunctor.obj (ptObj (𝟙 U'))).snd =
      ptObj (u' ≫ f₂b) := by
    change ptObj ((𝟙 U' ≫ φ) ≫ f₂a ≫ f₂b) = ptObj (u' ≫ f₂b)
    exact ptObj_eq (by rw [Category.id_comp, ← Category.assoc, hφ₂])
  have hp_eq : ((presheafMap πU ≫ p).app ⟨op U'⟩).toFunctor.obj (ptObj (𝟙 U')) = pU' := by
    change (p.app ⟨op U'⟩).toFunctor.obj (ptObj (𝟙 U' ≫ πU)) = pU'; rw [Category.id_comp]
  have hψ_eq : ((presheafMap φ ≫ ψ).app ⟨op U'⟩).toFunctor.obj (ptObj (𝟙 U')) =
      (ψ.app ⟨op U'⟩).toFunctor.obj (ptObj φ) := by
    change (ψ.app ⟨op U'⟩).toFunctor.obj (ptObj (𝟙 U' ≫ φ)) = _; rw [Category.id_comp]
  let eLeft : (w₁.app ⟨op U'⟩).toFunctor.obj (ptObj f1U') ≅
      (w₂.app ⟨op U'⟩).toFunctor.obj (ptObj (u' ≫ f₂b)) :=
    (w₁.app ⟨op U'⟩).toFunctor.mapIso (eqToIso hEqFst1.symm) ≪≫
      (((presheafMap πU ≫ p).app ⟨op U'⟩).toFunctor.obj (ptObj (𝟙 U'))).iso ≪≫
      (w₂.app ⟨op U'⟩).toFunctor.mapIso (eqToIso hEqSnd1)
  let eRight : (w₁.app ⟨op U'⟩).toFunctor.obj (ptObj f1U') ≅
      (w₂.app ⟨op U'⟩).toFunctor.obj (ptObj (u' ≫ f₂b)) :=
    (w₁.app ⟨op U'⟩).toFunctor.mapIso (eqToIso hEqFst2.symm) ≪≫
      (((presheafMap φ ≫ ψ).app ⟨op U'⟩).toFunctor.obj (ptObj (𝟙 U'))).iso ≪≫
      (w₂.app ⟨op U'⟩).toFunctor.mapIso (eqToIso hEqSnd2)
  have heLeft_eq : eLeft =
      (w₁.app ⟨op U'⟩).toFunctor.mapIso (eqToIso rfl) ≪≫ pU'.iso ≪≫
        (w₂.app ⟨op U'⟩).toFunctor.mapIso (eqToIso hpU'_snd) := by
    have hGen : ∀ (qU' : (TauCeti.Stack.twoFiberProduct.{u + 1, u} w₁ w₂).obj ⟨op U'⟩)
        (hF : qU'.fst = ptObj f1U') (hS : qU'.snd = ptObj (u' ≫ f₂b)),
        qU' = pU' →
        (w₁.app ⟨op U'⟩).toFunctor.mapIso (eqToIso hF.symm) ≪≫ qU'.iso ≪≫
          (w₂.app ⟨op U'⟩).toFunctor.mapIso (eqToIso hS) =
        (w₁.app ⟨op U'⟩).toFunctor.mapIso (eqToIso rfl) ≪≫ pU'.iso ≪≫
          (w₂.app ⟨op U'⟩).toFunctor.mapIso (eqToIso hpU'_snd) := by
      rintro qU' hF hS rfl; rfl
    exact hGen _ hEqFst1 hEqSnd1 hp_eq
  have heRight_hom : eRight.hom =
      (w₁.app ⟨op U'⟩).toFunctor.map (eqToIso (ptObj_eq hf1)).hom ≫
        (TauCeti.Stack.twoFiberProduct.liftIso.{u + 1, u} w₁ w₂
          (presheafMap f₁) (presheafMap (f₂a ≫ f₂b)) eψ ⟨op U'⟩ (ptObj φ) ≪≫
          (w₂.app ⟨op U'⟩).toFunctor.mapIso (eqToIso (ptObj_eq (Category.assoc φ f₂a f₂b).symm))).hom ≫
        (w₂.app ⟨op U'⟩).toFunctor.map (eqToIso (ptObj_eq (congrArg (· ≫ f₂b) hφ₂))).hom :=
    twoFiberProduct_lift_conj_iso w₁ w₂ f₁ f₂a f₂b eψ φ f1U' u' hf1 hφ₂ _ hEqFst2 hEqSnd2 hψ_eq
  have hhom : eLeft.hom = eRight.hom := by
    rw [heLeft_eq, hiso, heRight_hom]
  have hcomm :
      (w₁.app ⟨op U'⟩).toFunctor.map (eqToIso (hEqFst1.trans hEqFst2.symm)).hom ≫
        (((presheafMap φ ≫ ψ).app ⟨op U'⟩).toFunctor.obj (ptObj (𝟙 U'))).iso.hom =
      (((presheafMap πU ≫ p).app ⟨op U'⟩).toFunctor.obj (ptObj (𝟙 U'))).iso.hom ≫
        (w₂.app ⟨op U'⟩).toFunctor.map (eqToIso (hEqSnd1.trans hEqSnd2.symm)).hom := by
    dsimp only [eLeft, eRight, Iso.trans_hom, Functor.mapIso_hom] at hhom
    have h1 := congrArg ((w₁.app ⟨op U'⟩).toFunctor.map (eqToIso hEqFst1).hom ≫ · ≫
      (w₂.app ⟨op U'⟩).toFunctor.map (eqToIso hEqSnd2.symm).hom) hhom
    simp only [Category.assoc, ← CategoryTheory.Functor.map_comp] at h1
    have hc1 : (eqToIso hEqFst1).hom ≫ (eqToIso hEqFst1.symm).hom = 𝟙 _ := by apply Subsingleton.elim
    have hc2 : (eqToIso hEqSnd2).hom ≫ (eqToIso hEqSnd2.symm).hom = 𝟙 _ := by apply Subsingleton.elim
    have hc3 : (eqToIso hEqFst1).hom ≫ (eqToIso hEqFst2.symm).hom =
        (eqToIso (hEqFst1.trans hEqFst2.symm)).hom := by apply Subsingleton.elim
    have hc4 : (eqToIso hEqSnd1).hom ≫ (eqToIso hEqSnd2.symm).hom =
        (eqToIso (hEqSnd1.trans hEqSnd2.symm)).hom := by apply Subsingleton.elim
    rw [← Category.assoc ((w₁.app ⟨op U'⟩).toFunctor.map _), ← CategoryTheory.Functor.map_comp, hc1,
      CategoryTheory.Functor.map_id, Category.id_comp, hc4] at h1
    rw [← Category.assoc ((w₁.app ⟨op U'⟩).toFunctor.map _), ← CategoryTheory.Functor.map_comp, hc3,
      hc2, CategoryTheory.Functor.map_id, Category.comp_id] at h1
    exact h1.symm
  exact schemeStack_strongTrans_iso_exists (presheafMap πU ≫ p) (presheafMap φ ≫ ψ)
    ⟨CategoricalPullback.mkIso (eqToIso (hEqFst1.trans hEqFst2.symm))
      (eqToIso (hEqSnd1.trans hEqSnd2.symm)) hcomm⟩

/-- CoGrothendieck naturality square in `twoFiberProduct w₁ w₂` comparing a pullback of `p(πU)`
along `h : V ⟶ U'` with an isomorphism `isoY : p(gU) ≅ lift(ψ₁, ψ₂, eψ)(gZ)` (generic in `Q`). -/
private lemma twoFiberProduct_pullback_nat {B₁ B₂ U Z U' V : Scheme.{u}}
    {Q : LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (w₁ : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B₁) ⟶ Q)
    (w₂ : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B₂) ⟶ Q)
    (p : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U) ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} w₁ w₂)
    (f₁ : Z ⟶ B₁) (f₂ : Z ⟶ B₂)
    (eψ : presheafMap f₁ ≫ w₁ ≅ presheafMap f₂ ≫ w₂)
    (πU : U' ⟶ U) (u2 : U' ⟶ B₂) (h : V ⟶ U') (gU : V ⟶ U) (gZ : V ⟶ Z)
    (hhπ : h ≫ πU = gU)
    (hpU'_snd : ((p.app ⟨op U'⟩).toFunctor.obj (ptObj πU)).snd = ptObj u2)
    (isoY : (p.app ⟨op V⟩).toFunctor.obj (ptObj gU) ≅
      ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} w₁ w₂ (presheafMap f₁) (presheafMap f₂) eψ).app ⟨op V⟩).toFunctor.obj (ptObj gZ))
    (u2V : V ⟶ B₂) (hu2V : u2V = h ≫ u2)
    (hfst_h : h ≫ ((p.app ⟨op U'⟩).toFunctor.obj (ptObj πU)).fst.down.as = gZ ≫ f₁)
    (hsnd_h : gZ ≫ f₂ = u2V)
    (isoU' : (w₁.app ⟨op U'⟩).toFunctor.obj (ptObj ((p.app ⟨op U'⟩).toFunctor.obj (ptObj πU)).fst.down.as) ≅
        (w₂.app ⟨op U'⟩).toFunctor.obj (ptObj u2))
    (hisoU' : isoU' = (w₁.app ⟨op U'⟩).toFunctor.mapIso (eqToIso rfl) ≪≫
        ((p.app ⟨op U'⟩).toFunctor.obj (ptObj πU)).iso ≪≫
        (w₂.app ⟨op U'⟩).toFunctor.mapIso (eqToIso hpU'_snd))
    (e_h : (w₁.app ⟨op V⟩).toFunctor.obj (ptObj (h ≫ ((p.app ⟨op U'⟩).toFunctor.obj (ptObj πU)).fst.down.as)) ≅
        (w₂.app ⟨op V⟩).toFunctor.obj (ptObj u2V))
    (he_h : e_h = (w₁.app ⟨op V⟩).toFunctor.mapIso (eqToIso (ptObj_eq hfst_h)) ≪≫
        TauCeti.Stack.twoFiberProduct.liftIso.{u + 1, u} w₁ w₂ (presheafMap f₁) (presheafMap f₂) eψ ⟨op V⟩ (ptObj gZ) ≪≫
        (w₂.app ⟨op V⟩).toFunctor.mapIso (eqToIso (ptObj_eq hsnd_h))) :
    (Pseudofunctor.CoGrothendieck.ι Q V).map e_h.inv ≫
        (Pseudofunctor.CoGrothendieck.map w₁).map
          (⟨h, 𝟙 (ptObj (h ≫ ((p.app ⟨op U'⟩).toFunctor.obj (ptObj πU)).fst.down.as))⟩ :
            (⟨V, ptObj (h ≫ ((p.app ⟨op U'⟩).toFunctor.obj (ptObj πU)).fst.down.as)⟩ :
              (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B₁)).CoGrothendieck) ⟶
              ⟨U', ptObj ((p.app ⟨op U'⟩).toFunctor.obj (ptObj πU)).fst.down.as⟩) =
      (Pseudofunctor.CoGrothendieck.map w₂).map
          (⟨h, eqToHom (ptObj_eq hu2V)⟩ :
            (⟨V, ptObj u2V⟩ :
              (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B₂)).CoGrothendieck) ⟶
              ⟨U', ptObj u2⟩) ≫
        (Pseudofunctor.CoGrothendieck.ι Q U').map isoU'.inv := by
  refine coGroth_square_of_nat w₁ w₂ h ((p.app ⟨op U'⟩).toFunctor.obj (ptObj πU)).fst.down.as
    u2 u2V hu2V isoU' e_h ?_
  subst hisoU' he_h
  let pU' := (p.app ⟨op U'⟩).toFunctor.obj (ptObj πU)
  let f1U' : U' ⟶ B₁ := pU'.fst.down.as
  let ψ := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} w₁ w₂ (presheafMap f₁) (presheafMap f₂) eψ
  let pV : CategoricalPullback (w₁.app ⟨op V⟩).toFunctor (w₂.app ⟨op V⟩).toFunctor :=
    (p.app ⟨op V⟩).toFunctor.obj (ptObj (h ≫ πU))
  let hpn : CategoricalPullback.Hom pV
      (((TauCeti.Stack.twoFiberProduct.{u + 1, u} w₁ w₂).map h.op.toLoc).toFunctor.obj pU') :=
    (p.naturality h.op.toLoc).hom.toNatTrans.app (ptObj πU)
  have hpFst : pV.fst = ptObj (h ≫ f1U') := by
    rcases hf : pV.fst with ⟨⟨x⟩⟩
    have h1 : x = h ≫ f1U' := by
      have h2 : pV.fst.down.as = h ≫ f1U' := Discrete.eq_of_hom hpn.fst
      rw [hf] at h2; exact h2
    exact ptObj_eq h1
  have hpSndR : pV.snd = ptObj (h ≫ u2) := by
    rcases hs : pV.snd with ⟨⟨x⟩⟩
    have h1 : x = h ≫ u2 := by
      have h2 : pV.snd.down.as = h ≫ pU'.snd.down.as := Discrete.eq_of_hom hpn.snd
      have h3 : pU'.snd.down.as = u2 := congrArg (fun a => a.down.as) hpU'_snd
      rw [hs, h3] at h2; exact h2
    exact ptObj_eq h1
  have hpSndL : pV.snd = ptObj u2V := hpSndR.trans (ptObj_eq hu2V.symm)
  have hwn : (w₂.app ⟨op V⟩).toFunctor.map
        (((Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B₂)).map h.op.toLoc).toFunctor.map
          (eqToIso hpU'_snd).hom) ≫
      (w₂.naturality h.op.toLoc).hom.toNatTrans.app (ptObj u2) =
    (w₂.naturality h.op.toLoc).hom.toNatTrans.app pU'.snd ≫
      (Q.map h.op.toLoc).toFunctor.map ((w₂.app ⟨op U'⟩).toFunctor.map (eqToIso hpU'_snd).hom) :=
    (w₂.naturality h.op.toLoc).hom.toNatTrans.naturality (eqToIso hpU'_snd).hom
  have hcomb :
      (w₁.app ⟨op V⟩).toFunctor.map (eqToIso hpFst).hom ≫
      (w₁.naturality h.op.toLoc).hom.toNatTrans.app (ptObj f1U') ≫
      (Q.map h.op.toLoc).toFunctor.map
        (((w₁.app ⟨op U'⟩).toFunctor.mapIso (eqToIso rfl) ≪≫ pU'.iso ≪≫
          (w₂.app ⟨op U'⟩).toFunctor.mapIso (eqToIso hpU'_snd)).hom) =
      pV.iso.hom ≫
      (w₂.app ⟨op V⟩).toFunctor.map (eqToIso hpSndR).hom ≫
      (w₂.naturality h.op.toLoc).hom.toNatTrans.app (ptObj u2) := by
    have h1' : (w₁.app ⟨op V⟩).toFunctor.map hpn.fst ≫
        (w₁.naturality h.op.toLoc).hom.toNatTrans.app pU'.fst ≫
        (Q.map h.op.toLoc).toFunctor.map pU'.iso.hom ≫
        (w₂.naturality h.op.toLoc).inv.toNatTrans.app pU'.snd =
        pV.iso.hom ≫ (w₂.app ⟨op V⟩).toFunctor.map hpn.snd := by
      have hw0 := hpn.w
      rw [twoFiberProduct_map_iso_hom w₁ w₂ h pU'] at hw0
      exact hw0
    have h1'' := congrArg (· ≫ (w₂.naturality h.op.toLoc).hom.toNatTrans.app pU'.snd ≫
      (Q.map h.op.toLoc).toFunctor.map
        ((w₂.app ⟨op U'⟩).toFunctor.map (eqToIso hpU'_snd).hom)) h1'
    erw [Category.assoc, Category.assoc, Category.assoc, Category.assoc,
      Cat.Hom.inv_hom_id_toNatTrans_app_assoc] at h1''
    have hiso_hom :
        (((w₁.app ⟨op U'⟩).toFunctor.mapIso (eqToIso (rfl : ptObj f1U' = pU'.fst)) ≪≫
          pU'.iso ≪≫ (w₂.app ⟨op U'⟩).toFunctor.mapIso (eqToIso hpU'_snd)).hom) =
        pU'.iso.hom ≫ (w₂.app ⟨op U'⟩).toFunctor.map (eqToIso hpU'_snd).hom := by
      simp only [Iso.trans_hom, Functor.mapIso_hom, eqToIso_refl, Iso.refl_hom,
        CategoryTheory.Functor.map_id, Category.id_comp]
      rfl
    erw [hiso_hom, CategoryTheory.Functor.map_comp]
    have hfst_sub : hpn.fst = (eqToIso hpFst).hom := by apply Subsingleton.elim
    erw [← hfst_sub, h1'', ← hwn,
      ← Category.assoc ((w₂.app ⟨op V⟩).toFunctor.map hpn.snd),
      ← CategoryTheory.Functor.map_comp]
    exact congrArg (pV.iso.hom ≫ · ≫ (w₂.naturality h.op.toLoc).hom.toNatTrans.app (ptObj u2))
      (congrArg (w₂.app ⟨op V⟩).toFunctor.map (Subsingleton.elim _ _))
  have h23 :
      pV.iso.hom ≫ (w₂.app ⟨op V⟩).toFunctor.map (eqToIso hpSndL).hom =
      (w₁.app ⟨op V⟩).toFunctor.map (eqToIso hpFst).hom ≫
        (((w₁.app ⟨op V⟩).toFunctor.mapIso (eqToIso (ptObj_eq hfst_h)) ≪≫
          TauCeti.Stack.twoFiberProduct.liftIso.{u + 1, u} w₁ w₂ (presheafMap f₁) (presheafMap f₂) eψ ⟨op V⟩ (ptObj gZ) ≪≫
          (w₂.app ⟨op V⟩).toFunctor.mapIso (eqToIso (ptObj_eq hsnd_h))).hom) := by
    have hhπU : ptObj (h ≫ πU) = ptObj gU := ptObj_eq hhπ
    have hc := (((p.app ⟨op V⟩).toFunctor.map (eqToIso hhπU).hom) ≫ isoY.hom).w
    change (w₁.app ⟨op V⟩).toFunctor.map _ ≫
        (((ψ.app ⟨op V⟩).toFunctor.obj (ptObj gZ)).iso.hom) =
      pV.iso.hom ≫ (w₂.app ⟨op V⟩).toFunctor.map _ at hc
    rw [twoFiberProduct_lift_iso_hom] at hc
    simp only [Iso.trans_hom, Functor.mapIso_hom]
    have hfEq : (eqToIso hpFst).hom ≫ (eqToIso (ptObj_eq hfst_h)).hom =
        (((p.app ⟨op V⟩).toFunctor.map (eqToIso hhπU).hom) ≫ isoY.hom).fst := by
      apply Subsingleton.elim
    erw [← Category.assoc ((w₁.app ⟨op V⟩).toFunctor.map _), ← CategoryTheory.Functor.map_comp,
      hfEq, ← Category.assoc, hc, Category.assoc, ← CategoryTheory.Functor.map_comp]
    congr 2; apply Subsingleton.elim
  apply (cancel_epi ((w₁.app ⟨op V⟩).toFunctor.map (eqToIso hpFst).hom)).mp
  have hEq2 : (eqToIso hpSndR).hom = (eqToIso hpSndL).hom ≫ (eqToIso (ptObj_eq hu2V)).hom := by
    apply Subsingleton.elim
  erw [hcomb, hEq2, CategoryTheory.Functor.map_comp, ← Category.assoc, ← Category.assoc, h23,
    Category.assoc, Category.assoc]

/-- Generic-in-`Q` construction of a `SpaceRep p ψ` represented by `U' = pullback u f₂b`
from a commuting 2-isomorphism `eLift` and uniqueness of the lift `h ≫ φ = gZ`. -/
private theorem twoFiberProduct_spaceRep_of_lift {B₁ B₂ E₂ U Z : Scheme.{u}}
    {Q : LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (w₁ : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B₁) ⟶ Q)
    (w₂ : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B₂) ⟶ Q)
    (p : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U) ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} w₁ w₂)
    (f₁ : Z ⟶ B₁) (f₂a : Z ⟶ E₂) (f₂b : E₂ ⟶ B₂)
    (eψ : presheafMap f₁ ≫ w₁ ≅ presheafMap (f₂a ≫ f₂b) ≫ w₂)
    (u : U ⟶ B₂)
    (hp_snd_eq : ∀ {V : Scheme.{u}} (gU : V ⟶ U),
      (((p.app ⟨op V⟩).toFunctor.obj (ptObj gU)).snd).down.as = gU ≫ u)
    (φ : pullback u f₂b ⟶ Z)
    (hφ₂ : φ ≫ f₂a = pullback.snd u f₂b)
    (eLift : presheafMap (pullback.fst u f₂b) ≫ p ≅
      presheafMap φ ≫ TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} w₁ w₂
        (presheafMap f₁) (presheafMap (f₂a ≫ f₂b)) eψ)
    (hφ_of_iso : ∀ {V : Scheme.{u}} (gU : V ⟶ U) (gZ : V ⟶ Z),
      ((p.app ⟨op V⟩).toFunctor.obj (ptObj gU) ≅
        ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} w₁ w₂
          (presheafMap f₁) (presheafMap (f₂a ≫ f₂b)) eψ).app ⟨op V⟩).toFunctor.obj (ptObj gZ)) →
      ∀ (h : V ⟶ pullback u f₂b),
      h ≫ pullback.fst u f₂b = gU → h ≫ pullback.snd u f₂b = gZ ≫ f₂a →
      h ≫ ((p.app ⟨op (pullback u f₂b)⟩).toFunctor.obj (ptObj (pullback.fst u f₂b))).fst.down.as =
        gZ ≫ f₁ →
      h ≫ φ = gZ) :
    ∃ (R : SpaceRep p (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} w₁ w₂
        (presheafMap f₁) (presheafMap (f₂a ≫ f₂b)) eψ)),
      ∃ (eS : R.space ≅ yoneda.obj (pullback u f₂b)), eS.hom ≫ yoneda.map φ = R.toBase := by
  let U' := pullback u f₂b
  let πU : U' ⟶ U := pullback.fst u f₂b
  let u' : U' ⟶ E₂ := pullback.snd u f₂b
  let ψ := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} w₁ w₂
    (presheafMap f₁) (presheafMap (f₂a ≫ f₂b)) eψ
  let pU' := (p.app ⟨op U'⟩).toFunctor.obj (ptObj πU)
  let E_U' : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U') ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} p ψ :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} p ψ (presheafMap πU) (presheafMap φ) eLift
  have hE_U'_equiv : ∀ V : Scheme.{u}ᵒᵖ, (E_U'.app ⟨V⟩).toFunctor.IsEquivalence := by
    rintro ⟨V⟩
    have hCatThin : ∀ {X₀ Y₀ : CategoricalPullback (w₁.app ⟨op V⟩).toFunctor (w₂.app ⟨op V⟩).toFunctor},
        Subsingleton (X₀ ⟶ Y₀) := fun {X₀ Y₀} =>
      ⟨fun m₁ m₂ => CategoricalPullback.hom_ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩
    have hPullThin : ∀ {X₀ Y₀ : CategoricalPullback (p.app ⟨op V⟩).toFunctor (ψ.app ⟨op V⟩).toFunctor},
        Subsingleton (X₀ ⟶ Y₀) := fun {X₀ Y₀} =>
      ⟨fun m₁ m₂ => CategoricalPullback.hom_ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩
    have hFull : (E_U'.app ⟨op V⟩).toFunctor.Full := by
      refine ⟨fun {x y} m => ?_⟩
      rcases x with ⟨⟨h₁⟩⟩
      rcases y with ⟨⟨h₂⟩⟩
      have hπeq : h₁ ≫ πU = h₂ ≫ πU := Discrete.eq_of_hom m.fst
      have hφeq : h₁ ≫ φ = h₂ ≫ φ := Discrete.eq_of_hom m.snd
      have hu'eq : h₁ ≫ u' = h₂ ≫ u' := by
        change h₁ ≫ pullback.snd u f₂b = h₂ ≫ pullback.snd u f₂b
        rw [← hφ₂, ← Category.assoc, hφeq, Category.assoc]
      have heq : h₁ = h₂ := pullback.hom_ext hπeq hu'eq
      subst heq
      exact ⟨𝟙 _, (hPullThin).elim _ _⟩
    have hFaith : (E_U'.app ⟨op V⟩).toFunctor.Faithful :=
      ⟨fun {x y} f₁ f₂ _ => by cases f₁; cases f₂; rfl⟩
    have hEssSurj : (E_U'.app ⟨op V⟩).toFunctor.EssSurj := by
      refine ⟨fun Y₀ => ?_⟩
      rcases Y₀ with ⟨⟨⟨gU⟩⟩, ⟨⟨gZ⟩⟩, isoY⟩
      have hcomm : gU ≫ u = (gZ ≫ f₂a) ≫ f₂b := by
        have h1 := hp_snd_eq gU
        have h2 : (((p.app ⟨op V⟩).toFunctor.obj (ptObj gU)).snd).down.as =
            (((ψ.app ⟨op V⟩).toFunctor.obj (ptObj gZ)).snd).down.as :=
          Discrete.eq_of_hom isoY.hom.snd
        have h3 : (((ψ.app ⟨op V⟩).toFunctor.obj (ptObj gZ)).snd).down.as = gZ ≫ f₂a ≫ f₂b := rfl
        rw [← h1, h2, h3, Category.assoc]
      let h : V ⟶ U' := pullback.lift gU (gZ ≫ f₂a) hcomm
      have hhπ : h ≫ πU = gU := pullback.lift_fst _ _ _
      have hhu' : h ≫ u' = gZ ≫ f₂a := pullback.lift_snd _ _ _
      have hfst_h : h ≫ pU'.fst.down.as = gZ ≫ f₁ := by
        have hfst_g : (((p.app ⟨op V⟩).toFunctor.obj (ptObj gU)).fst).down.as = gZ ≫ f₁ :=
          Discrete.eq_of_hom isoY.hom.fst
        have hpn : CategoricalPullback.Hom ((p.app ⟨op V⟩).toFunctor.obj (ptObj (h ≫ πU)))
            (((TauCeti.Stack.twoFiberProduct.{u + 1, u} w₁ w₂).map h.op.toLoc).toFunctor.obj pU') :=
          (p.naturality h.op.toLoc).hom.toNatTrans.app (ptObj πU)
        have h1 : (((p.app ⟨op V⟩).toFunctor.obj (ptObj (h ≫ πU))).fst).down.as =
            ((((TauCeti.Stack.twoFiberProduct.{u + 1, u} w₁ w₂).map h.op.toLoc).toFunctor.obj pU').fst).down.as :=
          Discrete.eq_of_hom hpn.fst
        rw [hhπ, hfst_g] at h1
        exact h1.symm
      have hhφ : h ≫ φ = gZ := hφ_of_iso gU gZ isoY h hhπ hhu' hfst_h
      refine ⟨ptObj h, ⟨CategoricalPullback.mkIso (eqToIso (ptObj_eq hhπ))
        (eqToIso (ptObj_eq hhφ)) ((hCatThin).elim _ _)⟩⟩
    exact ⟨hFaith, hFull, hEssSurj⟩
  let R_U' : SpaceRep p ψ :=
    { space := yoneda.obj U'
      isAlgebraicSpace := Spaces.IsAlgebraicSpace.yoneda_obj U'
      equiv := fun V => (E_U'.app ⟨V⟩).toFunctor
      isEquivalence := hE_U'_equiv
      naturality := fun u0 => Cat.Hom.toNatIso (E_U'.naturality u0.toLoc) }
  have hRU'_toBase : R_U'.toBase = yoneda.map φ := by
    ext V h
    rfl
  exact ⟨R_U', Iso.refl _, (Category.id_comp _).trans hRU'_toBase.symm⟩

/-- Abstract pullback representation of `h_U ×_{h_{B₁} ×_Q h_{B₂}} h_{E₁ ×_{S₀} E₂}` by
`U ×_{B₂} E₂` for any pseudofunctor `Q` equipped with a natural injective extraction oracle.
Kept completely generic in `Q` so `whnf` and the kernel never unfold `sliceExtension`. -/
private theorem abstract_pullback_spaceRep {S₀ B₁ B₂ E₁ E₂ U : Scheme.{u}}
    {Q : LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (w₁ : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B₁) ⟶ Q)
    (w₂ : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B₂) ⟶ Q)
    (π₁ : E₁ ⟶ B₁) (π₂ : E₂ ⟶ B₂) (hE₁ : E₁ ⟶ S₀) (hE₂ : E₂ ⟶ S₀)
    (extract : ∀ {V : Scheme.{u}} (f1 : V ⟶ B₁) (f2 : V ⟶ E₂),
      ((w₁.app ⟨op V⟩).toFunctor.obj (ptObj f1) ≅
        (w₂.app ⟨op V⟩).toFunctor.obj (ptObj (f2 ≫ π₂))) → (V ⟶ E₁))
    (hextract_hom : ∀ {V : Scheme.{u}} (f1 : V ⟶ B₁) (f2 : V ⟶ E₂)
      (i : (w₁.app ⟨op V⟩).toFunctor.obj (ptObj f1) ≅
        (w₂.app ⟨op V⟩).toFunctor.obj (ptObj (f2 ≫ π₂))),
      extract f1 f2 i ≫ hE₁ = f2 ≫ hE₂)
    (hextract_pi : ∀ {V : Scheme.{u}} (f1 : V ⟶ B₁) (f2 : V ⟶ E₂)
      (i : (w₁.app ⟨op V⟩).toFunctor.obj (ptObj f1) ≅
        (w₂.app ⟨op V⟩).toFunctor.obj (ptObj (f2 ≫ π₂))),
      extract f1 f2 i ≫ π₁ = f1)
    (hextract_congr : ∀ {V : Scheme.{u}} {f1 f1' : V ⟶ B₁} {f2 f2' : V ⟶ E₂}
      (h1 : f1 = f1') (h2 : f2 = f2')
      (i : (w₁.app ⟨op V⟩).toFunctor.obj (ptObj f1) ≅
        (w₂.app ⟨op V⟩).toFunctor.obj (ptObj (f2 ≫ π₂)))
      (i' : (w₁.app ⟨op V⟩).toFunctor.obj (ptObj f1') ≅
        (w₂.app ⟨op V⟩).toFunctor.obj (ptObj (f2' ≫ π₂))),
      i.hom = (w₁.app ⟨op V⟩).toFunctor.map (eqToIso (ptObj_eq h1)).hom ≫
        i'.hom ≫
        (w₂.app ⟨op V⟩).toFunctor.map (eqToIso (ptObj_eq (congrArg (· ≫ π₂) h2.symm))).hom →
      extract f1 f2 i = extract f1' f2' i')
    (hextract_inj : ∀ {V : Scheme.{u}} (f1 : V ⟶ B₁) (f2 : V ⟶ E₂)
      (i₁ i₂ : (w₁.app ⟨op V⟩).toFunctor.obj (ptObj f1) ≅
        (w₂.app ⟨op V⟩).toFunctor.obj (ptObj (f2 ≫ π₂))),
      extract f1 f2 i₁ = extract f1 f2 i₂ → i₁ = i₂)
    (hextract_nat : ∀ {V' V : Scheme.{u}} (g : V' ⟶ V) (f1 : V ⟶ B₁) (f2 : V ⟶ E₂)
      (i : (w₁.app ⟨op V⟩).toFunctor.obj (ptObj f1) ≅
        (w₂.app ⟨op V⟩).toFunctor.obj (ptObj (f2 ≫ π₂)))
      (i' : (w₁.app ⟨op V'⟩).toFunctor.obj (ptObj (g ≫ f1)) ≅
        (w₂.app ⟨op V'⟩).toFunctor.obj (ptObj ((g ≫ f2) ≫ π₂))),
      (Pseudofunctor.CoGrothendieck.ι Q V').map i'.inv ≫
          (Pseudofunctor.CoGrothendieck.map w₁).map
            (⟨g, 𝟙 (ptObj (g ≫ f1))⟩ :
              (⟨V', ptObj (g ≫ f1)⟩ :
                (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B₁)).CoGrothendieck) ⟶
                ⟨V, ptObj f1⟩) =
        (Pseudofunctor.CoGrothendieck.map w₂).map
            (⟨g, eqToHom (ptObj_eq (Category.assoc g f2 π₂))⟩ :
              (⟨V', ptObj ((g ≫ f2) ≫ π₂)⟩ :
                (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B₂)).CoGrothendieck) ⟶
                ⟨V, ptObj (f2 ≫ π₂)⟩) ≫
          (Pseudofunctor.CoGrothendieck.ι Q V).map i.inv →
      extract (g ≫ f1) (g ≫ f2) i' = g ≫ extract f1 f2 i)
    (eRaw : (w₁.app ⟨op (pullback hE₁ hE₂)⟩).toFunctor.obj
        (ptObj (pullback.fst hE₁ hE₂ ≫ π₁)) ≅
      (w₂.app ⟨op (pullback hE₁ hE₂)⟩).toFunctor.obj
        (ptObj (pullback.snd hE₁ hE₂ ≫ π₂)))
    (hextract_eRaw : extract (pullback.fst hE₁ hE₂ ≫ π₁) (pullback.snd hE₁ hE₂) eRaw =
      pullback.fst hE₁ hE₂)
    (p : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U) ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} w₁ w₂) :
    let u : U ⟶ B₂ := yoneda.preimage (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj B₂)
      (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} w₁ w₂)))
    let Z : Scheme.{u} := pullback hE₁ hE₂
    let U' : Scheme.{u} := pullback u π₂
    ∃ (ψ : Pseudofunctor.StrongTrans (schemeStack Z).toSchPseudofunctor
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} w₁ w₂))
      (φ : U' ⟶ Z) (R : SpaceRep p ψ),
      φ ≫ pullback.snd hE₁ hE₂ = pullback.snd u π₂ ∧
      ∃ (eS : R.space ≅ yoneda.obj U'), eS.hom ≫ yoneda.map φ = R.toBase := by
  intro u Z U'
  let pr₁ : Z ⟶ E₁ := pullback.fst hE₁ hE₂
  let pr₂ : Z ⟶ E₂ := pullback.snd hE₁ hE₂
  let πU : U' ⟶ U := pullback.fst u π₂
  let u' : U' ⟶ E₂ := pullback.snd u π₂
  let ψ₁ := presheafMap (pr₁ ≫ π₁)
  let ψ₂ := presheafMap (pr₂ ≫ π₂)
  have hId1 : ptObj (𝟙 Z ≫ pr₁ ≫ π₁) = ptObj (pr₁ ≫ π₁) := ptObj_eq (Category.id_comp _)
  have hId2 : ptObj (𝟙 Z ≫ pr₂ ≫ π₂) = ptObj (pr₂ ≫ π₂) := ptObj_eq (Category.id_comp _)
  let αZ : ((ψ₁ ≫ w₁).app ⟨op Z⟩).toFunctor.obj (ptObj (𝟙 Z)) ≅
      ((ψ₂ ≫ w₂).app ⟨op Z⟩).toFunctor.obj (ptObj (𝟙 Z)) :=
    (w₁.app ⟨op Z⟩).toFunctor.mapIso (eqToIso hId1) ≪≫ eRaw ≪≫
      (w₂.app ⟨op Z⟩).toFunctor.mapIso (eqToIso hId2.symm)
  let eψ : ψ₁ ≫ w₁ ≅ ψ₂ ≫ w₂ := schemeStack_strongTrans_iso_of_id (ψ₁ ≫ w₁) (ψ₂ ≫ w₂) αZ
  have heId : (TauCeti.Stack.twoFiberProduct.liftIso.{u + 1, u} w₁ w₂ ψ₁ ψ₂ eψ ⟨op Z⟩ (ptObj (𝟙 Z))).hom =
      (w₁.app ⟨op Z⟩).toFunctor.map (eqToIso hId1).hom ≫ eRaw.hom ≫
        (w₂.app ⟨op Z⟩).toFunctor.map (eqToIso hId2.symm).hom := by
    rw [twoFiberProduct_liftIso_hom]
    exact schemeStack_strongTrans_iso_of_id_app_id (ψ₁ ≫ w₁) (ψ₂ ≫ w₂) αZ
  have hextract_psi : ∀ {V : Scheme.{u}} (g : V ⟶ Z),
      extract (g ≫ pr₁ ≫ π₁) (g ≫ pr₂)
        (TauCeti.Stack.twoFiberProduct.liftIso.{u + 1, u} w₁ w₂ ψ₁ ψ₂ eψ ⟨op V⟩ (ptObj g) ≪≫
          (w₂.app ⟨op V⟩).toFunctor.mapIso (eqToIso (ptObj_eq (Category.assoc g pr₂ π₂).symm))) =
        g ≫ pr₁ := by
    intro V g
    have hNat := presheaf_liftIso_nat w₁ w₂ (pr₁ ≫ π₁) pr₂ π₂ eψ eRaw heId g
    have h1 := hextract_nat g (pr₁ ≫ π₁) pr₂ eRaw _ hNat
    exact h1.trans (congrArg (g ≫ ·) hextract_eRaw)
  let ψ : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj Z) ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} w₁ w₂ :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} w₁ w₂ ψ₁ ψ₂ eψ
  have hp_snd_eq : ∀ {V : Scheme.{u}} (gU : V ⟶ U),
      (((p.app ⟨op V⟩).toFunctor.obj (ptObj gU)).snd).down.as = gU ≫ u := by
    intro V gU
    have hpre : yoneda.map u = homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj B₂)
        (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} w₁ w₂)) :=
      yoneda.map_preimage _
    exact (congrArg (fun f => f.app (op V) gU) hpre).symm
  let pU' := (p.app ⟨op U'⟩).toFunctor.obj (ptObj πU)
  let f1U' : U' ⟶ B₁ := pU'.fst.down.as
  have hpU'_snd : pU'.snd = ptObj (u' ≫ π₂) := by
    rcases hpSnd : pU'.snd with ⟨⟨hW0⟩⟩
    have h1 : hW0 = πU ≫ u := by
      have := hp_snd_eq πU
      rw [hpSnd] at this
      exact this
    have h2 : πU ≫ u = u' ≫ π₂ := pullback.condition
    exact ptObj_eq (h1.trans h2)
  let isoU' : (w₁.app ⟨op U'⟩).toFunctor.obj (ptObj f1U') ≅
      (w₂.app ⟨op U'⟩).toFunctor.obj (ptObj (u' ≫ π₂)) :=
    (w₁.app ⟨op U'⟩).toFunctor.mapIso (eqToIso rfl) ≪≫
      pU'.iso ≪≫
      (w₂.app ⟨op U'⟩).toFunctor.mapIso (eqToIso hpU'_snd)
  let φ₁ : U' ⟶ E₁ := extract f1U' u' isoU'
  let φ : U' ⟶ Z := pullback.lift φ₁ u' (hextract_hom f1U' u' isoU')
  have hφ₁ : φ ≫ pr₁ = φ₁ := pullback.lift_fst _ _ _
  have hφ₂ : φ ≫ pr₂ = u' := pullback.lift_snd _ _ _
  have hf1_eq : f1U' = φ ≫ pr₁ ≫ π₁ := by
    rw [← Category.assoc, hφ₁, hextract_pi f1U' u' isoU']
  let eRight : (w₁.app ⟨op U'⟩).toFunctor.obj (ptObj f1U') ≅
      (w₂.app ⟨op U'⟩).toFunctor.obj (ptObj (u' ≫ π₂)) :=
    (w₁.app ⟨op U'⟩).toFunctor.mapIso (eqToIso (ptObj_eq hf1_eq)) ≪≫
      (TauCeti.Stack.twoFiberProduct.liftIso.{u + 1, u} w₁ w₂ ψ₁ ψ₂ eψ ⟨op U'⟩ (ptObj φ) ≪≫
        (w₂.app ⟨op U'⟩).toFunctor.mapIso (eqToIso (ptObj_eq (Category.assoc φ pr₂ π₂).symm))) ≪≫
      (w₂.app ⟨op U'⟩).toFunctor.mapIso (eqToIso (ptObj_eq (congrArg (· ≫ π₂) hφ₂)))
  have heRight_ex : extract f1U' u' eRight = φ₁ := by
    have hTr := hextract_congr hf1_eq hφ₂.symm eRight
      (TauCeti.Stack.twoFiberProduct.liftIso.{u + 1, u} w₁ w₂ ψ₁ ψ₂ eψ ⟨op U'⟩ (ptObj φ) ≪≫
        (w₂.app ⟨op U'⟩).toFunctor.mapIso (eqToIso (ptObj_eq (Category.assoc φ pr₂ π₂).symm)))
      (by simp only [eRight, Iso.trans_hom, Functor.mapIso_hom])
    rw [hTr, hextract_psi φ, hφ₁]
  have hiso : isoU'.hom = eRight.hom :=
    congrArg Iso.hom (hextract_inj f1U' u' isoU' eRight heRight_ex.symm)
  let eLift : presheafMap πU ≫ p ≅ presheafMap φ ≫ ψ :=
    (twoFiberProduct_presheaf_liftIso_exists w₁ w₂ p (pr₁ ≫ π₁) pr₂ π₂ eψ
      πU φ u' hpU'_snd hf1_eq hφ₂ hiso).some
  obtain ⟨R_U', eS, heS⟩ := twoFiberProduct_spaceRep_of_lift w₁ w₂ p (pr₁ ≫ π₁) pr₂ π₂
    eψ u hp_snd_eq φ hφ₂ eLift (by
      intro V gU gZ isoY h hhπ hhu' hfst_h
      apply pullback.hom_ext
      · rw [Category.assoc, hφ₁]
        let e_gZ : (w₁.app ⟨op V⟩).toFunctor.obj (ptObj (gZ ≫ pr₁ ≫ π₁)) ≅
            (w₂.app ⟨op V⟩).toFunctor.obj (ptObj ((gZ ≫ pr₂) ≫ π₂)) :=
          TauCeti.Stack.twoFiberProduct.liftIso.{u + 1, u} w₁ w₂ ψ₁ ψ₂ eψ ⟨op V⟩ (ptObj gZ) ≪≫
            (w₂.app ⟨op V⟩).toFunctor.mapIso
              (eqToIso (ptObj_eq (Category.assoc gZ pr₂ π₂).symm))
        have hsnd_h : gZ ≫ pr₂ ≫ π₂ = (h ≫ u') ≫ π₂ := by
          rw [← Category.assoc, hhu']
        let e_h : (w₁.app ⟨op V⟩).toFunctor.obj (ptObj (h ≫ f1U')) ≅
            (w₂.app ⟨op V⟩).toFunctor.obj (ptObj ((h ≫ u') ≫ π₂)) :=
          (w₁.app ⟨op V⟩).toFunctor.mapIso (eqToIso (ptObj_eq hfst_h)) ≪≫
            TauCeti.Stack.twoFiberProduct.liftIso.{u + 1, u} w₁ w₂
              (presheafMap (pr₁ ≫ π₁)) (presheafMap (pr₂ ≫ π₂)) eψ ⟨op V⟩ (ptObj gZ) ≪≫
            (w₂.app ⟨op V⟩).toFunctor.mapIso (eqToIso (ptObj_eq hsnd_h))
        have heh_nat := twoFiberProduct_pullback_nat w₁ w₂ p (pr₁ ≫ π₁) (pr₂ ≫ π₂)
          eψ πU (u' ≫ π₂) h gU gZ hhπ hpU'_snd isoY ((h ≫ u') ≫ π₂)
          (Category.assoc h u' π₂) hfst_h hsnd_h isoU' rfl e_h rfl
        have hNat := hextract_nat h f1U' u' isoU' e_h heh_nat
        rw [← hNat]
        have hTr : extract (h ≫ f1U') (h ≫ u') e_h =
            extract (gZ ≫ pr₁ ≫ π₁) (gZ ≫ pr₂) e_gZ := by
          refine hextract_congr hfst_h hhu' e_h e_gZ ?_
          dsimp only [e_h, e_gZ, Iso.trans_hom, Functor.mapIso_hom]
          refine congrArg ((w₁.app ⟨op V⟩).toFunctor.map (eqToIso (ptObj_eq hfst_h)).hom ≫ ·) ?_
          exact ((Category.assoc _ _ _).trans
            (congrArg ((TauCeti.Stack.twoFiberProduct.liftIso.{u + 1, u} w₁ w₂ ψ₁ ψ₂ eψ ⟨op V⟩ (ptObj gZ)).hom ≫ ·)
              ((CategoryTheory.Functor.map_comp _ _ _).symm.trans
                (congrArg (w₂.app ⟨op V⟩).toFunctor.map (Subsingleton.elim _ _))))).symm
        rw [hTr]
        exact hextract_psi gZ
      · rw [Category.assoc, hφ₂, hhu'])
  exact ⟨ψ, φ, R_U', hφ₂, eS, heS⟩

/-- Underlying `F.CoGrothendieck` object of a point in `(sliceExtension F).obj ⟨op V⟩`. -/
private def seObj {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}} {V : Scheme.{u}}
    (a : (sliceExtension F).obj ⟨op V⟩) : F.CoGrothendieck := a.1

/-- The base equality `(seObj a).base.left = V` for `a : (sliceExtension F).obj ⟨op V⟩`. -/
private lemma seEq {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}} {V : Scheme.{u}}
    (a : (sliceExtension F).obj ⟨op V⟩) : (seObj a).base.left = V := a.2

/-- Underlying `F.CoGrothendieck` morphism of a morphism in `(sliceExtension F).obj ⟨op V⟩`. -/
private def seHom {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}} {V : Scheme.{u}}
    {a b : (sliceExtension F).obj ⟨op V⟩} (f : a ⟶ b) : seObj a ⟶ seObj b := f.1

private lemma seHom_lift {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}} {V : Scheme.{u}}
    {a b : (sliceExtension F).obj ⟨op V⟩} (f : a ⟶ b) :
    (totalProj F).IsHomLift (𝟙 V) (seHom f) := f.2

/-- Action of `sliceExtensionTotalComparison F` typed with `seObj` endpoints. -/
private def seMap {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {x y : (sliceExtension F).CoGrothendieck} (k : x ⟶ y) :
    seObj x.fiber ⟶ seObj y.fiber :=
  (sliceExtensionTotalComparison F).map k

private lemma seMap_comp {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {x y z : (sliceExtension F).CoGrothendieck} (k₁ : x ⟶ y) (k₂ : y ⟶ z) :
    seMap (k₁ ≫ k₂) = seMap k₁ ≫ seMap k₂ :=
  CategoryTheory.Functor.map_comp (sliceExtensionTotalComparison F) k₁ k₂

private lemma seMap_vertical {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {V : Scheme.{u}} {a b : (sliceExtension F).obj ⟨op V⟩} (f : a ⟶ b) :
    seMap ((Pseudofunctor.CoGrothendieck.ι (sliceExtension F) V).map f) = seHom f :=
  sliceExtensionTotalComparison_map_vertical F f

/-- The base morphism of `seMap k` on underlying schemes is `k.base` conjugated by the fibre equalities. -/
private lemma sliceExtensionTotalComparison_base_left
    (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    {x y : (sliceExtension F).CoGrothendieck} (k : x ⟶ y) :
    (seMap k).base.left =
      eqToHom (seEq x.fiber) ≫ k.base ≫ eqToHom (seEq y.fiber).symm := by
  have hnat : (seMap k).base.left ≫ eqToHom (seEq y.fiber) =
      eqToHom (seEq x.fiber) ≫ k.base :=
    (sliceExtensionTotalComparisonProjection F).hom.naturality k
  calc (seMap k).base.left
      = (seMap k).base.left ≫ (eqToHom (seEq y.fiber) ≫ eqToHom (seEq y.fiber).symm) := by
        rw [eqToHom_trans, eqToHom_refl, Category.comp_id]
    _ = ((seMap k).base.left ≫ eqToHom (seEq y.fiber)) ≫ eqToHom (seEq y.fiber).symm :=
        (Category.assoc _ _ _).symm
    _ = (eqToHom (seEq x.fiber) ≫ k.base) ≫ eqToHom (seEq y.fiber).symm := by rw [hnat]
    _ = eqToHom (seEq x.fiber) ≫ k.base ≫ eqToHom (seEq y.fiber).symm := Category.assoc _ _ _

/-- Action of `sliceExtensionTotalComparison F ∘ CoGrothendieck.map w` typed directly with
`seObj ((w.app ⟨op x.base⟩).toFunctor.obj x.fiber)` endpoints. -/
private def seMapW {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {P : LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (w : P ⟶ sliceExtension F) {x y : P.CoGrothendieck} (k : x ⟶ y) :
    seObj ((w.app ⟨op x.base⟩).toFunctor.obj x.fiber) ⟶
      seObj ((w.app ⟨op y.base⟩).toFunctor.obj y.fiber) :=
  seMap ((Pseudofunctor.CoGrothendieck.map w).map k)

private lemma seMapW_comp {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {P : LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (w : P ⟶ sliceExtension F) {x y z : P.CoGrothendieck} (k₁ : x ⟶ y) (k₂ : y ⟶ z) :
    seMapW w (k₁ ≫ k₂) = seMapW w k₁ ≫ seMapW w k₂ :=
  (congrArg seMap (CategoryTheory.Functor.map_comp _ k₁ k₂)).trans (seMap_comp _ _)

private lemma seMapW_base_left {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {P : LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (w : P ⟶ sliceExtension F) {x y : P.CoGrothendieck} (k : x ⟶ y) :
    (seMapW w k).base.left =
      eqToHom (seEq ((w.app ⟨op x.base⟩).toFunctor.obj x.fiber)) ≫ k.base ≫
        eqToHom (seEq ((w.app ⟨op y.base⟩).toFunctor.obj y.fiber)).symm :=
  sliceExtensionTotalComparison_base_left F ((Pseudofunctor.CoGrothendieck.map w).map k)

/-- Transport a CoGrothendieck square in `(sliceExtension F).CoGrothendieck` to `F.CoGrothendieck`
(generic in `F` so `erw` never unfolds `quotientSlice`). -/
private lemma seMap_square_of_coGroth {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {B₁ B₂ V' V : Scheme.{u}}
    (w₁ : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B₁) ⟶ sliceExtension F)
    (w₂ : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B₂) ⟶ sliceExtension F)
    (g : V' ⟶ V) (f1 : V ⟶ B₁) (f2 : V ⟶ B₂) (f2' : V' ⟶ B₂) (hf2 : f2' = g ≫ f2)
    (i : (w₁.app ⟨op V⟩).toFunctor.obj (ptObj f1) ≅ (w₂.app ⟨op V⟩).toFunctor.obj (ptObj f2))
    (i' : (w₁.app ⟨op V'⟩).toFunctor.obj (ptObj (g ≫ f1)) ≅ (w₂.app ⟨op V'⟩).toFunctor.obj (ptObj f2'))
    (hCoG : (Pseudofunctor.CoGrothendieck.ι (sliceExtension F) V').map i'.inv ≫
        (Pseudofunctor.CoGrothendieck.map w₁).map
          (⟨g, 𝟙 (ptObj (g ≫ f1))⟩ :
            (⟨V', ptObj (g ≫ f1)⟩ :
              (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B₁)).CoGrothendieck) ⟶
              ⟨V, ptObj f1⟩) =
      (Pseudofunctor.CoGrothendieck.map w₂).map
          (⟨g, eqToHom (ptObj_eq hf2)⟩ :
            (⟨V', ptObj f2'⟩ :
              (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B₂)).CoGrothendieck) ⟶
              ⟨V, ptObj f2⟩) ≫
        (Pseudofunctor.CoGrothendieck.ι (sliceExtension F) V).map i.inv) :
    seHom i'.inv ≫
        seMapW w₁ (⟨g, 𝟙 (ptObj (g ≫ f1))⟩ :
          (⟨V', ptObj (g ≫ f1)⟩ :
            (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B₁)).CoGrothendieck) ⟶
            ⟨V, ptObj f1⟩) =
      seMapW w₂ (⟨g, eqToHom (ptObj_eq hf2)⟩ :
          (⟨V', ptObj f2'⟩ :
            (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B₂)).CoGrothendieck) ⟶
            ⟨V, ptObj f2⟩) ≫
        seHom i.inv := by
  let k1 : (⟨V', (w₁.app ⟨op V'⟩).toFunctor.obj (ptObj (g ≫ f1))⟩ : (sliceExtension F).CoGrothendieck) ⟶
      ⟨V, (w₁.app ⟨op V⟩).toFunctor.obj (ptObj f1)⟩ :=
    (Pseudofunctor.CoGrothendieck.map w₁).map
      (⟨g, 𝟙 (ptObj (g ≫ f1))⟩ :
        (⟨V', ptObj (g ≫ f1)⟩ :
          (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B₁)).CoGrothendieck) ⟶
          ⟨V, ptObj f1⟩)
  let k2 : (⟨V', (w₂.app ⟨op V'⟩).toFunctor.obj (ptObj f2')⟩ : (sliceExtension F).CoGrothendieck) ⟶
      ⟨V, (w₂.app ⟨op V⟩).toFunctor.obj (ptObj f2)⟩ :=
    (Pseudofunctor.CoGrothendieck.map w₂).map
      (⟨g, eqToHom (ptObj_eq hf2)⟩ :
        (⟨V', ptObj f2'⟩ :
          (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B₂)).CoGrothendieck) ⟶
          ⟨V, ptObj f2⟩)
  have hL : seMap ((Pseudofunctor.CoGrothendieck.ι (sliceExtension F) V').map i'.inv ≫ k1) =
      seHom i'.inv ≫ seMap k1 :=
    (seMap_comp ((Pseudofunctor.CoGrothendieck.ι (sliceExtension F) V').map i'.inv) k1).trans
      (congrArg (· ≫ seMap k1) (seMap_vertical i'.inv))
  have hR : seMap (k2 ≫ (Pseudofunctor.CoGrothendieck.ι (sliceExtension F) V).map i.inv) =
      seMap k2 ≫ seHom i.inv :=
    (seMap_comp k2 ((Pseudofunctor.CoGrothendieck.ι (sliceExtension F) V).map i.inv)).trans
      (congrArg (seMap k2 ≫ ·) (seMap_vertical i.inv))
  exact hL.symm.trans ((congrArg seMap hCoG).trans hR)

/-- Underlying `QuotientStackObj` of a point in `(sliceExtension (quotientSlice G.X Point)).obj ⟨op V⟩`. -/
private def qObj {G : Grp (Over S)} {V : Scheme.{u}}
    (a : (sliceExtension (quotientSlice G.X Point)).obj ⟨op V⟩) :
    QuotientStackObj G.X Point (seObj a).base := (seObj a).fiber

/-- Total-space morphism induced by a morphism between `seObj`s, typed with `qObj` endpoints. -/
private def qMap {G : Grp (Over S)} {V W : Scheme.{u}}
    {a : (sliceExtension (quotientSlice G.X Point)).obj ⟨op V⟩}
    {b : (sliceExtension (quotientSlice G.X Point)).obj ⟨op W⟩}
    (k : seObj a ⟶ seObj b) : (qObj a).E ⟶ (qObj b).E :=
  ((torsorTotalSpace G).map k).hom

private lemma qMap_comp {G : Grp (Over S)} {V W Z : Scheme.{u}}
    {a : (sliceExtension (quotientSlice G.X Point)).obj ⟨op V⟩}
    {b : (sliceExtension (quotientSlice G.X Point)).obj ⟨op W⟩}
    {c : (sliceExtension (quotientSlice G.X Point)).obj ⟨op Z⟩}
    (k₁ : seObj a ⟶ seObj b) (k₂ : seObj b ⟶ seObj c) :
    qMap (k₁ ≫ k₂) = qMap k₁ ≫ qMap k₂ := by
  change ((torsorTotalSpace G).map (k₁ ≫ k₂)).hom = _
  rw [CategoryTheory.Functor.map_comp]; rfl

private lemma qMap_isPullback {G : Grp (Over S)} {V W : Scheme.{u}}
    {a : (sliceExtension (quotientSlice G.X Point)).obj ⟨op V⟩}
    {b : (sliceExtension (quotientSlice G.X Point)).obj ⟨op W⟩}
    (k : seObj a ⟶ seObj b) :
    IsPullback (qMap k) (qObj a).π (qObj b).π k.base :=
  torsorTotalSpace_isPullback (G := G) k

/-- Embed a `QuotientStackObj` over `B₀` into `(sliceExtension (quotientSlice G.X Point)).obj ⟨op B₀.left⟩`. -/
private def qsMk {G : Grp (Over S)} {B₀ : Over S} (Q₀ : QuotientStackObj G.X Point B₀) :
    (sliceExtension (quotientSlice G.X Point)).obj ⟨op B₀.left⟩ :=
  SliceExtension.mk (F := quotientSlice G.X Point) B₀.hom Q₀

/-- Base morphism to `B₀` from a `CoGrothendieck` morphism targeting `seObj (qsMk Q₀)`. -/
private def qsToBase {G : Grp (Over S)} {B₀ : Over S} {Q₀ : QuotientStackObj G.X Point B₀}
    {V : Scheme.{u}} {a : (sliceExtension (quotientSlice G.X Point)).obj ⟨op V⟩}
    (k : seObj a ⟶ seObj (qsMk Q₀)) : (seObj a).base ⟶ B₀ := k.base

/-- Total-space morphism to `Q₀.E` from a `CoGrothendieck` morphism targeting `seObj (qsMk Q₀)`. -/
private def qsToTotal {G : Grp (Over S)} {B₀ : Over S} {Q₀ : QuotientStackObj G.X Point B₀}
    {V : Scheme.{u}} {a : (sliceExtension (quotientSlice G.X Point)).obj ⟨op V⟩}
    (k : seObj a ⟶ seObj (qsMk Q₀)) : (qObj a).E ⟶ Q₀.E :=
  ((torsorTotalSpace G).map k).hom

private lemma qsToTotal_isPullback {G : Grp (Over S)} {B₀ : Over S}
    {Q₀ : QuotientStackObj G.X Point B₀} {V : Scheme.{u}}
    {a : (sliceExtension (quotientSlice G.X Point)).obj ⟨op V⟩}
    (k : seObj a ⟶ seObj (qsMk Q₀)) :
    IsPullback (qsToTotal k) (qObj a).π Q₀.π (qsToBase k) :=
  torsorTotalSpace_isPullback (G := G) k

private lemma qsToBase_comp {G : Grp (Over S)} {B₀ : Over S}
    {Q₀ : QuotientStackObj G.X Point B₀} {V W : Scheme.{u}}
    {a : (sliceExtension (quotientSlice G.X Point)).obj ⟨op V⟩}
    {b : (sliceExtension (quotientSlice G.X Point)).obj ⟨op W⟩}
    (k₁ : seObj a ⟶ seObj b) (k₂ : seObj b ⟶ seObj (qsMk Q₀)) :
    qsToBase (k₁ ≫ k₂) = k₁.base ≫ qsToBase k₂ := rfl

private lemma qsToTotal_comp {G : Grp (Over S)} {B₀ : Over S}
    {Q₀ : QuotientStackObj G.X Point B₀} {V W : Scheme.{u}}
    {a : (sliceExtension (quotientSlice G.X Point)).obj ⟨op V⟩}
    {b : (sliceExtension (quotientSlice G.X Point)).obj ⟨op W⟩}
    (k₁ : seObj a ⟶ seObj b) (k₂ : seObj b ⟶ seObj (qsMk Q₀)) :
    qsToTotal (k₁ ≫ k₂) = qMap k₁ ≫ qsToTotal k₂ := by
  change ((torsorTotalSpace G).map (k₁ ≫ k₂)).hom = _
  rw [CategoryTheory.Functor.map_comp]; rfl

private lemma qsToBase_seHom_left {G : Grp (Over S)} {B₀ : Over S}
    {Q₀ : QuotientStackObj G.X Point B₀}
    {a : (sliceExtension (quotientSlice G.X Point)).obj ⟨op B₀.left⟩}
    (f : a ⟶ qsMk Q₀) :
    (qsToBase (seHom f)).left = eqToHom (seEq a) := by
  have := seHom_lift f
  have hf := IsHomLift.fac' (totalProj (quotientSlice G.X Point)) (𝟙 B₀.left) (seHom f)
  change (qsToBase (seHom f)).left = eqToHom (seEq a) ≫ 𝟙 B₀.left ≫ eqToHom rfl at hf
  simpa only [eqToHom_refl, Category.comp_id] using hf

/-- `schemeStackHomT` transported onto `Pseudofunctor.ofPresheaf (yoneda.obj T₀)`, the pseudofunctor
`seMapW` is stated against. The transport proof is `Classical.choice`, so it does not unfold
`schemeStack` inside later rewrites. -/
private def schemeStackHomTOfPresheaf {T₀ V : Scheme.{u}} (f : V ⟶ T₀) :
    (⟨V, ptObj f⟩ : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T₀)).CoGrothendieck) ⟶
      ⟨T₀, ptObj (𝟙 T₀)⟩ :=
  cast (Classical.choice ⟨Eq.refl _⟩) (schemeStackHomT V f)

/-- The base of the transported arrow is still `f`. -/
private lemma schemeStackHomTOfPresheaf_base {T₀ V : Scheme.{u}} (f : V ⟶ T₀) :
    (schemeStackHomTOfPresheaf f).base = f := by
  have hH : HEq (schemeStackHomTOfPresheaf f) (schemeStackHomT V f) := by
    unfold schemeStackHomTOfPresheaf
    exact cast_heq _ _
  have hB : HEq (schemeStackHomTOfPresheaf f).base (schemeStackHomT V f).base := by
    cases hH
    rfl
  exact (eq_of_heq hB).trans (schemeStackHomT_base V f)

/-- Canonical total-space morphism `(qObj ((w.app V).obj (ptObj f))).E ⟶ Q₀.E` associated to a
classifying map `w : h_{B₀} ⟶ BG` and an identification of `w(𝟙 B₀)` with `Q₀`. -/
private def schemeToBT_toTotal {G : Grp (Over S)} {B₀ : Over S}
    (w : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B₀.left) ⟶
      sliceExtension (quotientSlice G.X Point))
    (Q₀ : QuotientStackObj G.X Point B₀)
    (e₀ : (w.app ⟨op B₀.left⟩).toFunctor.obj (ptObj (𝟙 B₀.left)) ≅ qsMk Q₀)
    {V : Scheme.{u}} (f : V ⟶ B₀.left) :
    (qObj ((w.app ⟨op V⟩).toFunctor.obj (ptObj f))).E ⟶ Q₀.E :=
  qsToTotal (seMapW w (schemeStackHomTOfPresheaf f) ≫ seHom e₀.hom)

/-- The total-space morphism `schemeToBT_toTotal` sits in a pullback square over `Q₀.π`. -/
private lemma schemeToBT_toTotal_isPullback {G : Grp (Over S)} {B₀ : Over S}
    (w : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B₀.left) ⟶
      sliceExtension (quotientSlice G.X Point))
    (Q₀ : QuotientStackObj G.X Point B₀)
    (e₀ : (w.app ⟨op B₀.left⟩).toFunctor.obj (ptObj (𝟙 B₀.left)) ≅ qsMk Q₀)
    {V : Scheme.{u}} (f : V ⟶ B₀.left) :
    IsPullback (schemeToBT_toTotal w Q₀ e₀ f)
      (qObj ((w.app ⟨op V⟩).toFunctor.obj (ptObj f))).π Q₀.π
      (qsToBase (seMapW w (schemeStackHomTOfPresheaf f) ≫ seHom e₀.hom)) :=
  qsToTotal_isPullback (seMapW w (schemeStackHomTOfPresheaf f) ≫ seHom e₀.hom)

/-- The underlying scheme map of the base of `schemeToBT_toTotal_isPullback` is `f` (up to `eqToHom`). -/
private lemma schemeToBT_toTotal_base_left {G : Grp (Over S)} {B₀ : Over S}
    (w : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B₀.left) ⟶
      sliceExtension (quotientSlice G.X Point))
    (Q₀ : QuotientStackObj G.X Point B₀)
    (e₀ : (w.app ⟨op B₀.left⟩).toFunctor.obj (ptObj (𝟙 B₀.left)) ≅ qsMk Q₀)
    {V : Scheme.{u}} (f : V ⟶ B₀.left) :
    (qsToBase (seMapW w (schemeStackHomTOfPresheaf f) ≫ seHom e₀.hom)).left =
      eqToHom (seEq ((w.app ⟨op V⟩).toFunctor.obj (ptObj f))) ≫ f := by
  have h1 := seMapW_base_left w (schemeStackHomTOfPresheaf f)
  have h2 := qsToBase_seHom_left e₀.hom
  rw [qsToBase_comp, Over.comp_left, h1, schemeStackHomTOfPresheaf_base, h2, Category.assoc,
    Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- Functoriality of `schemeToBT_toTotal` under precomposition with `g : V' ⟶ V`. -/
private lemma schemeToBT_toTotal_comp {G : Grp (Over S)} {B₀ : Over S}
    (w : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B₀.left) ⟶
      sliceExtension (quotientSlice G.X Point))
    (Q₀ : QuotientStackObj G.X Point B₀)
    (e₀ : (w.app ⟨op B₀.left⟩).toFunctor.obj (ptObj (𝟙 B₀.left)) ≅ qsMk Q₀)
    {V' V : Scheme.{u}} (g : V' ⟶ V) (f : V ⟶ B₀.left) (f' : V' ⟶ B₀.left) (hf : f' = g ≫ f) :
    let k0 : (⟨V', ptObj f'⟩ : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B₀.left)).CoGrothendieck) ⟶
        ⟨V, ptObj f⟩ :=
      ⟨g, eqToHom (ptObj_eq hf)⟩
    qMap (seMapW w k0) ≫ schemeToBT_toTotal w Q₀ e₀ f = schemeToBT_toTotal w Q₀ e₀ f' := by
  intro k0
  have hsch : k0 ≫ schemeStackHomTOfPresheaf f = schemeStackHomTOfPresheaf f' := by
    have hbase : (k0 ≫ schemeStackHomTOfPresheaf f).base =
        (schemeStackHomTOfPresheaf f').base := by
      rw [CategoryTheory.Pseudofunctor.CoGrothendieck.categoryStruct_comp_base,
        schemeStackHomTOfPresheaf_base, schemeStackHomTOfPresheaf_base]
      dsimp only [k0]
      exact hf.symm
    exact Pseudofunctor.CoGrothendieck.Hom.ext _ _ hbase (Subsingleton.elim _ _)
  dsimp only [schemeToBT_toTotal]
  rw [← qsToTotal_comp, ← Category.assoc, ← seMapW_comp, hsch]

/-- Canonical section of `qObj ((w.app V).obj (ptObj (fE ≫ Q₀.π.left)))` lifting `fE : V ⟶ Q₀.E.left`. -/
private def schemeToBT_section {G : Grp (Over S)} {B₀ : Over S}
    (w : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B₀.left) ⟶
      sliceExtension (quotientSlice G.X Point))
    (Q₀ : QuotientStackObj G.X Point B₀)
    (e₀ : (w.app ⟨op B₀.left⟩).toFunctor.obj (ptObj (𝟙 B₀.left)) ≅ qsMk Q₀)
    {V : Scheme.{u}} (fE : V ⟶ Q₀.E.left) :
    (seObj ((w.app ⟨op V⟩).toFunctor.obj (ptObj (fE ≫ Q₀.π.left)))).base ⟶
      (qObj ((w.app ⟨op V⟩).toFunctor.obj (ptObj (fE ≫ Q₀.π.left)))).E :=
  let baseV := (seObj ((w.app ⟨op V⟩).toFunctor.obj (ptObj (fE ≫ Q₀.π.left)))).base
  have hbaseV_left : baseV.left = V := seEq ((w.app ⟨op V⟩).toFunctor.obj (ptObj (fE ≫ Q₀.π.left)))
  let k1 := seMapW w (schemeStackHomTOfPresheaf (fE ≫ Q₀.π.left))
  let fEOver : baseV ⟶ Q₀.E :=
    Over.homMk (eqToHom hbaseV_left ≫ fE) (by
      have hbl := schemeToBT_toTotal_base_left w Q₀ e₀ (fE ≫ Q₀.π.left)
      have hcomp : (qsToBase (k1 ≫ seHom e₀.hom)).left ≫ B₀.hom = baseV.hom :=
        (qsToBase (k1 ≫ seHom e₀.hom)).w
      have h1 : (eqToHom hbaseV_left ≫ fE) ≫ Q₀.E.hom =
          (eqToHom hbaseV_left ≫ (fE ≫ Q₀.π.left)) ≫ B₀.hom := by
        rw [Category.assoc, Category.assoc, Category.assoc, Q₀.π.w]
      have h2 : (eqToHom hbaseV_left ≫ (fE ≫ Q₀.π.left)) ≫ B₀.hom =
          (qsToBase (k1 ≫ seHom e₀.hom)).left ≫ B₀.hom :=
        congrArg (· ≫ B₀.hom) hbl.symm
      exact h1.trans (h2.trans hcomp))
  (schemeToBT_toTotal_isPullback w Q₀ e₀ (fE ≫ Q₀.π.left)).lift fEOver (𝟙 baseV) (by
    apply Over.OverMorphism.ext
    have hbl := schemeToBT_toTotal_base_left w Q₀ e₀ (fE ≫ Q₀.π.left)
    change (eqToHom hbaseV_left ≫ fE) ≫ Q₀.π.left =
      𝟙 baseV.left ≫ (qsToBase (k1 ≫ seHom e₀.hom)).left
    rw [Category.id_comp, hbl, Category.assoc])

private lemma schemeToBT_section_pi {G : Grp (Over S)} {B₀ : Over S}
    (w : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B₀.left) ⟶
      sliceExtension (quotientSlice G.X Point))
    (Q₀ : QuotientStackObj G.X Point B₀)
    (e₀ : (w.app ⟨op B₀.left⟩).toFunctor.obj (ptObj (𝟙 B₀.left)) ≅ qsMk Q₀)
    {V : Scheme.{u}} (fE : V ⟶ Q₀.E.left) :
    schemeToBT_section w Q₀ e₀ fE ≫
        (qObj ((w.app ⟨op V⟩).toFunctor.obj (ptObj (fE ≫ Q₀.π.left)))).π = 𝟙 _ :=
  (schemeToBT_toTotal_isPullback w Q₀ e₀ (fE ≫ Q₀.π.left)).lift_snd _ _ _

private lemma schemeToBT_section_toTotal {G : Grp (Over S)} {B₀ : Over S}
    (w : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B₀.left) ⟶
      sliceExtension (quotientSlice G.X Point))
    (Q₀ : QuotientStackObj G.X Point B₀)
    (e₀ : (w.app ⟨op B₀.left⟩).toFunctor.obj (ptObj (𝟙 B₀.left)) ≅ qsMk Q₀)
    {V : Scheme.{u}} (fE : V ⟶ Q₀.E.left) :
    (schemeToBT_section w Q₀ e₀ fE ≫ schemeToBT_toTotal w Q₀ e₀ (fE ≫ Q₀.π.left)).left =
      eqToHom (seEq ((w.app ⟨op V⟩).toFunctor.obj (ptObj (fE ≫ Q₀.π.left)))) ≫ fE :=
  congrArg Over.Hom.left ((schemeToBT_toTotal_isPullback w Q₀ e₀ (fE ≫ Q₀.π.left)).lift_fst _ _ _)

private lemma schemeToBT_section_comp {G : Grp (Over S)} {B₀ : Over S}
    (w : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B₀.left) ⟶
      sliceExtension (quotientSlice G.X Point))
    (Q₀ : QuotientStackObj G.X Point B₀)
    (e₀ : (w.app ⟨op B₀.left⟩).toFunctor.obj (ptObj (𝟙 B₀.left)) ≅ qsMk Q₀)
    {V' V : Scheme.{u}} (g : V' ⟶ V) (fE : V ⟶ Q₀.E.left) :
    let k0 : (⟨V', ptObj ((g ≫ fE) ≫ Q₀.π.left)⟩ :
        (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B₀.left)).CoGrothendieck) ⟶
        ⟨V, ptObj (fE ≫ Q₀.π.left)⟩ :=
      ⟨g, eqToHom (ptObj_eq (Category.assoc g fE Q₀.π.left))⟩
    schemeToBT_section w Q₀ e₀ (g ≫ fE) ≫ qMap (seMapW w k0) =
      (seMapW w k0).base ≫ schemeToBT_section w Q₀ e₀ fE := by
  intro k0
  apply (schemeToBT_toTotal_isPullback w Q₀ e₀ (fE ≫ Q₀.π.left)).hom_ext
  · have hL : (schemeToBT_section w Q₀ e₀ (g ≫ fE) ≫ qMap (seMapW w k0)) ≫
        schemeToBT_toTotal w Q₀ e₀ (fE ≫ Q₀.π.left) =
        schemeToBT_section w Q₀ e₀ (g ≫ fE) ≫
        schemeToBT_toTotal w Q₀ e₀ ((g ≫ fE) ≫ Q₀.π.left) :=
      (Category.assoc _ _ _).trans (congrArg (schemeToBT_section w Q₀ e₀ (g ≫ fE) ≫ ·)
        (schemeToBT_toTotal_comp w Q₀ e₀ g (fE ≫ Q₀.π.left)
          ((g ≫ fE) ≫ Q₀.π.left) (Category.assoc g fE Q₀.π.left)))
    have hR : ((seMapW w k0).base ≫ schemeToBT_section w Q₀ e₀ fE) ≫
        schemeToBT_toTotal w Q₀ e₀ (fE ≫ Q₀.π.left) =
        (seMapW w k0).base ≫ (schemeToBT_section w Q₀ e₀ fE ≫
          schemeToBT_toTotal w Q₀ e₀ (fE ≫ Q₀.π.left)) :=
      Category.assoc _ _ _
    refine hL.trans (Eq.trans ?_ hR.symm)
    apply Over.OverMorphism.ext
    have hfac := seMapW_base_left w k0
    rw [schemeToBT_section_toTotal w Q₀ e₀ (g ≫ fE), Over.comp_left,
      schemeToBT_section_toTotal w Q₀ e₀ fE, hfac]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rfl
  · have hkw : qMap (seMapW w k0) ≫
        (qObj ((w.app ⟨op V⟩).toFunctor.obj (ptObj (fE ≫ Q₀.π.left)))).π =
        (qObj ((w.app ⟨op V'⟩).toFunctor.obj (ptObj ((g ≫ fE) ≫ Q₀.π.left)))).π ≫ (seMapW w k0).base :=
      (qMap_isPullback (seMapW w k0)).w
    have hL : (schemeToBT_section w Q₀ e₀ (g ≫ fE) ≫ qMap (seMapW w k0)) ≫
        (qObj ((w.app ⟨op V⟩).toFunctor.obj (ptObj (fE ≫ Q₀.π.left)))).π = (seMapW w k0).base :=
      (Category.assoc _ _ _).trans
        ((congrArg (schemeToBT_section w Q₀ e₀ (g ≫ fE) ≫ ·) hkw).trans
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ (seMapW w k0).base) (schemeToBT_section_pi w Q₀ e₀ (g ≫ fE))).trans
              (Category.id_comp (seMapW w k0).base))))
    have hR : ((seMapW w k0).base ≫ schemeToBT_section w Q₀ e₀ fE) ≫
        (qObj ((w.app ⟨op V⟩).toFunctor.obj (ptObj (fE ≫ Q₀.π.left)))).π = (seMapW w k0).base :=
      (Category.assoc _ _ _).trans
        ((congrArg ((seMapW w k0).base ≫ ·) (schemeToBT_section_pi w Q₀ e₀ fE)).trans
          (Category.comp_id (seMapW w k0).base))
    exact hL.trans hR.symm

/-- Given two objects in `(sliceExtension (quotientSlice G.X Point)).obj ⟨op Z⟩` with the same
`Over S` base and sections of their torsors, construct the canonical fibrewise isomorphism. -/
private def sliceExtension_iso_of_sections {G : Grp (Over S)} [IsAffineHom G.X.hom] {Z : Scheme.{u}}
    (a₁ a₂ : (sliceExtension (quotientSlice G.X Point)).obj ⟨op Z⟩)
    (hbase : (seObj a₁).base = (seObj a₂).base)
    (s₁ : (seObj a₁).base ⟶ (qObj a₁).E) (hs₁ : s₁ ≫ (qObj a₁).π = 𝟙 (seObj a₁).base)
    (s₂ : (seObj a₂).base ⟶ (qObj a₂).E) (hs₂ : s₂ ≫ (qObj a₂).π = 𝟙 (seObj a₂).base) :
    a₁ ≅ a₂ := by
  rcases a₁ with ⟨⟨b1, f1⟩, hb1⟩
  rcases a₂ with ⟨⟨b2, f2⟩, hb2⟩
  dsimp only [seObj, qObj] at hbase s₁ hs₁ s₂ hs₂
  subst hbase
  cases hb1
  rcases b1 with ⟨b1L, ⟨⟨⟩⟩, b1hom⟩
  exact sliceExtensionQuotientIso (G := G.X) (torsorIsoOfSections f1 f2 s₁ hs₁ s₂ hs₂)

private lemma sliceExtension_iso_of_sections_inv_section {G : Grp (Over S)} [IsAffineHom G.X.hom]
    {Z : Scheme.{u}}
    (a₁ a₂ : (sliceExtension (quotientSlice G.X Point)).obj ⟨op Z⟩)
    (hbase : (seObj a₁).base = (seObj a₂).base)
    (s₁ : (seObj a₁).base ⟶ (qObj a₁).E) (hs₁ : s₁ ≫ (qObj a₁).π = 𝟙 (seObj a₁).base)
    (s₂ : (seObj a₂).base ⟶ (qObj a₂).E) (hs₂ : s₂ ≫ (qObj a₂).π = 𝟙 (seObj a₂).base) :
    s₂ ≫ qMap (seHom (sliceExtension_iso_of_sections a₁ a₂ hbase s₁ hs₁ s₂ hs₂).inv) =
      eqToHom hbase.symm ≫ s₁ := by
  rcases a₁ with ⟨⟨b1, f1⟩, hb1⟩
  rcases a₂ with ⟨⟨b2, f2⟩, hb2⟩
  dsimp only [seObj, qObj] at hbase s₁ hs₁ s₂ hs₂
  subst hbase
  cases hb1
  rcases b1 with ⟨b1L, ⟨⟨⟩⟩, b1hom⟩
  dsimp only [sliceExtension_iso_of_sections, qMap, seHom]
  erw [eqToHom_refl, Category.id_comp, sliceExtensionQuotientIso_torsorTotalSpace_inv]
  exact torsorIsoOfSections_inv_section f1 f2 s₁ hs₁ s₂ hs₂

/-- Given an isomorphism between the torsors classified by `f1 : V ⟶ B₁.left` and
`f2 ≫ Q₂.π.left : V ⟶ B₂.left`, extract the corresponding map `V ⟶ Q₁.E.left`. -/
private def torsorClassifying_extract {G : Grp (Over S)} {B₁ B₂ : Over S}
    (w₁ : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B₁.left) ⟶
      sliceExtension (quotientSlice G.X Point))
    (Q₁ : QuotientStackObj G.X Point B₁)
    (e₁ : (w₁.app ⟨op B₁.left⟩).toFunctor.obj (ptObj (𝟙 B₁.left)) ≅ qsMk Q₁)
    (w₂ : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B₂.left) ⟶
      sliceExtension (quotientSlice G.X Point))
    (Q₂ : QuotientStackObj G.X Point B₂)
    (e₂ : (w₂.app ⟨op B₂.left⟩).toFunctor.obj (ptObj (𝟙 B₂.left)) ≅ qsMk Q₂)
    {V : Scheme.{u}} (f1 : V ⟶ B₁.left) (f2 : V ⟶ Q₂.E.left)
    (e : (w₁.app ⟨op V⟩).toFunctor.obj (ptObj f1) ≅
      (w₂.app ⟨op V⟩).toFunctor.obj (ptObj (f2 ≫ Q₂.π.left))) :
    V ⟶ Q₁.E.left :=
  eqToHom (seEq ((w₂.app ⟨op V⟩).toFunctor.obj (ptObj (f2 ≫ Q₂.π.left)))).symm ≫
    (schemeToBT_section w₂ Q₂ e₂ f2 ≫ qMap (seHom e.inv) ≫
      schemeToBT_toTotal w₁ Q₁ e₁ f1).left

private lemma torsorClassifying_extract_hom {G : Grp (Over S)} {B₁ B₂ : Over S}
    (w₁ : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B₁.left) ⟶
      sliceExtension (quotientSlice G.X Point))
    (Q₁ : QuotientStackObj G.X Point B₁)
    (e₁ : (w₁.app ⟨op B₁.left⟩).toFunctor.obj (ptObj (𝟙 B₁.left)) ≅ qsMk Q₁)
    (w₂ : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B₂.left) ⟶
      sliceExtension (quotientSlice G.X Point))
    (Q₂ : QuotientStackObj G.X Point B₂)
    (e₂ : (w₂.app ⟨op B₂.left⟩).toFunctor.obj (ptObj (𝟙 B₂.left)) ≅ qsMk Q₂)
    {V : Scheme.{u}} (f1 : V ⟶ B₁.left) (f2 : V ⟶ Q₂.E.left)
    (e : (w₁.app ⟨op V⟩).toFunctor.obj (ptObj f1) ≅
      (w₂.app ⟨op V⟩).toFunctor.obj (ptObj (f2 ≫ Q₂.π.left))) :
    torsorClassifying_extract w₁ Q₁ e₁ w₂ Q₂ e₂ f1 f2 e ≫ Q₁.E.hom = f2 ≫ Q₂.E.hom := by
  have hw := (schemeToBT_section w₂ Q₂ e₂ f2 ≫ qMap (seHom e.inv) ≫
    schemeToBT_toTotal w₁ Q₁ e₁ f1).w
  have hw2 := (schemeToBT_section w₂ Q₂ e₂ f2 ≫
    schemeToBT_toTotal w₂ Q₂ e₂ (f2 ≫ Q₂.π.left)).w
  dsimp only [torsorClassifying_extract]
  rw [Category.assoc, hw, ← hw2, schemeToBT_section_toTotal w₂ Q₂ e₂ f2,
    ← Category.assoc, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]

private lemma torsorClassifying_extract_congr {G : Grp (Over S)} {B₁ B₂ : Over S}
    (w₁ : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B₁.left) ⟶
      sliceExtension (quotientSlice G.X Point))
    (Q₁ : QuotientStackObj G.X Point B₁)
    (e₁ : (w₁.app ⟨op B₁.left⟩).toFunctor.obj (ptObj (𝟙 B₁.left)) ≅ qsMk Q₁)
    (w₂ : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B₂.left) ⟶
      sliceExtension (quotientSlice G.X Point))
    (Q₂ : QuotientStackObj G.X Point B₂)
    (e₂ : (w₂.app ⟨op B₂.left⟩).toFunctor.obj (ptObj (𝟙 B₂.left)) ≅ qsMk Q₂)
    {V : Scheme.{u}} {f1 f1' : V ⟶ B₁.left} {f2 f2' : V ⟶ Q₂.E.left}
    (hf1 : f1 = f1') (hf2 : f2 = f2')
    (e : (w₁.app ⟨op V⟩).toFunctor.obj (ptObj f1) ≅
      (w₂.app ⟨op V⟩).toFunctor.obj (ptObj (f2 ≫ Q₂.π.left)))
    (e' : (w₁.app ⟨op V⟩).toFunctor.obj (ptObj f1') ≅
      (w₂.app ⟨op V⟩).toFunctor.obj (ptObj (f2' ≫ Q₂.π.left)))
    (he : e.hom = (w₁.app ⟨op V⟩).toFunctor.map (eqToIso (ptObj_eq hf1)).hom ≫ e'.hom ≫
      (w₂.app ⟨op V⟩).toFunctor.map (eqToIso (ptObj_eq (congrArg (· ≫ Q₂.π.left) hf2.symm))).hom) :
    torsorClassifying_extract w₁ Q₁ e₁ w₂ Q₂ e₂ f1 f2 e =
      torsorClassifying_extract w₁ Q₁ e₁ w₂ Q₂ e₂ f1' f2' e' := by
  subst hf1 hf2
  congr 1
  apply Iso.ext
  simpa using he

private lemma torsorClassifying_extract_pi {G : Grp (Over S)} {B₁ B₂ : Over S}
    (w₁ : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B₁.left) ⟶
      sliceExtension (quotientSlice G.X Point))
    (Q₁ : QuotientStackObj G.X Point B₁)
    (e₁ : (w₁.app ⟨op B₁.left⟩).toFunctor.obj (ptObj (𝟙 B₁.left)) ≅ qsMk Q₁)
    (w₂ : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B₂.left) ⟶
      sliceExtension (quotientSlice G.X Point))
    (Q₂ : QuotientStackObj G.X Point B₂)
    (e₂ : (w₂.app ⟨op B₂.left⟩).toFunctor.obj (ptObj (𝟙 B₂.left)) ≅ qsMk Q₂)
    {V : Scheme.{u}} (f1 : V ⟶ B₁.left) (f2 : V ⟶ Q₂.E.left)
    (e : (w₁.app ⟨op V⟩).toFunctor.obj (ptObj f1) ≅
      (w₂.app ⟨op V⟩).toFunctor.obj (ptObj (f2 ≫ Q₂.π.left))) :
    torsorClassifying_extract w₁ Q₁ e₁ w₂ Q₂ e₂ f1 f2 e ≫ Q₁.π.left = f1 := by
  let F := quotientSlice G.X Point
  have h1 : (schemeToBT_section w₂ Q₂ e₂ f2 ≫ qMap (seHom e.inv) ≫
      schemeToBT_toTotal w₁ Q₁ e₁ f1) ≫ Q₁.π =
      schemeToBT_section w₂ Q₂ e₂ f2 ≫
        (qObj ((w₂.app ⟨op V⟩).toFunctor.obj (ptObj (f2 ≫ Q₂.π.left)))).π ≫
        (seHom e.inv).base ≫ qsToBase (seMapW w₁ (schemeStackHomTOfPresheaf f1) ≫ seHom e₁.hom) := by
    have hp1 := (schemeToBT_toTotal_isPullback w₁ Q₁ e₁ f1).w
    have hp2 := (qMap_isPullback (seHom e.inv)).w
    rw [Category.assoc, Category.assoc, hp1, ← Category.assoc (qMap (seHom e.inv)), hp2,
      Category.assoc]
  have h1' := congrArg Over.Hom.left h1
  have hspi := congrArg Over.Hom.left (schemeToBT_section_pi w₂ Q₂ e₂ f2)
  rw [Over.comp_left, Over.id_left] at hspi
  have hib : (seHom e.inv).base.left =
      eqToHom (seEq ((w₂.app ⟨op V⟩).toFunctor.obj (ptObj (f2 ≫ Q₂.π.left)))) ≫
        eqToHom (seEq ((w₁.app ⟨op V⟩).toFunctor.obj (ptObj f1))).symm := by
    have := seHom_lift e.inv
    have hfac := IsHomLift.fac' (totalProj F) (𝟙 V) (seHom e.inv)
    change (seHom e.inv).base.left =
      eqToHom (seEq ((w₂.app ⟨op V⟩).toFunctor.obj (ptObj (f2 ≫ Q₂.π.left)))) ≫
        𝟙 V ≫ eqToHom (seEq ((w₁.app ⟨op V⟩).toFunctor.obj (ptObj f1))).symm at hfac
    simpa only [Category.id_comp] using hfac
  dsimp only [torsorClassifying_extract]
  rw [Category.assoc, ← Over.comp_left, h1', Over.comp_left, Over.comp_left,
    ← Category.assoc (schemeToBT_section w₂ Q₂ e₂ f2).left, hspi, Category.id_comp,
    Over.comp_left, hib, ← Category.assoc, ← Category.assoc, eqToHom_trans, eqToHom_refl,
    Category.id_comp, schemeToBT_toTotal_base_left w₁ Q₁ e₁ f1, ← Category.assoc,
    eqToHom_trans, eqToHom_refl, Category.id_comp]

private lemma torsorClassifying_extract_inj {G : Grp (Over S)} {B₁ B₂ : Over S}
    (w₁ : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B₁.left) ⟶
      sliceExtension (quotientSlice G.X Point))
    (Q₁ : QuotientStackObj G.X Point B₁)
    (e₁ : (w₁.app ⟨op B₁.left⟩).toFunctor.obj (ptObj (𝟙 B₁.left)) ≅ qsMk Q₁)
    (w₂ : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B₂.left) ⟶
      sliceExtension (quotientSlice G.X Point))
    (Q₂ : QuotientStackObj G.X Point B₂)
    (e₂ : (w₂.app ⟨op B₂.left⟩).toFunctor.obj (ptObj (𝟙 B₂.left)) ≅ qsMk Q₂)
    {V : Scheme.{u}} (f1 : V ⟶ B₁.left) (f2 : V ⟶ Q₂.E.left)
    (i₁ i₂ : (w₁.app ⟨op V⟩).toFunctor.obj (ptObj f1) ≅
      (w₂.app ⟨op V⟩).toFunctor.obj (ptObj (f2 ≫ Q₂.π.left)))
    (h : torsorClassifying_extract w₁ Q₁ e₁ w₂ Q₂ e₂ f1 f2 i₁ =
      torsorClassifying_extract w₁ Q₁ e₁ w₂ Q₂ e₂ f1 f2 i₂) :
    i₁ = i₂ := by
  let F := quotientSlice G.X Point
  have hinv : i₁.inv = i₂.inv := by
    apply Subtype.ext
    have hb : (seHom i₁.inv).base = (seHom i₂.inv).base := by
      apply Over.OverMorphism.ext
      have := seHom_lift i₁.inv
      have := seHom_lift i₂.inv
      have h1 := IsHomLift.fac' (totalProj F) (𝟙 V) (seHom i₁.inv)
      have h2 := IsHomLift.fac' (totalProj F) (𝟙 V) (seHom i₂.inv)
      exact h1.trans h2.symm
    have hsec : schemeToBT_section w₂ Q₂ e₂ f2 ≫ qMap (seHom i₁.inv) =
        schemeToBT_section w₂ Q₂ e₂ f2 ≫ qMap (seHom i₂.inv) := by
      apply (schemeToBT_toTotal_isPullback w₁ Q₁ e₁ f1).hom_ext
      · apply Over.OverMorphism.ext
        have h'' := (cancel_epi (eqToHom
          (seEq ((w₂.app ⟨op V⟩).toFunctor.obj (ptObj (f2 ≫ Q₂.π.left)))).symm)).mp h
        rw [Category.assoc, Category.assoc]
        exact h''
      · rw [Category.assoc, Category.assoc,
          (qMap_isPullback (seHom i₁.inv)).w, (qMap_isPullback (seHom i₂.inv)).w, hb]
    exact quotientSlice_hom_ext_of_section (Q₁ := qObj ((w₂.app ⟨op V⟩).toFunctor.obj (ptObj (f2 ≫ Q₂.π.left))))
      (Q₂ := qObj ((w₁.app ⟨op V⟩).toFunctor.obj (ptObj f1)))
      (schemeToBT_section w₂ Q₂ e₂ f2)
      (schemeToBT_section_pi w₂ Q₂ e₂ f2) (seHom i₁.inv) (seHom i₂.inv) hb hsec
  apply Iso.ext
  calc
    i₁.hom = i₁.hom ≫ i₂.inv ≫ i₂.hom := by rw [i₂.inv_hom_id, Category.comp_id]
    _ = (i₁.hom ≫ i₁.inv) ≫ i₂.hom := by rw [← hinv, Category.assoc]
    _ = i₂.hom := by rw [i₁.hom_inv_id, Category.id_comp]

private lemma torsorClassifying_extract_nat {G : Grp (Over S)} {B₁ B₂ : Over S}
    (w₁ : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B₁.left) ⟶
      sliceExtension (quotientSlice G.X Point))
    (Q₁ : QuotientStackObj G.X Point B₁)
    (e₁ : (w₁.app ⟨op B₁.left⟩).toFunctor.obj (ptObj (𝟙 B₁.left)) ≅ qsMk Q₁)
    (w₂ : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B₂.left) ⟶
      sliceExtension (quotientSlice G.X Point))
    (Q₂ : QuotientStackObj G.X Point B₂)
    (e₂ : (w₂.app ⟨op B₂.left⟩).toFunctor.obj (ptObj (𝟙 B₂.left)) ≅ qsMk Q₂)
    {V' V : Scheme.{u}} (g : V' ⟶ V) (f1 : V ⟶ B₁.left) (f2 : V ⟶ Q₂.E.left)
    (i : (w₁.app ⟨op V⟩).toFunctor.obj (ptObj f1) ≅
      (w₂.app ⟨op V⟩).toFunctor.obj (ptObj (f2 ≫ Q₂.π.left)))
    (i' : (w₁.app ⟨op V'⟩).toFunctor.obj (ptObj (g ≫ f1)) ≅
      (w₂.app ⟨op V'⟩).toFunctor.obj (ptObj ((g ≫ f2) ≫ Q₂.π.left)))
    (hCoG : (Pseudofunctor.CoGrothendieck.ι (sliceExtension (quotientSlice G.X Point)) V').map i'.inv ≫
        (Pseudofunctor.CoGrothendieck.map w₁).map
          (⟨g, 𝟙 (ptObj (g ≫ f1))⟩ :
            (⟨V', ptObj (g ≫ f1)⟩ :
              (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B₁.left)).CoGrothendieck) ⟶
              ⟨V, ptObj f1⟩) =
      (Pseudofunctor.CoGrothendieck.map w₂).map
          (⟨g, eqToHom (ptObj_eq (Category.assoc g f2 Q₂.π.left))⟩ :
            (⟨V', ptObj ((g ≫ f2) ≫ Q₂.π.left)⟩ :
              (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B₂.left)).CoGrothendieck) ⟶
              ⟨V, ptObj (f2 ≫ Q₂.π.left)⟩) ≫
        (Pseudofunctor.CoGrothendieck.ι (sliceExtension (quotientSlice G.X Point)) V).map i.inv) :
    torsorClassifying_extract w₁ Q₁ e₁ w₂ Q₂ e₂ (g ≫ f1) (g ≫ f2) i' =
      g ≫ torsorClassifying_extract w₁ Q₁ e₁ w₂ Q₂ e₂ f1 f2 i := by
  let k10 : (⟨V', ptObj (g ≫ f1)⟩ :
      (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B₁.left)).CoGrothendieck) ⟶
      ⟨V, ptObj f1⟩ := ⟨g, 𝟙 _⟩
  let k20 : (⟨V', ptObj ((g ≫ f2) ≫ Q₂.π.left)⟩ :
      (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B₂.left)).CoGrothendieck) ⟶
      ⟨V, ptObj (f2 ≫ Q₂.π.left)⟩ :=
    ⟨g, eqToHom (ptObj_eq (Category.assoc g f2 Q₂.π.left))⟩
  let sk1 := seMapW w₁ k10
  let sk2 := seMapW w₂ k20
  have hTotEq : qMap (seHom i'.inv) ≫ qMap sk1 = qMap sk2 ≫ qMap (seHom i.inv) := by
    have h1 := seMap_square_of_coGroth w₁ w₂ g f1 (f2 ≫ Q₂.π.left) ((g ≫ f2) ≫ Q₂.π.left)
      (Category.assoc g f2 Q₂.π.left) i i' hCoG
    exact (qMap_comp _ _).symm.trans ((congrArg qMap h1).trans (qMap_comp _ _))
  have hto1 : qMap sk1 ≫ schemeToBT_toTotal w₁ Q₁ e₁ f1 =
      schemeToBT_toTotal w₁ Q₁ e₁ (g ≫ f1) :=
    schemeToBT_toTotal_comp w₁ Q₁ e₁ g f1 (g ≫ f1) rfl
  have hsec2 : schemeToBT_section w₂ Q₂ e₂ (g ≫ f2) ≫ qMap sk2 =
      sk2.base ≫ schemeToBT_section w₂ Q₂ e₂ f2 :=
    schemeToBT_section_comp w₂ Q₂ e₂ g f2
  have hOver : schemeToBT_section w₂ Q₂ e₂ (g ≫ f2) ≫ qMap (seHom i'.inv) ≫
        schemeToBT_toTotal w₁ Q₁ e₁ (g ≫ f1) =
      sk2.base ≫ schemeToBT_section w₂ Q₂ e₂ f2 ≫ qMap (seHom i.inv) ≫
        schemeToBT_toTotal w₁ Q₁ e₁ f1 := by
    calc
      schemeToBT_section w₂ Q₂ e₂ (g ≫ f2) ≫ qMap (seHom i'.inv) ≫ schemeToBT_toTotal w₁ Q₁ e₁ (g ≫ f1)
          = schemeToBT_section w₂ Q₂ e₂ (g ≫ f2) ≫ qMap (seHom i'.inv) ≫ qMap sk1 ≫
              schemeToBT_toTotal w₁ Q₁ e₁ f1 :=
            congrArg (schemeToBT_section w₂ Q₂ e₂ (g ≫ f2) ≫ qMap (seHom i'.inv) ≫ ·) hto1.symm
      _ = schemeToBT_section w₂ Q₂ e₂ (g ≫ f2) ≫ (qMap (seHom i'.inv) ≫ qMap sk1) ≫
            schemeToBT_toTotal w₁ Q₁ e₁ f1 :=
            congrArg (schemeToBT_section w₂ Q₂ e₂ (g ≫ f2) ≫ ·) (Category.assoc _ _ _).symm
      _ = schemeToBT_section w₂ Q₂ e₂ (g ≫ f2) ≫ (qMap sk2 ≫ qMap (seHom i.inv)) ≫
            schemeToBT_toTotal w₁ Q₁ e₁ f1 :=
            congrArg (fun m => schemeToBT_section w₂ Q₂ e₂ (g ≫ f2) ≫ m ≫ schemeToBT_toTotal w₁ Q₁ e₁ f1) hTotEq
      _ = (schemeToBT_section w₂ Q₂ e₂ (g ≫ f2) ≫ qMap sk2) ≫ qMap (seHom i.inv) ≫
            schemeToBT_toTotal w₁ Q₁ e₁ f1 :=
            (congrArg (schemeToBT_section w₂ Q₂ e₂ (g ≫ f2) ≫ ·) (Category.assoc _ _ _)).trans
              (Category.assoc _ _ _).symm
      _ = (sk2.base ≫ schemeToBT_section w₂ Q₂ e₂ f2) ≫ qMap (seHom i.inv) ≫
            schemeToBT_toTotal w₁ Q₁ e₁ f1 :=
            congrArg (· ≫ qMap (seHom i.inv) ≫ schemeToBT_toTotal w₁ Q₁ e₁ f1) hsec2
      _ = sk2.base ≫ schemeToBT_section w₂ Q₂ e₂ f2 ≫ qMap (seHom i.inv) ≫
            schemeToBT_toTotal w₁ Q₁ e₁ f1 :=
            Category.assoc _ _ _
  have hfac := seMapW_base_left w₂ k20
  dsimp only [torsorClassifying_extract]
  rw [congrArg Over.Hom.left hOver, Over.comp_left, hfac, ← Category.assoc, ← Category.assoc,
    eqToHom_trans, eqToHom_refl, Category.id_comp, Category.assoc]

/-- On `Z = Q₁.E ×_S Q₂.E`, the two classifying maps `w₁` and `w₂` land on the same `Over S` base. -/
private lemma torsorClassifying_base_eq {G : Grp (Over S)} {B₁ B₂ : Over S}
    (w₁ : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B₁.left) ⟶
      sliceExtension (quotientSlice G.X Point))
    (Q₁ : QuotientStackObj G.X Point B₁)
    (e₁ : (w₁.app ⟨op B₁.left⟩).toFunctor.obj (ptObj (𝟙 B₁.left)) ≅ qsMk Q₁)
    (w₂ : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B₂.left) ⟶
      sliceExtension (quotientSlice G.X Point))
    (Q₂ : QuotientStackObj G.X Point B₂)
    (e₂ : (w₂.app ⟨op B₂.left⟩).toFunctor.obj (ptObj (𝟙 B₂.left)) ≅ qsMk Q₂) :
    (seObj ((w₁.app ⟨op (pullback Q₁.E.hom Q₂.E.hom)⟩).toFunctor.obj
      (ptObj (pullback.fst Q₁.E.hom Q₂.E.hom ≫ Q₁.π.left)))).base =
    (seObj ((w₂.app ⟨op (pullback Q₁.E.hom Q₂.E.hom)⟩).toFunctor.obj
      (ptObj (pullback.snd Q₁.E.hom Q₂.E.hom ≫ Q₂.π.left)))).base := by
  let F := quotientSlice G.X Point
  let pr₁ := pullback.fst Q₁.E.hom Q₂.E.hom
  let pr₂ := pullback.snd Q₁.E.hom Q₂.E.hom
  let aZ1 := (w₁.app ⟨op (pullback Q₁.E.hom Q₂.E.hom)⟩).toFunctor.obj (ptObj (pr₁ ≫ Q₁.π.left))
  let aZ2 := (w₂.app ⟨op (pullback Q₁.E.hom Q₂.E.hom)⟩).toFunctor.obj (ptObj (pr₂ ≫ Q₂.π.left))
  have hSliceG : ∀ {V : Scheme.{u}} (a : (sliceExtension F).obj ⟨op V⟩),
      SliceExtension.g a = eqToHom (seEq a).symm ≫ (seObj a).base.hom := by
    intro V a
    rcases a with ⟨x, hx⟩
    cases hx
    exact (Category.id_comp x.base.hom).symm
  have h1g : SliceExtension.g aZ1 = pr₁ ≫ Q₁.E.hom := by
    have hw : (qsToBase (seMapW w₁ (schemeStackHomTOfPresheaf (pr₁ ≫ Q₁.π.left)) ≫ seHom e₁.hom)).left ≫ B₁.hom =
        (seObj aZ1).base.hom :=
      (qsToBase (seMapW w₁ (schemeStackHomTOfPresheaf (pr₁ ≫ Q₁.π.left)) ≫ seHom e₁.hom)).w
    have hbl := schemeToBT_toTotal_base_left w₁ Q₁ e₁ (pr₁ ≫ Q₁.π.left)
    rw [hSliceG aZ1, ← hw, ← Category.assoc, hbl, ← Category.assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp, Category.assoc, Q₁.π.w]
  have h2g : SliceExtension.g aZ2 = pr₂ ≫ Q₂.E.hom := by
    have hw : (qsToBase (seMapW w₂ (schemeStackHomTOfPresheaf (pr₂ ≫ Q₂.π.left)) ≫ seHom e₂.hom)).left ≫ B₂.hom =
        (seObj aZ2).base.hom :=
      (qsToBase (seMapW w₂ (schemeStackHomTOfPresheaf (pr₂ ≫ Q₂.π.left)) ≫ seHom e₂.hom)).w
    have hbl := schemeToBT_toTotal_base_left w₂ Q₂ e₂ (pr₂ ≫ Q₂.π.left)
    rw [hSliceG aZ2, ← hw, ← Category.assoc, hbl, ← Category.assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp, Category.assoc, Q₂.π.w]
  have hmk1 := congrArg (fun a => (seObj a).base) (SliceExtension.mk_eta aZ1)
  have hmk2 := congrArg (fun a => (seObj a).base) (SliceExtension.mk_eta aZ2)
  change Over.mk (SliceExtension.g aZ1) = (seObj aZ1).base at hmk1
  change Over.mk (SliceExtension.g aZ2) = (seObj aZ2).base at hmk2
  rw [← hmk1, ← hmk2, h1g, h2g, pullback.condition]

/-- Canonical fibrewise isomorphism between `w₁(pr₁ ≫ Q₁.π)` and `w₂(pr₂ ≫ Q₂.π)` over
`Z = Q₁.E ×_S Q₂.E`, matching the canonical sections. -/
private def torsorClassifying_eRaw {G : Grp (Over S)} [IsAffineHom G.X.hom] {B₁ B₂ : Over S}
    (w₁ : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B₁.left) ⟶
      sliceExtension (quotientSlice G.X Point))
    (Q₁ : QuotientStackObj G.X Point B₁)
    (e₁ : (w₁.app ⟨op B₁.left⟩).toFunctor.obj (ptObj (𝟙 B₁.left)) ≅ qsMk Q₁)
    (w₂ : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B₂.left) ⟶
      sliceExtension (quotientSlice G.X Point))
    (Q₂ : QuotientStackObj G.X Point B₂)
    (e₂ : (w₂.app ⟨op B₂.left⟩).toFunctor.obj (ptObj (𝟙 B₂.left)) ≅ qsMk Q₂) :
    (w₁.app ⟨op (pullback Q₁.E.hom Q₂.E.hom)⟩).toFunctor.obj
        (ptObj (pullback.fst Q₁.E.hom Q₂.E.hom ≫ Q₁.π.left)) ≅
      (w₂.app ⟨op (pullback Q₁.E.hom Q₂.E.hom)⟩).toFunctor.obj
        (ptObj (pullback.snd Q₁.E.hom Q₂.E.hom ≫ Q₂.π.left)) :=
  sliceExtension_iso_of_sections _ _
    (torsorClassifying_base_eq w₁ Q₁ e₁ w₂ Q₂ e₂)
    (schemeToBT_section w₁ Q₁ e₁ (pullback.fst Q₁.E.hom Q₂.E.hom))
    (schemeToBT_section_pi w₁ Q₁ e₁ (pullback.fst Q₁.E.hom Q₂.E.hom))
    (schemeToBT_section w₂ Q₂ e₂ (pullback.snd Q₁.E.hom Q₂.E.hom))
    (schemeToBT_section_pi w₂ Q₂ e₂ (pullback.snd Q₁.E.hom Q₂.E.hom))

private lemma torsorClassifying_extract_eRaw {G : Grp (Over S)} [IsAffineHom G.X.hom]
    {B₁ B₂ : Over S}
    (w₁ : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B₁.left) ⟶
      sliceExtension (quotientSlice G.X Point))
    (Q₁ : QuotientStackObj G.X Point B₁)
    (e₁ : (w₁.app ⟨op B₁.left⟩).toFunctor.obj (ptObj (𝟙 B₁.left)) ≅ qsMk Q₁)
    (w₂ : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B₂.left) ⟶
      sliceExtension (quotientSlice G.X Point))
    (Q₂ : QuotientStackObj G.X Point B₂)
    (e₂ : (w₂.app ⟨op B₂.left⟩).toFunctor.obj (ptObj (𝟙 B₂.left)) ≅ qsMk Q₂) :
    torsorClassifying_extract w₁ Q₁ e₁ w₂ Q₂ e₂
      (pullback.fst Q₁.E.hom Q₂.E.hom ≫ Q₁.π.left) (pullback.snd Q₁.E.hom Q₂.E.hom)
      (torsorClassifying_eRaw w₁ Q₁ e₁ w₂ Q₂ e₂) =
    pullback.fst Q₁.E.hom Q₂.E.hom := by
  let pr₁ := pullback.fst Q₁.E.hom Q₂.E.hom
  let pr₂ := pullback.snd Q₁.E.hom Q₂.E.hom
  let hbase := torsorClassifying_base_eq w₁ Q₁ e₁ w₂ Q₂ e₂
  have hsec : schemeToBT_section w₂ Q₂ e₂ pr₂ ≫
        qMap (seHom (torsorClassifying_eRaw w₁ Q₁ e₁ w₂ Q₂ e₂).inv) =
      eqToHom hbase.symm ≫ schemeToBT_section w₁ Q₁ e₁ pr₁ :=
    sliceExtension_iso_of_sections_inv_section _ _ hbase _ _ _ _
  dsimp only [torsorClassifying_extract]
  rw [← Category.assoc (schemeToBT_section w₂ Q₂ e₂ pr₂), hsec, Category.assoc,
    Over.comp_left, schemeToBT_section_toTotal w₁ Q₁ e₁ pr₁, ← Category.assoc]
  have hLeft : ∀ {X Y : Over S} (h : X = Y),
      (eqToHom h.symm).left = eqToHom (congrArg Comma.left h).symm := by
    rintro X _ rfl; rfl
  rw [hLeft hbase, ← Category.assoc, eqToHom_trans, eqToHom_trans, eqToHom_refl, Category.id_comp]

/-- Given two classifying maps `w₁ : h_{B₁} ⟶ BG` and `w₂ : h_{B₂} ⟶ BG` with torsors `Q₁, Q₂`,
and any `p : h_U ⟶ h_{B₁} ×_{BG} h_{B₂}` with underlying scheme map `u : U ⟶ B₂`, the fibre
product `U ×_{B₂} Q₂.E` represents `h_U ×_{h_{B₁} ×_{BG} h_{B₂}} h_{Q₁.E ×_S Q₂.E}` over
`Q₁.E ×_S Q₂.E` compatibly with the projection to `Q₂.E`. -/
private theorem torsorClassifying_pullback_spaceRep {G : Grp (Over S)} [IsAffineHom G.X.hom]
    {B₁ B₂ : Over S} {U : Scheme.{u}}
    (w₁ : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B₁.left) ⟶
      sliceExtension (quotientSlice G.X Point))
    (Q₁ : QuotientStackObj G.X Point B₁)
    (e₁ : (w₁.app ⟨op B₁.left⟩).toFunctor.obj (ptObj (𝟙 B₁.left)) ≅ qsMk Q₁)
    (w₂ : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B₂.left) ⟶
      sliceExtension (quotientSlice G.X Point))
    (Q₂ : QuotientStackObj G.X Point B₂)
    (e₂ : (w₂.app ⟨op B₂.left⟩).toFunctor.obj (ptObj (𝟙 B₂.left)) ≅ qsMk Q₂)
    (p : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U) ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} w₁ w₂) :
    let u : U ⟶ B₂.left := yoneda.preimage (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj B₂.left)
      (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} w₁ w₂)))
    let Z : Scheme.{u} := pullback Q₁.E.hom Q₂.E.hom
    let U' : Scheme.{u} := pullback u Q₂.π.left
    ∃ (ψ : Pseudofunctor.StrongTrans (schemeStack Z).toSchPseudofunctor
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} w₁ w₂))
      (φ : U' ⟶ Z) (R : SpaceRep p ψ),
      φ ≫ pullback.snd Q₁.E.hom Q₂.E.hom = pullback.snd u Q₂.π.left ∧
      ∃ (eS : R.space ≅ yoneda.obj U'), eS.hom ≫ yoneda.map φ = R.toBase :=
  abstract_pullback_spaceRep w₁ w₂ Q₁.π.left Q₂.π.left Q₁.E.hom Q₂.E.hom
    (fun f1 f2 i => torsorClassifying_extract w₁ Q₁ e₁ w₂ Q₂ e₂ f1 f2 i)
    (fun f1 f2 i => torsorClassifying_extract_hom w₁ Q₁ e₁ w₂ Q₂ e₂ f1 f2 i)
    (fun f1 f2 i => torsorClassifying_extract_pi w₁ Q₁ e₁ w₂ Q₂ e₂ f1 f2 i)
    (fun h1 h2 i i' h => torsorClassifying_extract_congr w₁ Q₁ e₁ w₂ Q₂ e₂ h1 h2 i i' h)
    (fun f1 f2 i₁ i₂ h => torsorClassifying_extract_inj w₁ Q₁ e₁ w₂ Q₂ e₂ f1 f2 i₁ i₂ h)
    (fun g f1 f2 i i' h => torsorClassifying_extract_nat w₁ Q₁ e₁ w₂ Q₂ e₂ g f1 f2 i i' h)
    (torsorClassifying_eRaw w₁ Q₁ e₁ w₂ Q₂ e₂)
    (torsorClassifying_extract_eRaw w₁ Q₁ e₁ w₂ Q₂ e₂) p

/-- For any stable pair `b`, any test map `w : h_W ⟶ BT`, and any étale surjective scheme atlas
`p : h_U ⟶ B_b ×_{BT} h_W`, the composite scheme morphism `u : U ⟶ W` is flat of pure relative
dimension `b.pair.dimension`. -/
theorem classifying_atlas_flat_and_pureDim {t : ℕ} {v d : ℤ}
    (b : EdidinGrahamStablePair (K := K) t v d)
    {W U : Scheme.{u}}
    (w : (schemeStack W).toSchPseudofunctor ⟶ (BT t).toOver.left.toSchPseudofunctor)
    (p : (schemeStack U).toSchPseudofunctor ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} b.classifying.left w)
    (hpE : IsRepresentableWith (HoldsViaSome @Etale) p)
    (_hpS : IsRepresentableWith (HoldsViaSome @Surjective) p) :
    let u : U ⟶ W := yoneda.preimage (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj W)
      (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} b.classifying.left w)))
    AlgebraicGeometry.Flat u ∧ PureRelativeDimension b.pair.dimension u ∧ Smooth u := by
  intro u
  let F := quotientSlice (T t) Point
  let objW : (BT t).X.toSchPseudofunctor.obj ⟨op W⟩ := (w.app ⟨op W⟩).toFunctor.obj (ptObj (𝟙 W))
  let hW : W ⟶ S := SliceExtension.g objW
  let P : QuotientStackObj (T t) Point (Over.mk hW) := (SliceExtension.base_eq objW).symm ▸ objW.1.fiber
  have hObjW : SliceExtension.mk (F := F) hW P = objW := SliceExtension.mk_eta objW
  have : AlgebraicGeometry.Flat P.π.left := P.isTorsor.isFlat
  have : Surjective P.π.left := P.isTorsor.isSurjective
  have : LocallyOfFinitePresentation P.π.left := P.isTorsor.locallyOfFinitePresentation
  let := b.pair.action
  let Ub : Over S := b.pair.openTorsor.E
  have hUb_eq : Ub.hom = b.pair.openTorsor.eps.left ≫
      (AffineSpace (ULift.{u} (Fin b.pair.dimension)) S ↘ S) :=
    (b.pair.openTorsor.eps.w).symm
  have : IsOpenImmersion b.pair.openTorsor.eps.left := b.pair.isOpen
  have : SmoothOfRelativeDimension b.pair.dimension
      (AffineSpace (ULift.{u} (Fin b.pair.dimension)) S ↘ S) :=
    AffineSpace.smoothOfRelativeDimension_fin b.pair.dimension
  have : PureRelativeDimension b.pair.dimension
      (AffineSpace (ULift.{u} (Fin b.pair.dimension)) S ↘ S) :=
    ((smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension _).mp inferInstance).2
  have : AlgebraicGeometry.Flat Ub.hom := by rw [hUb_eq]; infer_instance
  have : Smooth (AffineSpace (ULift.{u} (Fin b.pair.dimension)) S ↘ S) :=
    ((smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension _).mp
      (AffineSpace.smoothOfRelativeDimension_fin b.pair.dimension)).1
  have : Smooth Ub.hom := by rw [hUb_eq]; infer_instance
  have : LocallyOfFiniteType Ub.hom := by rw [hUb_eq]; infer_instance
  have : PureRelativeDimension b.pair.dimension Ub.hom := by
    rw [hUb_eq]; exact PureRelativeDimension.isOpenImmersion_comp _ _
  let pr₂ : pullback Ub.hom P.E.hom ⟶ P.E.left := pullback.snd Ub.hom P.E.hom
  have hpr₂_flat : AlgebraicGeometry.Flat pr₂ := inferInstance
  have hpr₂_lft : LocallyOfFiniteType pr₂ := inferInstance
  have hpr₂_pure : PureRelativeDimension b.pair.dimension pr₂ :=
    PureRelativeDimension.pullback_snd Ub.hom P.E.hom
  obtain ⟨ψ, φ, R_U', hφ₂, eRefl, heRefl⟩ :=
    torsorClassifying_pullback_spaceRep (G := Tgrp t) (B₁ := b.pair.quotient) (B₂ := Over.mk hW)
      b.classifying.left b.pair.torsorObject b.classifies.some w P (eqToIso hObjW.symm) p
  obtain ⟨R, πR, hEtR⟩ := hpE.2.2 _ ψ
  obtain ⟨eSpace, heSpace⟩ := spaceRep_space_iso R R_U'
  let eTot : R.space ≅ yoneda.obj (pullback u P.π.left) := eSpace ≪≫ eRefl
  let eMap : πR.U ⟶ pullback u P.π.left := yoneda.preimage (πR.a ≫ eTot.hom)
  have heMap_map : yoneda.map eMap = πR.a ≫ eTot.hom := yoneda.map_preimage _
  have heMap_et_surj : Etale eMap ∧ Surjective eMap :=
    (Spaces.etaleAtlas_yoneda_map_iff eMap).mp (heMap_map ▸ πR.isEtaleAtlas.comp_iso eTot)
  have : Etale eMap := heMap_et_surj.1
  have : Surjective eMap := heMap_et_surj.2
  have heMapφ_eq : eMap ≫ φ = yoneda.preimage (πR.a ≫ R.toBase) := by
    apply yoneda.map_injective
    exact (yoneda.map_comp eMap φ).trans (by
      erw [heMap_map, yoneda.map_preimage, Category.assoc, Iso.trans_hom, Category.assoc, heRefl, heSpace])
  have : Etale (eMap ≫ φ) := by rw [heMapφ_eq]; exact hEtR
  have : LocallyOfFinitePresentation (eMap ≫ φ) := inferInstance
  have heMapφ_flat : AlgebraicGeometry.Flat (eMap ≫ φ) := inferInstance
  have heMapφ_lft : LocallyOfFiniteType (eMap ≫ φ) := inferInstance
  have heMapφ_pure0 : PureRelativeDimension 0 (eMap ≫ φ) := inferInstance
  have hcomm_u' : eMap ≫ pullback.snd u P.π.left = 𝟙 πR.U ≫ (eMap ≫ φ) ≫ pr₂ :=
    (congrArg (eMap ≫ ·) hφ₂.symm).trans ((Category.assoc _ _ _).symm.trans (Category.id_comp _).symm)
  have hu'_lft : LocallyOfFiniteType (pullback.snd u P.π.left) := by
    have hcov : Presieve.singleton eMap ∈ Scheme.fppfPrecoverage (pullback u P.π.left) :=
      eMap.singleton_mem_fppfPrecoverage
    have hcomp_lft : LocallyOfFiniteType (eMap ≫ pullback.snd u P.π.left) := by
      rw [hcomm_u', Category.id_comp]
      exact MorphismProperty.comp_mem @LocallyOfFiniteType _ _ heMapφ_lft hpr₂_lft
    exact MorphismProperty.IsLocalAtSource.of_forall_comp (P := @LocallyOfFiniteType)
      (K := Scheme.fppfPrecoverage) hcov (by
        rintro _ _ ⟨⟩
        exact hcomp_lft)
  have hdesc := scheme_flat_and_pure_rel_dim_of_etale_cover eMap (𝟙 πR.U) (pullback.snd u P.π.left)
    (eMap ≫ φ) pr₂ hcomm_u' heMapφ_flat hpr₂_flat
  have hu'_smooth : Smooth (pullback.snd u P.π.left) := by
    have hcov : Presieve.singleton eMap ∈ Scheme.etalePrecoverage (pullback u P.π.left) :=
      (Scheme.singleton_mem_precoverage_iff @Etale eMap).2 ⟨eMap.surjective, inferInstance⟩
    have hcomp : Smooth (eMap ≫ pullback.snd u P.π.left) := by
      rw [hcomm_u', Category.id_comp]
      exact MorphismProperty.comp_mem @Smooth _ _ (inferInstance : Smooth (eMap ≫ φ))
        (inferInstance : Smooth pr₂)
    exact MorphismProperty.IsLocalAtSource.of_forall_comp (P := @Smooth)
      (K := Scheme.etalePrecoverage) hcov (by
        rintro _ _ ⟨⟩
        exact hcomp)
  have : AlgebraicGeometry.Flat (pullback.snd u P.π.left) := hdesc.1
  have : PureRelativeDimension b.pair.dimension (pullback.snd u P.π.left) := by
    simpa only [add_zero] using hdesc.2 0 b.pair.dimension hu'_lft heMapφ_lft hpr₂_lft heMapφ_pure0 hpr₂_pure
  have : IsAffineHom P.π.left :=
    @fppfTorsor_isAffineHom _ _ _ _ _ P.act P.π P.isTorsor inferInstance
  have hu_smooth : Smooth u :=
    MorphismProperty.of_pullback_snd_of_descendsAlong (P := @Smooth)
      (Q := @Surjective ⊓ @AlgebraicGeometry.Flat ⊓ @QuasiCompact) (f := u) (g := P.π.left)
      ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ hu'_smooth
  have h := flat_and_pureRelativeDimension_of_fppf_pullback u P.π.left b.pair.dimension
  exact ⟨h.1, h.2, hu_smooth⟩

/-- For a stable pair, a test map `w : h_W ⟶ BT` and an étale surjective scheme chart of the
2-fibre product of the classifying map with `w`, the induced scheme morphism to `W` is smooth. -/
@[blueprint "stable_pair_classifying_atlas_smooth"]
theorem EdidinGrahamStablePair.classifying_atlas_smooth {t : ℕ} {v d : ℤ}
    (b : EdidinGrahamStablePair (K := K) t v d)
    {W U : Scheme.{u}}
    (w : (schemeStack W).toSchPseudofunctor ⟶ (BT t).toOver.left.toSchPseudofunctor)
    (p : (schemeStack U).toSchPseudofunctor ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} b.classifying.left w)
    (hpE : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hpS : IsRepresentableWith (HoldsViaSome @Surjective) p) :
    Smooth (yoneda.preimage (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj W)
      (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} b.classifying.left w)))) :=
  (classifying_atlas_flat_and_pureDim b w p hpE hpS).2.2

/-- Symmetry fibrewise equivalence swapping the two factors of a 2-fibre product of stacks over `B`. -/
private theorem twoFiberProduct_swap_hom {B : Scheme.{u}} {𝒳 𝒴 𝒵 : StackOver B}
    (f : StackOver.Hom 𝒳 𝒵) (g : StackOver.Hom 𝒴 𝒵) :
    ∃ e : StackOver.Hom (StackOver.twoFibreProduct f g) (StackOver.twoFibreProduct g f),
      e.left.IsFiberwiseEquiv := by
  let sw := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} g.left f.left
    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left g.left)
    (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left g.left)
    (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} f.left g.left).symm
  have hStr : ∀ (W : Scheme.{u})
      (x : (StackOver.twoFibreProduct f g).X.toSchPseudofunctor.obj ⟨op W⟩),
      (StackOver.twoFibreProduct g f).str ((sw.app ⟨op W⟩).toFunctor.obj x) =
        (StackOver.twoFibreProduct f g).str x := by
    intro W x
    have h1 : 𝒵.str ((f.left.app ⟨op W⟩).toFunctor.obj x.fst) = 𝒳.str x.fst :=
      congrArg (fun m => ((m.app ⟨op W⟩).toFunctor.obj x.fst).down.as) f.w
    have h2 : 𝒵.str ((g.left.app ⟨op W⟩).toFunctor.obj x.snd) = 𝒴.str x.snd :=
      congrArg (fun m => ((m.app ⟨op W⟩).toFunctor.obj x.snd).down.as) g.w
    have h3 : 𝒵.str ((f.left.app ⟨op W⟩).toFunctor.obj x.fst) =
        𝒵.str ((g.left.app ⟨op W⟩).toFunctor.obj x.snd) :=
      Discrete.eq_of_hom ((𝒵.toBase.app ⟨op W⟩).toFunctor.map x.iso.hom)
    change 𝒴.str x.snd = 𝒳.str x.fst
    exact h2.symm.trans (h3.symm.trans h1)
  refine ⟨StackOver.Hom.mk' sw hStr, ?_⟩
  rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
  intro W
  have hFaith : (sw.app ⟨op W⟩).toFunctor.Faithful :=
    ⟨fun {x y} m₁ m₂ h => CategoricalPullback.hom_ext
      (congrArg CategoricalPullback.Hom.snd h) (congrArg CategoricalPullback.Hom.fst h)⟩
  have hFull : (sw.app ⟨op W⟩).toFunctor.Full := by
    refine ⟨fun {x y} k => ?_⟩
    have hw : (f.left.app ⟨op W⟩).toFunctor.map k.snd ≫ y.iso.hom =
        x.iso.hom ≫ (g.left.app ⟨op W⟩).toFunctor.map k.fst := by
      have hk := k.w
      change (g.left.app ⟨op W⟩).toFunctor.map k.fst ≫ y.iso.inv =
        x.iso.inv ≫ (f.left.app ⟨op W⟩).toFunctor.map k.snd at hk
      have hL : (f.left.app ⟨op W⟩).toFunctor.map k.snd ≫ y.iso.hom =
          x.iso.hom ≫ (x.iso.inv ≫ (f.left.app ⟨op W⟩).toFunctor.map k.snd) ≫ y.iso.hom :=
        (Category.id_comp _).symm.trans ((congrArg (· ≫ _) x.iso.hom_inv_id.symm).trans
          ((Category.assoc _ _ _).trans (congrArg (x.iso.hom ≫ ·) (Category.assoc _ _ _).symm)))
      have hR : x.iso.hom ≫ ((g.left.app ⟨op W⟩).toFunctor.map k.fst ≫ y.iso.inv) ≫ y.iso.hom =
          x.iso.hom ≫ (g.left.app ⟨op W⟩).toFunctor.map k.fst :=
        congrArg (x.iso.hom ≫ ·) ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) y.iso.inv_hom_id).trans (Category.comp_id _)))
      exact hL.trans ((congrArg (fun m => x.iso.hom ≫ m ≫ y.iso.hom) hk.symm).trans hR)
    exact ⟨⟨k.snd, k.fst, hw⟩, CategoricalPullback.hom_ext rfl rfl⟩
  have hEss : (sw.app ⟨op W⟩).toFunctor.EssSurj := by
    refine ⟨fun y => ?_⟩
    refine ⟨⟨y.snd, y.fst, y.iso.symm⟩, ⟨CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_⟩⟩
    change (g.left.app ⟨op W⟩).toFunctor.map (𝟙 _) ≫ y.iso.hom =
      y.iso.hom ≫ (f.left.app ⟨op W⟩).toFunctor.map (𝟙 _)
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
      Category.id_comp, Category.comp_id]
  exact ⟨hFaith, hFull, hEss⟩

/-- Pasting fibrewise equivalence identifying `(Q ×_Z B₁) ×_{B₁} (B₁ ×_Z B₂)` with
`(Q ×_Z B₁) ×_Q (Q ×_Z B₂)` as stacks over `S`. -/
private theorem twoFiberProduct_pasting_hom {B : Scheme.{u}} {Q B₁ B₂ Z : StackOver B}
    (q : StackOver.Hom Q Z) (c₁ : StackOver.Hom B₁ Z) (c₂ : StackOver.Hom B₂ Z) :
    ∃ e : StackOver.Hom
        (StackOver.twoFibreProduct (StackOver.twoFibreProductSnd q c₁)
          (StackOver.twoFibreProductFst c₁ c₂))
        (StackOver.twoFibreProduct (StackOver.twoFibreProductFst q c₁)
          (StackOver.twoFibreProductFst q c₂)),
      e.left.IsFiberwiseEquiv := by
  let π₁ := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
    (StackOver.twoFibreProductSnd q c₁).left (StackOver.twoFibreProductFst c₁ c₂).left
  let π₂ := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
    (StackOver.twoFibreProductSnd q c₁).left (StackOver.twoFibreProductFst c₁ c₂).left
  let eR := TauCeti.Stack.twoFiberProduct.iso.{u + 1, u}
    (StackOver.twoFibreProductSnd q c₁).left (StackOver.twoFibreProductFst c₁ c₂).left
  let eM₂ : (π₁ ≫ (StackOver.twoFibreProductFst q c₁).left) ≫ q.left ≅
      (π₂ ≫ (StackOver.twoFibreProductSnd c₁ c₂).left) ≫ c₂.left :=
    (α_ _ _ _) ≪≫
      Bicategory.whiskerLeftIso π₁ (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} q.left c₁.left) ≪≫
      (α_ _ _ _).symm ≪≫
      Bicategory.whiskerRightIso eR c₁.left ≪≫
      (α_ _ _ _) ≪≫
      Bicategory.whiskerLeftIso π₂ (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} c₁.left c₂.left) ≪≫
      (α_ _ _ _).symm
  let toM₂ := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} q.left c₂.left
    (π₁ ≫ (StackOver.twoFibreProductFst q c₁).left)
    (π₂ ≫ (StackOver.twoFibreProductSnd c₁ c₂).left) eM₂
  let eLift := (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} q.left c₂.left
    (π₁ ≫ (StackOver.twoFibreProductFst q c₁).left)
    (π₂ ≫ (StackOver.twoFibreProductSnd c₁ c₂).left) eM₂).symm
  let F := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u}
    (StackOver.twoFibreProductFst q c₁).left (StackOver.twoFibreProductFst q c₂).left
    π₁ toM₂ eLift
  have hStr : ∀ (W : Scheme.{u})
      (r : (StackOver.twoFibreProduct (StackOver.twoFibreProductSnd q c₁)
        (StackOver.twoFibreProductFst c₁ c₂)).X.toSchPseudofunctor.obj ⟨op W⟩),
      (StackOver.twoFibreProduct (StackOver.twoFibreProductFst q c₁)
        (StackOver.twoFibreProductFst q c₂)).str ((F.app ⟨op W⟩).toFunctor.obj r) =
      (StackOver.twoFibreProduct (StackOver.twoFibreProductSnd q c₁)
        (StackOver.twoFibreProductFst c₁ c₂)).str r := by
    intro W r
    rfl
  refine ⟨StackOver.Hom.mk' F hStr, ?_⟩
  rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
  intro W
  have heM₂_hom : ∀ (r : (StackOver.twoFibreProduct (StackOver.twoFibreProductSnd q c₁)
        (StackOver.twoFibreProductFst c₁ c₂)).X.toSchPseudofunctor.obj ⟨op W⟩),
      (((toM₂.app ⟨op W⟩).toFunctor.obj r).iso).hom =
        r.fst.iso.hom ≫ (c₁.left.app ⟨op W⟩).toFunctor.map r.iso.hom ≫ r.snd.iso.hom := by
    intro r
    change 𝟙 _ ≫ r.fst.iso.hom ≫ 𝟙 _ ≫ (c₁.left.app ⟨op W⟩).toFunctor.map r.iso.hom ≫
      𝟙 _ ≫ r.snd.iso.hom ≫ 𝟙 _ = _
    simp only [Category.id_comp]
    congr 2
    exact Category.comp_id _
  have heF_iso : ∀ (r : (StackOver.twoFibreProduct (StackOver.twoFibreProductSnd q c₁)
        (StackOver.twoFibreProductFst c₁ c₂)).X.toSchPseudofunctor.obj ⟨op W⟩),
      (((F.app ⟨op W⟩).toFunctor.obj r).iso).hom = 𝟙 r.fst.fst := by
    intro r
    rfl
  have hFaith : (F.app ⟨op W⟩).toFunctor.Faithful := by
    refine ⟨fun {r r'} m₁ m₂ hm => ?_⟩
    have hfst : m₁.fst = m₂.fst := by exact congrArg (fun k => k.fst) hm
    have hsnd2 : m₁.snd.snd = m₂.snd.snd := by
      exact congrArg (fun k => k.snd.snd) hm
    have hsnd1 : m₁.snd.fst = m₂.snd.fst := by
      have h1 := m₁.w
      have h2 := m₂.w
      change m₁.fst.snd ≫ r'.iso.hom = r.iso.hom ≫ m₁.snd.fst at h1
      change m₂.fst.snd ≫ r'.iso.hom = r.iso.hom ≫ m₂.snd.fst at h2
      rw [hfst] at h1
      exact (cancel_epi r.iso.hom).mp (h1.symm.trans h2)
    exact CategoricalPullback.hom_ext hfst (CategoricalPullback.hom_ext hsnd1 hsnd2)
  have hFull : (F.app ⟨op W⟩).toFunctor.Full := by
    refine ⟨fun {r r'} k => ?_⟩
    have hk_fst_eq : k.fst.fst = k.snd.fst := by
      have h : k.fst.fst ≫ 𝟙 r'.fst.fst = 𝟙 r.fst.fst ≫ k.snd.fst := by
        have h0 := k.w
        change k.fst.fst ≫ (((F.app ⟨op W⟩).toFunctor.obj r').iso).hom =
          (((F.app ⟨op W⟩).toFunctor.obj r).iso).hom ≫ k.snd.fst at h0
        rwa [heF_iso r, heF_iso r'] at h0
      exact (Category.comp_id k.fst.fst).symm.trans (h.trans (Category.id_comp k.snd.fst))
    let b₁m : r.snd.fst ⟶ r'.snd.fst := r.iso.inv ≫ k.fst.snd ≫ r'.iso.hom
    have hb₁m_w : (c₁.left.app ⟨op W⟩).toFunctor.map b₁m ≫ r'.snd.iso.hom =
        r.snd.iso.hom ≫ (c₂.left.app ⟨op W⟩).toFunctor.map k.snd.snd := by
      have hkw := k.snd.w
      change (q.left.app ⟨op W⟩).toFunctor.map k.snd.fst ≫ (((toM₂.app ⟨op W⟩).toFunctor.obj r').iso).hom =
        (((toM₂.app ⟨op W⟩).toFunctor.obj r).iso).hom ≫ (c₂.left.app ⟨op W⟩).toFunctor.map k.snd.snd at hkw
      rw [heM₂_hom r, heM₂_hom r', ← hk_fst_eq] at hkw
      have hfw := k.fst.w
      change (q.left.app ⟨op W⟩).toFunctor.map k.fst.fst ≫ r'.fst.iso.hom =
        r.fst.iso.hom ≫ (c₁.left.app ⟨op W⟩).toFunctor.map k.fst.snd at hfw
      have h1 : r.fst.iso.hom ≫ (c₁.left.app ⟨op W⟩).toFunctor.map k.fst.snd ≫
            (c₁.left.app ⟨op W⟩).toFunctor.map r'.iso.hom ≫ r'.snd.iso.hom =
          r.fst.iso.hom ≫ (c₁.left.app ⟨op W⟩).toFunctor.map r.iso.hom ≫
            r.snd.iso.hom ≫ (c₂.left.app ⟨op W⟩).toFunctor.map k.snd.snd := by
        have ha : (r.fst.iso.hom ≫ (c₁.left.app ⟨op W⟩).toFunctor.map k.fst.snd) ≫
            (c₁.left.app ⟨op W⟩).toFunctor.map r'.iso.hom ≫ r'.snd.iso.hom =
            ((q.left.app ⟨op W⟩).toFunctor.map k.fst.fst ≫ r'.fst.iso.hom) ≫
            (c₁.left.app ⟨op W⟩).toFunctor.map r'.iso.hom ≫ r'.snd.iso.hom :=
          congrArg (· ≫ _) hfw.symm
        exact (Category.assoc _ _ _).symm.trans (ha.trans ((Category.assoc _ _ _).trans
          (hkw.trans ((Category.assoc _ _ _).trans
            (congrArg (r.fst.iso.hom ≫ ·) (Category.assoc _ _ _))))))
      have h2 := (cancel_epi r.fst.iso.hom).mp h1
      have h3 := congrArg ((c₁.left.app ⟨op W⟩).toFunctor.map r.iso.inv ≫ ·) h2
      have hL : (c₁.left.app ⟨op W⟩).toFunctor.map b₁m ≫ r'.snd.iso.hom =
          (c₁.left.app ⟨op W⟩).toFunctor.map r.iso.inv ≫
            (c₁.left.app ⟨op W⟩).toFunctor.map k.fst.snd ≫
            (c₁.left.app ⟨op W⟩).toFunctor.map r'.iso.hom ≫ r'.snd.iso.hom := by
        have hm1 := (c₁.left.app ⟨op W⟩).toFunctor.map_comp r.iso.inv (k.fst.snd ≫ r'.iso.hom)
        have hm2 := (c₁.left.app ⟨op W⟩).toFunctor.map_comp k.fst.snd r'.iso.hom
        exact (congrArg (· ≫ r'.snd.iso.hom) (hm1.trans (congrArg (_ ≫ ·) hm2))).trans
          ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _)))
      have hR : (c₁.left.app ⟨op W⟩).toFunctor.map r.iso.inv ≫
            (c₁.left.app ⟨op W⟩).toFunctor.map r.iso.hom ≫
            r.snd.iso.hom ≫ (c₂.left.app ⟨op W⟩).toFunctor.map k.snd.snd =
          r.snd.iso.hom ≫ (c₂.left.app ⟨op W⟩).toFunctor.map k.snd.snd := by
        have hm := (c₁.left.app ⟨op W⟩).toFunctor.map_comp r.iso.inv r.iso.hom
        exact (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ _) (hm.symm.trans ((congrArg _ r.iso.inv_hom_id).trans
            ((c₁.left.app ⟨op W⟩).toFunctor.map_id _)))).trans (Category.id_comp _))
      exact hL.trans (h3.trans hR)
    let mSnd : r.snd ⟶ r'.snd := ⟨b₁m, k.snd.snd, hb₁m_w⟩
    have hm_w : k.fst.snd ≫ r'.iso.hom = r.iso.hom ≫ mSnd.fst := by
      change k.fst.snd ≫ r'.iso.hom = r.iso.hom ≫ r.iso.inv ≫ k.fst.snd ≫ r'.iso.hom
      rw [← Category.assoc, r.iso.hom_inv_id, Category.id_comp]
      rfl
    refine ⟨⟨k.fst, mSnd, hm_w⟩, ?_⟩
    exact CategoricalPullback.hom_ext rfl (CategoricalPullback.hom_ext hk_fst_eq rfl)
  have hEss : (F.app ⟨op W⟩).toFunctor.EssSurj := by
    refine ⟨fun y => ?_⟩
    let δ : (c₁.left.app ⟨op W⟩).toFunctor.obj y.fst.snd ≅
        (c₂.left.app ⟨op W⟩).toFunctor.obj y.snd.snd :=
      y.fst.iso.symm ≪≫ (q.left.app ⟨op W⟩).toFunctor.mapIso y.iso ≪≫ y.snd.iso
    let r : (StackOver.twoFibreProduct (StackOver.twoFibreProductSnd q c₁)
        (StackOver.twoFibreProductFst c₁ c₂)).X.toSchPseudofunctor.obj ⟨op W⟩ :=
      ⟨y.fst, ⟨y.fst.snd, y.snd.snd, δ⟩, Iso.refl y.fst.snd⟩
    refine ⟨r, ⟨CategoricalPullback.mkIso (Iso.refl y.fst)
      (CategoricalPullback.mkIso y.iso (Iso.refl y.snd.snd) ?_) ?_⟩⟩
    · change (q.left.app ⟨op W⟩).toFunctor.map y.iso.hom ≫ y.snd.iso.hom =
        (((toM₂.app ⟨op W⟩).toFunctor.obj r).iso).hom ≫ (c₂.left.app ⟨op W⟩).toFunctor.map (𝟙 y.snd.snd)
      have hm2 := (c₂.left.app ⟨op W⟩).toFunctor.map_id y.snd.snd
      have hm1 := (c₁.left.app ⟨op W⟩).toFunctor.map_id y.fst.snd
      have hmid : (q.left.app ⟨op W⟩).toFunctor.map y.iso.hom ≫ y.snd.iso.hom =
          (y.fst.iso.hom ≫ (c₁.left.app ⟨op W⟩).toFunctor.map (𝟙 y.fst.snd) ≫ δ.hom) ≫
            𝟙 ((c₂.left.app ⟨op W⟩).toFunctor.obj y.snd.snd) := by
        refine (Category.id_comp _).symm.trans ?_
        refine (congrArg (· ≫ _) y.fst.iso.hom_inv_id.symm).trans ?_
        refine (Category.assoc _ _ _).trans ?_
        refine (congrArg (y.fst.iso.hom ≫ ·) (Category.id_comp _).symm).trans ?_
        refine (congrArg (y.fst.iso.hom ≫ ·) (congrArg (· ≫ _) hm1.symm)).trans ?_
        exact (Category.comp_id _).symm
      exact hmid.trans ((congrArg (· ≫ _) (heM₂_hom r).symm).trans (congrArg (_ ≫ ·) hm2.symm))
    · change 𝟙 y.fst.fst ≫ y.iso.hom = (((F.app ⟨op W⟩).toFunctor.obj r).iso).hom ≫ y.iso.hom
      rw [heF_iso r]
      rfl
  exact ⟨hFaith, hFull, hEss⟩

/-- For any stable pair `b`, the open torsor total space `U_b = b.pair.torsorObject.E` presented as a
slice stack `X_Ub` is separated, Deligne–Mumford, and of finite type over `S`. -/
private theorem goodPair_openTorsor_dm_ft {t : ℕ} {v d : ℤ}
    (b : EdidinGrahamStablePair (K := K) t v d)
    (X_Ub : FppfSliceStack S)
    (hX_val : X_Ub.val = Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj b.pair.torsorObject.E)) :
    IsSeparatedDMFiniteType (StackOver.ofSlice X_Ub.val X_Ub.property.1 X_Ub.property.2) := by
  let := b.pair.action
  let Ub : Over S := b.pair.openTorsor.E
  have hUb_eq : Ub.hom = b.pair.openTorsor.eps.left ≫
      (AffineSpace (ULift.{u} (Fin b.pair.dimension)) S ↘ S) :=
    (b.pair.openTorsor.eps.w).symm
  have : IsOpenImmersion b.pair.openTorsor.eps.left := b.pair.isOpen
  have : SmoothOfRelativeDimension b.pair.dimension
      (AffineSpace (ULift.{u} (Fin b.pair.dimension)) S ↘ S) :=
    AffineSpace.smoothOfRelativeDimension_fin b.pair.dimension
  have : IsSeparated Ub.hom := by rw [hUb_eq]; infer_instance
  have : LocallyOfFiniteType Ub.hom := by rw [hUb_eq]; infer_instance
  have : QuasiCompact Ub.hom := by
    have : IsLocallyNoetherian S := inferInstance
    have : CompactSpace S := inferInstance
    have : IsLocallyNoetherian (AffineSpace (ULift.{u} (Fin b.pair.dimension)) S) :=
      LocallyOfFiniteType.isLocallyNoetherian (AffineSpace (ULift.{u} (Fin b.pair.dimension)) S ↘ S)
    have : CompactSpace (AffineSpace (ULift.{u} (Fin b.pair.dimension)) S) :=
      QuasiCompact.compactSpace_of_compactSpace (AffineSpace (ULift.{u} (Fin b.pair.dimension)) S ↘ S)
    have : AlgebraicGeometry.IsNoetherian (AffineSpace (ULift.{u} (Fin b.pair.dimension)) S) :=
      AlgebraicGeometry.IsNoetherian.mk
    have hNoethA : TopologicalSpace.NoetherianSpace (AffineSpace (ULift.{u} (Fin b.pair.dimension)) S) :=
      AlgebraicGeometry.IsNoetherian.noetherianSpace
    refine ⟨fun V _ _ => ?_⟩
    exact b.pair.openTorsor.eps.left.isOpenEmbedding.isInducing.isCompact_iff.mpr
      (@TopologicalSpace.NoetherianSpace.isCompact _ _ hNoethA _)
  have hSch : IsSeparatedDMFiniteType ⟨schemeStack Ub.left, schemeStackMap Ub.hom⟩ :=
    schemeStackOver_dm_ft Ub
  obtain ⟨e, he⟩ := ofSlice_ofPresheaf_equiv_schemeStack Ub X_Ub.property.1 X_Ub.property.2 hX_val
  exact isSeparatedDMFiniteType_of_isFiberwiseEquiv e he hSch
/-- Fppf descent along a `G`-torsor `Q`: any `G`-equivariant map `eps : Q.E ⟶ Pb.E` descends
uniquely to a morphism `f : U ⟶ B` of bases in `Over S` with `Q.π ≫ f = eps ≫ Pb.π`. -/
private theorem torsor_quotient_fppf_descend (G : Grp (Over S)) {B U : Over S}
    (Pb : QuotientStackObj G.X Point B) (Q : QuotientStackObj G.X Point U)
    (eps : Q.E ⟶ Pb.E) [IsModHom G.X eps] :
    ∃! f : U ⟶ B, Q.π ≫ f = eps ≫ Pb.π := by
  have : AlgebraicGeometry.Flat Q.π.left := Q.isTorsor.isFlat
  have : Surjective Q.π.left := Q.isTorsor.isSurjective
  have : LocallyOfFinitePresentation Q.π.left := Q.isTorsor.locallyOfFinitePresentation
  have : IsIso (fppfTorsorMap Q.π Q.isTorsor.actOver) := Q.isTorsor.isTorsorIso
  have hSheaf : ∀ (M : Scheme.{u}), Presieve.IsSheafFor (yoneda.obj M) (Presieve.singleton Q.π.left) := by
    intro M
    rw [Presieve.isSheafFor_iff_generate]
    exact (Spaces.IsAlgebraicSpace.yoneda_obj M).isSheaf.isSheafFor _
      (Precoverage.generate_mem_toGrothendieck Q.π.left.singleton_mem_fppfPrecoverage)
  have hQpi_epi : ∀ {M : Scheme.{u}} {g₁ g₂ : U.left ⟶ M},
      Q.π.left ≫ g₁ = Q.π.left ≫ g₂ → g₁ = g₂ := by
    intro M g₁ g₂ h
    have hsh := (Presieve.isSheafFor_singleton).1 (hSheaf M)
    have hcompat : ∀ {Z : Scheme.{u}} (p₁ p₂ : Z ⟶ Q.E.left),
        p₁ ≫ Q.π.left = p₂ ≫ Q.π.left → p₁ ≫ Q.π.left ≫ g₁ = p₂ ≫ Q.π.left ≫ g₁ := by
      intro Z p₁ p₂ hp; rw [← Category.assoc, hp, Category.assoc]
    obtain ⟨g, _, hg_uniq⟩ := hsh (Q.π.left ≫ g₁) hcompat
    exact (hg_uniq g₁ rfl).trans (hg_uniq g₂ h.symm).symm
  have hcompat : ∀ {Z : Scheme.{u}} (p₁ p₂ : Z ⟶ Q.E.left),
      p₁ ≫ Q.π.left = p₂ ≫ Q.π.left → p₁ ≫ eps.left ≫ Pb.π.left = p₂ ≫ eps.left ≫ Pb.π.left := by
    intro Z p₁ p₂ hp
    let τ := fppfTorsorMap Q.π Q.isTorsor.actOver
    have hτ1 : τ ≫ pullback.fst Q.π.left Q.π.left = γ[G.X, Q.E].left := pullback.lift_fst _ _ _
    have hτ2 : τ ≫ pullback.snd Q.π.left Q.π.left = (CartesianMonoidalCategory.snd G.X Q.E).left :=
      pullback.lift_snd _ _ _
    have hpair : pullback.fst Q.π.left Q.π.left ≫ eps.left ≫ Pb.π.left =
        pullback.snd Q.π.left Q.π.left ≫ eps.left ≫ Pb.π.left := by
      apply (cancel_epi τ).mp
      rw [← Category.assoc τ, hτ1, ← Category.assoc τ, hτ2]
      have hOver : γ[G.X, Q.E] ≫ eps ≫ Pb.π = CartesianMonoidalCategory.snd G.X Q.E ≫ eps ≫ Pb.π := by
        rw [← Category.assoc, IsModHom.smul_hom, Category.assoc]
        change MonoidalCategory.whiskerLeft G.X eps ≫ γ[G.X, Pb.E] ≫ Pb.π = _
        rw [Pb.isTorsor.actOver, ← Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
          Category.assoc]
      simpa only [Over.comp_left] using congrArg Over.Hom.left hOver
    let l : Z ⟶ pullback Q.π.left Q.π.left := pullback.lift p₁ p₂ hp
    calc
      p₁ ≫ eps.left ≫ Pb.π.left = (l ≫ pullback.fst Q.π.left Q.π.left) ≫ eps.left ≫ Pb.π.left := by
        rw [pullback.lift_fst]
      _ = l ≫ pullback.fst Q.π.left Q.π.left ≫ eps.left ≫ Pb.π.left := Category.assoc _ _ _
      _ = l ≫ pullback.snd Q.π.left Q.π.left ≫ eps.left ≫ Pb.π.left := by rw [hpair]
      _ = (l ≫ pullback.snd Q.π.left Q.π.left) ≫ eps.left ≫ Pb.π.left := (Category.assoc _ _ _).symm
      _ = p₂ ≫ eps.left ≫ Pb.π.left := by rw [pullback.lift_snd]
  obtain ⟨fL, hfL, hfL_uniq⟩ := (Presieve.isSheafFor_singleton).1 (hSheaf B.left)
    (eps.left ≫ Pb.π.left) hcompat
  change Q.π.left ≫ fL = eps.left ≫ Pb.π.left at hfL
  have hfW : fL ≫ B.hom = U.hom := by
    apply hQpi_epi
    rw [← Category.assoc, hfL, Category.assoc, Pb.π.w, eps.w, Q.π.w]
  refine ⟨Over.homMk fL hfW, Over.OverMorphism.ext hfL, fun f' hf' => ?_⟩
  apply Over.OverMorphism.ext
  exact hfL_uniq f'.left (congrArg Over.Hom.left hf')

/-- Evaluation compatibility for any morphism `mf : tf ⟶ ⟨⟨Bb, Pb⟩, mkEq (𝟙 _)⟩` in
`StackActionQuotientTotal G A`. -/
private lemma stackActionQuotientTotal_ev_eq (G : Grp (Over S))
    {F₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F₀)
    {Bb : Over S} (Pb : QuotientStackObj G.X Point Bb)
    (mkEq : ∀ {Q : Mod (Over S) G.X},
      (Q ⟶ ({ X := Pb.E, mod := Pb.act } : Mod (Over S) G.X)) → CoherentEquivariantMaps G A Q)
    (ev : ∀ {Q : Mod (Over S) G.X},
      CoherentEquivariantMaps G A Q → (Q ⟶ ({ X := Pb.E, mod := Pb.act } : Mod (Over S) G.X)))
    (hEvMk : ∀ {Q : Mod (Over S) G.X} (a : Q ⟶ ({ X := Pb.E, mod := Pb.act } : Mod (Over S) G.X)),
      ev (mkEq a) = a)
    (hEqOfHom : ∀ {Q : Mod (Over S) G.X} {f₁ f₂ : CoherentEquivariantMaps G A Q}, (f₁ ⟶ f₂) → ev f₁ = ev f₂)
    (hEvPre : ∀ {Q₁ Q₂ : Mod (Over S) G.X} (m : Q₁ ⟶ Q₂) (f : CoherentEquivariantMaps G A Q₂),
      ev ((coherentEquivariantMapsPrecomp G A m).obj f) = m ≫ ev f)
    (tf : StackActionQuotientTotal G A)
    (mf : tf ⟶ ⟨⟨Bb, Pb⟩, mkEq (𝟙 ({ X := Pb.E, mod := Pb.act } : Mod (Over S) G.X))⟩) :
    (ev tf.fiber).hom = ((torsorTotalSpace G).map mf.base).hom := by
  have hev1 : ev tf.fiber = (torsorTotalSpace G).map mf.base ≫
      ev (mkEq (𝟙 ({ X := Pb.E, mod := Pb.act } : Mod (Over S) G.X))) :=
    (hEqOfHom mf.fiber).trans (hEvPre ((torsorTotalSpace G).map mf.base) _)
  have hev1' : ev tf.fiber = (torsorTotalSpace G).map mf.base :=
    hev1.trans ((congrArg (_ ≫ ·) (hEvMk (𝟙 _))).trans (Category.comp_id _))
  exact congrArg Mod.Hom.hom hev1'

/-- Projection compatibility for any morphism `mf : tf ⟶ ⟨⟨Bb, Pb⟩, mkEq (𝟙 _)⟩` in
`StackActionQuotientTotal G A`. -/
private lemma stackActionQuotientTotal_ev_pi (G : Grp (Over S))
    {F₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F₀)
    {Bb : Over S} (Pb : QuotientStackObj G.X Point Bb)
    (mkEq : ∀ {Q : Mod (Over S) G.X},
      (Q ⟶ ({ X := Pb.E, mod := Pb.act } : Mod (Over S) G.X)) → CoherentEquivariantMaps G A Q)
    (ev : ∀ {Q : Mod (Over S) G.X},
      CoherentEquivariantMaps G A Q → (Q ⟶ ({ X := Pb.E, mod := Pb.act } : Mod (Over S) G.X)))
    (hEvMk : ∀ {Q : Mod (Over S) G.X} (a : Q ⟶ ({ X := Pb.E, mod := Pb.act } : Mod (Over S) G.X)),
      ev (mkEq a) = a)
    (hEqOfHom : ∀ {Q : Mod (Over S) G.X} {f₁ f₂ : CoherentEquivariantMaps G A Q}, (f₁ ⟶ f₂) → ev f₁ = ev f₂)
    (hEvPre : ∀ {Q₁ Q₂ : Mod (Over S) G.X} (m : Q₁ ⟶ Q₂) (f : CoherentEquivariantMaps G A Q₂),
      ev ((coherentEquivariantMapsPrecomp G A m).obj f) = m ≫ ev f)
    (tf : StackActionQuotientTotal G A)
    (mf : tf ⟶ ⟨⟨Bb, Pb⟩, mkEq (𝟙 ({ X := Pb.E, mod := Pb.act } : Mod (Over S) G.X))⟩) :
    (ev tf.fiber).hom ≫ Pb.π = tf.base.fiber.π ≫ mf.base.base :=
  (congrArg (· ≫ Pb.π)
    (stackActionQuotientTotal_ev_eq G A Pb mkEq ev hEvMk hEqOfHom hEvPre tf mf)).trans
    (torsorTotalSpace_isPullback (G := G) mf.base).w

/-- Projecting a composite `G₁.map k ≫ i` along `Q` under `G₁ ⋙ Q = P`. -/
private lemma functor_comp_map_base_of_iso {C E D : Type*} [Category C] [Category E] [Category D]
    {G₁ : C ⥤ E} {Q : E ⥤ D} {P : C ⥤ D} (hP : G₁ ⋙ Q = P)
    {z₁ z₀ : C} {t₀ : E} (k : z₁ ⟶ z₀) (i : G₁.obj z₀ ⟶ t₀)
    (ht₀ : Q.obj t₀ = P.obj z₀)
    (hi : Q.map i ≫ eqToHom ht₀ = eqToHom (CategoryTheory.Functor.congr_obj hP z₀)) :
    Q.map (G₁.map k ≫ i) ≫ eqToHom ht₀ =
      eqToHom (CategoryTheory.Functor.congr_obj hP z₁) ≫ P.map k := by
  have hkm : Q.map (G₁.map k) =
      eqToHom (CategoryTheory.Functor.congr_obj hP z₁) ≫ P.map k ≫
        eqToHom (CategoryTheory.Functor.congr_obj hP z₀).symm :=
    CategoryTheory.Functor.congr_hom hP k
  rw [CategoryTheory.Functor.map_comp, Category.assoc, hi, hkm, Category.assoc, Category.assoc,
    eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- Postcomposition with `eqToHom rfl` is the identity on morphisms. -/
private lemma comp_eqToHom_rfl_of_eq {C : Type*} [Category C] {X Y : C} {f g : X ⟶ Y}
    (h : f = g) : f ≫ eqToHom (rfl : Y = Y) = g := by
  rw [eqToHom_refl, Category.comp_id]
  exact h

/-- Cancel a trailing `eqToHom rfl` from an equality of morphisms. -/
private lemma eq_of_comp_eqToHom_rfl {C : Type*} [Category C] {X Y : C} {f g : X ⟶ Y}
    (h : f ≫ eqToHom (rfl : Y = Y) = g) : f = g := by
  rw [eqToHom_refl, Category.comp_id] at h
  exact h

/-- An fppf torsor projection `Q.π.left : Q.E.left ⟶ U.left` is an epimorphism in `Scheme`. -/
private lemma torsor_pi_left_cancel (G : Grp (Over S)) {U : Over S}
    (Q : QuotientStackObj G.X Point U) {M : Scheme.{u}} {g₁ g₂ : U.left ⟶ M}
    (h : Q.π.left ≫ g₁ = Q.π.left ≫ g₂) : g₁ = g₂ := by
  have : AlgebraicGeometry.Flat Q.π.left := Q.isTorsor.isFlat
  have : Surjective Q.π.left := Q.isTorsor.isSurjective
  have : LocallyOfFinitePresentation Q.π.left := Q.isTorsor.locallyOfFinitePresentation
  have hsh : Presieve.IsSheafFor (yoneda.obj M) (Presieve.singleton Q.π.left) := by
    rw [Presieve.isSheafFor_iff_generate]
    exact (Spaces.IsAlgebraicSpace.yoneda_obj M).isSheaf.isSheafFor _
      (Precoverage.generate_mem_toGrothendieck Q.π.left.singleton_mem_fppfPrecoverage)
  obtain ⟨g, _, huniq⟩ := (Presieve.isSheafFor_singleton).1 hsh
    (Q.π.left ≫ g₁) (fun p₁ p₂ hp => by
      change p₁ ≫ Q.π.left ≫ g₁ = p₂ ≫ Q.π.left ≫ g₁
      rw [← Category.assoc, hp, Category.assoc])
  exact (huniq g₁ rfl).trans (huniq g₂ h.symm).symm

/-- Base scheme map of a vertical morphism between two `V`-points of `StackOver.ofSlice F`,
transferred along `eqTot : F.CoGrothendieck ≌ StackActionQuotientTotal G A`. -/
private lemma actionQuotient_point_hom_base_left (G : Grp (Over S))
    {F₀ F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F₀)
    (eqTot : F.CoGrothendieck ≌ StackActionQuotientTotal G A)
    (heqProj : eqTot.functor ⋙ stackActionQuotientProjection G A = Pseudofunctor.CoGrothendieck.forget F)
    {V : Scheme.{u}}
    {x₁ x₂ : (sliceExtension F).obj ⟨op V⟩}
    (m : x₁ ⟶ x₂) :
    (eqTot.functor.map (seHom m)).base.base.left =
      eqToHom (congrArg Comma.left (CategoryTheory.Functor.congr_obj heqProj (seObj x₁))) ≫
        eqToHom (seEq x₁) ≫ eqToHom (seEq x₂).symm ≫
        eqToHom (congrArg Comma.left (CategoryTheory.Functor.congr_obj heqProj (seObj x₂))).symm := by
  have heqL : ∀ {A₁ A₂ : Over S} (h : A₁ = A₂),
      (eqToHom h).left = eqToHom (congrArg Comma.left h) := by rintro A₁ _ rfl; rfl
  have htm_b : (eqTot.functor.map (seHom m)).base.base =
      eqToHom (CategoryTheory.Functor.congr_obj heqProj (seObj x₁)) ≫ (seHom m).base ≫
        eqToHom (CategoryTheory.Functor.congr_obj heqProj (seObj x₂)).symm :=
    CategoryTheory.Functor.congr_hom heqProj (seHom m)
  have h2 : (seHom m).base.left = eqToHom (seEq x₁) ≫ 𝟙 V ≫ eqToHom (seEq x₂).symm := by
    have h := sliceExtensionTotalComparison_base_left F
      ((Pseudofunctor.CoGrothendieck.ι (sliceExtension F) V).map m)
    erw [seMap_vertical] at h
    exact h
  have h2' : (seHom m).base.left = eqToHom (seEq x₁) ≫ eqToHom (seEq x₂).symm :=
    h2.trans (congrArg (eqToHom _ ≫ ·) (Category.id_comp _))
  have hL : (eqTot.functor.map (seHom m)).base.base.left =
      (eqToHom (CategoryTheory.Functor.congr_obj heqProj (seObj x₁))).left ≫
        (seHom m).base.left ≫
        (eqToHom (CategoryTheory.Functor.congr_obj heqProj (seObj x₂)).symm).left :=
    (congrArg Over.Hom.left htm_b).trans ((Over.comp_left _ _).trans (congrArg (_ ≫ ·) (Over.comp_left _ _)))
  exact hL.trans ((congrArg (· ≫ _) (heqL _)).trans
    (congrArg (_ ≫ ·) ((congrArg (· ≫ _) h2').trans
      ((congrArg (_ ≫ ·) (heqL _)).trans (Category.assoc _ _ _)))))

/-- Base scheme map of the Cartesian lift in `sliceExtension F` over `f : V ⟶ Bb.left`. -/
private lemma sliceExtension_cartesianLift_base_left
    (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    {Bb : Over S} (zfib : F.obj ⟨op Bb⟩) {V : Scheme.{u}} (f : V ⟶ Bb.left) :
    let y₀ : (sliceExtension F).obj ⟨op Bb.left⟩ := SliceExtension.mk (F := F) Bb.hom zfib
    let xf : (sliceExtension F).obj ⟨op V⟩ := (Pseudofunctor.CoGrothendieck.domainCartesianLift y₀ f).fiber
    let kf : seObj xf ⟶ ⟨Bb, zfib⟩ := seMap (Pseudofunctor.CoGrothendieck.cartesianLift y₀ f)
    kf.base.left = eqToHom (seEq xf) ≫ f := by
  intro y₀ xf kf
  have h := sliceExtensionTotalComparison_base_left F (Pseudofunctor.CoGrothendieck.cartesianLift y₀ f)
  change kf.base.left = eqToHom (seEq xf) ≫ f ≫ eqToHom rfl at h
  exact h.trans (congrArg (eqToHom _ ≫ ·) (Category.comp_id f))

/-- Base composition compatibility for morphisms of `G`-torsors compatible with evaluation maps
into a fixed torsor `Pb`. -/
private lemma torsor_base_comp_of_ev_compat (G : Grp (Over S))
    {Bb : Over S} (Pb : QuotientStackObj G.X Point Bb)
    {t₁ t₂ : (quotientSlice G.X Point).CoGrothendieck}
    (tm : t₁ ⟶ t₂) (mf₁ : t₁ ⟶ ⟨Bb, Pb⟩) (mf₂ : t₂ ⟶ ⟨Bb, Pb⟩)
    (ev₁ : t₁.fiber.E ⟶ Pb.E) (ev₂ : t₂.fiber.E ⟶ Pb.E)
    (hev : ev₁ = ((torsorTotalSpace G).map tm).hom ≫ ev₂)
    (h1 : ev₁ ≫ Pb.π = t₁.fiber.π ≫ mf₁.base)
    (h2 : ev₂ ≫ Pb.π = t₂.fiber.π ≫ mf₂.base) :
    mf₁.base.left = tm.base.left ≫ mf₂.base.left := by
  have hpi_eq : t₁.fiber.π ≫ mf₁.base = t₁.fiber.π ≫ tm.base ≫ mf₂.base :=
    h1.symm.trans ((congrArg (· ≫ Pb.π) hev).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h2).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ mf₂.base) (torsorTotalSpace_isPullback (G := G) tm).w).trans
            (Category.assoc _ _ _))))))
  have hpi_left : t₁.fiber.π.left ≫ mf₁.base.left =
      t₁.fiber.π.left ≫ tm.base.left ≫ mf₂.base.left := by
    have h := congrArg Over.Hom.left hpi_eq
    rw [Over.comp_left, Over.comp_left, Over.comp_left] at h
    exact h
  exact torsor_pi_left_cancel G t₁.fiber hpi_left

/-- An endomorphism of a `G`-torsor over the identity base that commutes with a morphism into `Pb`
is the identity. -/
private lemma torsor_endo_eq_id_of_ev (G : Grp (Over S))
    {Bb : Over S} (Pb : QuotientStackObj G.X Point Bb)
    {t₁ : (quotientSlice G.X Point).CoGrothendieck}
    (tm : t₁ ⟶ t₁) (mf₁ : t₁ ⟶ ⟨Bb, Pb⟩)
    (hbase : tm.base = 𝟙 t₁.base)
    (hev : ((torsorTotalSpace G).map mf₁).hom =
      ((torsorTotalSpace G).map tm).hom ≫ ((torsorTotalSpace G).map mf₁).hom) :
    tm = 𝟙 t₁ := by
  have hpb := torsorTotalSpace_isPullback (G := G) mf₁
  have htot_eq : ((torsorTotalSpace G).map tm).hom = 𝟙 t₁.fiber.E := by
    apply hpb.hom_ext
    · exact hev.symm.trans (Category.id_comp _).symm
    · exact ((torsorTotalSpace_isPullback (G := G) tm).w.trans
        ((congrArg (t₁.fiber.π ≫ ·) hbase).trans (Category.comp_id _))).trans
        (Category.id_comp _).symm
  have htm_eq_id : ∀ (φ ψ : t₁ ⟶ t₁),
      φ.base = ψ.base → ((torsorTotalSpace G).map φ).hom = ((torsorTotalSpace G).map ψ).hom → φ = ψ := by
    rintro ⟨fb, ff⟩ ⟨gb, gf⟩ hb ht
    dsimp only at hb ht
    subst hb
    let m₁ : t₁.fiber ⟶ QuotientStack.pullbackObj fb t₁.fiber := ff
    let m₂ : t₁.fiber ⟶ QuotientStack.pullbackObj fb t₁.fiber := gf
    have huf : m₁.u = m₂.u := pullback.hom_ext ht (m₁.overT.trans m₂.overT.symm)
    have hfeq : m₁ = m₂ := QuotientStackHom.ext huf
    change (⟨fb, m₁⟩ : t₁ ⟶ t₁) = ⟨fb, m₂⟩
    rw [hfeq]
  exact htm_eq_id tm (𝟙 t₁) hbase (by rw [htot_eq, CategoryTheory.Functor.map_id]; rfl)

/-- Base equality of two `V`-points from compatible lifts over an abstract projection
`G₁ ⋙ Q = forget F`. -/
private lemma actionQuotient_point_full_eq_aux
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {E : Type*} [Category E]
    (G₁ : F.CoGrothendieck ⥤ E) (Q : E ⥤ Over S)
    (heqProj : G₁ ⋙ Q = Pseudofunctor.CoGrothendieck.forget F)
    {Bb : Over S} (zfib : F.obj ⟨op Bb⟩) {V : Scheme.{u}} {f₁ f₂ : V ⟶ Bb.left}
    {x₁ x₂ : (sliceExtension F).obj ⟨op V⟩}
    (kf₁ : seObj x₁ ⟶ ⟨Bb, zfib⟩) (kf₂ : seObj x₂ ⟶ ⟨Bb, zfib⟩)
    (hkf₁ : kf₁.base.left = eqToHom (seEq x₁) ≫ f₁)
    (hkf₂ : kf₂.base.left = eqToHom (seEq x₂) ≫ f₂)
    (m₁ : Q.obj (G₁.obj (seObj x₁)) ⟶ Bb) (m₂ : Q.obj (G₁.obj (seObj x₂)) ⟶ Bb)
    (mt : Q.obj (G₁.obj (seObj x₁)) ⟶ Q.obj (G₁.obj (seObj x₂)))
    (h1_mb : m₁ = eqToHom (CategoryTheory.Functor.congr_obj heqProj (seObj x₁)) ≫ kf₁.base)
    (h2_mb : m₂ = eqToHom (CategoryTheory.Functor.congr_obj heqProj (seObj x₂)) ≫ kf₂.base)
    (htm_left : mt.left = eqToHom (congrArg Comma.left (CategoryTheory.Functor.congr_obj heqProj (seObj x₁))) ≫
      eqToHom (seEq x₁) ≫ eqToHom (seEq x₂).symm ≫
      eqToHom (congrArg Comma.left (CategoryTheory.Functor.congr_obj heqProj (seObj x₂))).symm)
    (hM : m₁.left = mt.left ≫ m₂.left) :
    f₁ = f₂ := by
  have h1_b := over_comp_eqToHom_left (CategoryTheory.Functor.congr_obj heqProj (seObj x₁)) (seEq x₁) h1_mb hkf₁
  have h2_b := over_comp_eqToHom_left (CategoryTheory.Functor.congr_obj heqProj (seObj x₂)) (seEq x₂) h2_mb hkf₂
  refine eqToHom_cancel_6
    (congrArg Comma.left (CategoryTheory.Functor.congr_obj heqProj (seObj x₁)))
    (seEq x₁) (seEq x₂)
    (congrArg Comma.left (CategoryTheory.Functor.congr_obj heqProj (seObj x₂)))
    f₁ f₂ ?_
  calc
    eqToHom (congrArg Comma.left (CategoryTheory.Functor.congr_obj heqProj (seObj x₁))) ≫
        eqToHom (seEq x₁) ≫ f₁
        = Over.Hom.left m₁ := h1_b.symm
    _ = Over.Hom.left mt ≫ Over.Hom.left m₂ := hM
    _ = (eqToHom (congrArg Comma.left (CategoryTheory.Functor.congr_obj heqProj (seObj x₁))) ≫
          eqToHom (seEq x₁) ≫ eqToHom (seEq x₂).symm ≫
          eqToHom (congrArg Comma.left (CategoryTheory.Functor.congr_obj heqProj (seObj x₂))).symm) ≫
        (eqToHom (congrArg Comma.left (CategoryTheory.Functor.congr_obj heqProj (seObj x₂))) ≫
          eqToHom (seEq x₂) ≫ f₂) := by
      rw [htm_left, h2_b]

/-- Base equality of two `V`-points connected by a morphism, given lifts `kf₁, kf₂` to `⟨Bb, zfib⟩`. -/
private lemma actionQuotient_point_full_eq (G : Grp (Over S))
    {F₀ F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F₀)
    {Bb : Over S} (Pb : QuotientStackObj G.X Point Bb)
    (mkEq : ∀ {Q : Mod (Over S) G.X},
      (Q ⟶ ({ X := Pb.E, mod := Pb.act } : Mod (Over S) G.X)) → CoherentEquivariantMaps G A Q)
    (ev : ∀ {Q : Mod (Over S) G.X},
      CoherentEquivariantMaps G A Q → (Q ⟶ ({ X := Pb.E, mod := Pb.act } : Mod (Over S) G.X)))
    (hEvMk : ∀ {Q : Mod (Over S) G.X} (a : Q ⟶ ({ X := Pb.E, mod := Pb.act } : Mod (Over S) G.X)),
      ev (mkEq a) = a)
    (hEqOfHom : ∀ {Q : Mod (Over S) G.X} {f₁ f₂ : CoherentEquivariantMaps G A Q}, (f₁ ⟶ f₂) → ev f₁ = ev f₂)
    (hEvPre : ∀ {Q₁ Q₂ : Mod (Over S) G.X} (m : Q₁ ⟶ Q₂) (f : CoherentEquivariantMaps G A Q₂),
      ev ((coherentEquivariantMapsPrecomp G A m).obj f) = m ≫ ev f)
    (eqTot : F.CoGrothendieck ≌ StackActionQuotientTotal G A)
    (heqProj : eqTot.functor ⋙ stackActionQuotientProjection G A = Pseudofunctor.CoGrothendieck.forget F)
    (zfib : F.obj ⟨op Bb⟩)
    (isoZ₀ : eqTot.functor.obj ⟨Bb, zfib⟩ ≅
      ⟨⟨Bb, Pb⟩, mkEq (𝟙 ({ X := Pb.E, mod := Pb.act } : Mod (Over S) G.X))⟩)
    (hisoZ₀_base : (stackActionQuotientProjection G A).map isoZ₀.hom =
      eqToHom (CategoryTheory.Functor.congr_obj heqProj ⟨Bb, zfib⟩))
    {V : Scheme.{u}} {f₁ f₂ : V ⟶ Bb.left}
    {x₁ x₂ : (sliceExtension F).obj ⟨op V⟩} (m : x₁ ⟶ x₂)
    (kf₁ : seObj x₁ ⟶ ⟨Bb, zfib⟩) (kf₂ : seObj x₂ ⟶ ⟨Bb, zfib⟩)
    (hkf₁ : kf₁.base.left = eqToHom (seEq x₁) ≫ f₁)
    (hkf₂ : kf₂.base.left = eqToHom (seEq x₂) ≫ f₂) :
    f₁ = f₂ := by
  let z₁ := seObj x₁
  let z₂ := seObj x₂
  let t₁ := eqTot.functor.obj z₁
  let t₂ := eqTot.functor.obj z₂
  let tm : t₁ ⟶ t₂ := eqTot.functor.map (seHom m)
  have htm_ev : ev t₁.fiber = (torsorTotalSpace G).map tm.base ≫ ev t₂.fiber :=
    (hEqOfHom tm.fiber).trans (hEvPre ((torsorTotalSpace G).map tm.base) t₂.fiber)
  have htm_base_left := actionQuotient_point_hom_base_left G A eqTot heqProj m
  let mf₁ := eqTot.functor.map kf₁ ≫ isoZ₀.hom
  let mf₂ := eqTot.functor.map kf₂ ≫ isoZ₀.hom
  have h1_pi' := stackActionQuotientTotal_ev_pi G A Pb mkEq ev hEvMk hEqOfHom hEvPre t₁ mf₁
  have h2_pi' := stackActionQuotientTotal_ev_pi G A Pb mkEq ev hEvMk hEqOfHom hEvPre t₂ mf₂
  have hi' := comp_eqToHom_rfl_of_eq hisoZ₀_base
  have h1_mb : mf₁.base.base = eqToHom (CategoryTheory.Functor.congr_obj heqProj z₁) ≫ kf₁.base :=
    eq_of_comp_eqToHom_rfl (functor_comp_map_base_of_iso heqProj kf₁ isoZ₀.hom rfl hi')
  have h2_mb : mf₂.base.base = eqToHom (CategoryTheory.Functor.congr_obj heqProj z₂) ≫ kf₂.base :=
    eq_of_comp_eqToHom_rfl (functor_comp_map_base_of_iso heqProj kf₂ isoZ₀.hom rfl hi')
  have hM := torsor_base_comp_of_ev_compat G Pb tm.base mf₁.base mf₂.base
    (ev t₁.fiber).hom (ev t₂.fiber).hom (congrArg Mod.Hom.hom htm_ev) h1_pi' h2_pi'
  exact actionQuotient_point_full_eq_aux eqTot.functor (stackActionQuotientProjection G A)
    heqProj zfib kf₁ kf₂ hkf₁ hkf₂ mf₁.base.base mf₂.base.base tm.base.base
    h1_mb h2_mb htm_base_left hM

/-- Any vertical endomorphism `m : x ⟶ x` in `(sliceExtension F).obj ⟨op V⟩` is the identity
once `seObj x` admits a morphism `kf : seObj x ⟶ ⟨Bb, zfib⟩`. -/
private lemma actionQuotient_point_full_id (G : Grp (Over S))
    {F₀ F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F₀)
    {Bb : Over S} (Pb : QuotientStackObj G.X Point Bb)
    (mkEq : ∀ {Q : Mod (Over S) G.X},
      (Q ⟶ ({ X := Pb.E, mod := Pb.act } : Mod (Over S) G.X)) → CoherentEquivariantMaps G A Q)
    (ev : ∀ {Q : Mod (Over S) G.X},
      CoherentEquivariantMaps G A Q → (Q ⟶ ({ X := Pb.E, mod := Pb.act } : Mod (Over S) G.X)))
    (hEvMk : ∀ {Q : Mod (Over S) G.X} (a : Q ⟶ ({ X := Pb.E, mod := Pb.act } : Mod (Over S) G.X)),
      ev (mkEq a) = a)
    (hEqOfHom : ∀ {Q : Mod (Over S) G.X} {f₁ f₂ : CoherentEquivariantMaps G A Q}, (f₁ ⟶ f₂) → ev f₁ = ev f₂)
    (hSubEq : ∀ {Q : Mod (Over S) G.X} {f₁ f₂ : CoherentEquivariantMaps G A Q}, Subsingleton (f₁ ⟶ f₂))
    (hEvPre : ∀ {Q₁ Q₂ : Mod (Over S) G.X} (m : Q₁ ⟶ Q₂) (f : CoherentEquivariantMaps G A Q₂),
      ev ((coherentEquivariantMapsPrecomp G A m).obj f) = m ≫ ev f)
    (eqTot : F.CoGrothendieck ≌ StackActionQuotientTotal G A)
    (heqProj : eqTot.functor ⋙ stackActionQuotientProjection G A = Pseudofunctor.CoGrothendieck.forget F)
    (zfib : F.obj ⟨op Bb⟩)
    (isoZ₀ : eqTot.functor.obj ⟨Bb, zfib⟩ ≅
      ⟨⟨Bb, Pb⟩, mkEq (𝟙 ({ X := Pb.E, mod := Pb.act } : Mod (Over S) G.X))⟩)
    {V : Scheme.{u}} (x : (sliceExtension F).obj ⟨op V⟩) (m : x ⟶ x)
    (kf : seObj x ⟶ ⟨Bb, zfib⟩) :
    m = 𝟙 x := by
  let z₁ := seObj x
  let t₁ := eqTot.functor.obj z₁
  let tm : t₁ ⟶ t₁ := eqTot.functor.map (seHom m)
  have htm_ev : ev t₁.fiber = (torsorTotalSpace G).map tm.base ≫ ev t₁.fiber :=
    (hEqOfHom tm.fiber).trans (hEvPre ((torsorTotalSpace G).map tm.base) t₁.fiber)
  have htm_b_id : tm.base.base = 𝟙 t₁.base.base :=
    over_endo_eq_id_of_left _ _ tm.base.base (actionQuotient_point_hom_base_left G A eqTot heqProj m)
  let mf₁ := eqTot.functor.map kf ≫ isoZ₀.hom
  have h1_ev := stackActionQuotientTotal_ev_eq G A Pb mkEq ev hEvMk hEqOfHom hEvPre t₁ mf₁
  have htm_ev' : ((torsorTotalSpace G).map mf₁.base).hom =
      ((torsorTotalSpace G).map tm.base).hom ≫ ((torsorTotalSpace G).map mf₁.base).hom := by
    have h := congrArg Mod.Hom.hom htm_ev
    change (ev t₁.fiber).hom = ((torsorTotalSpace G).map tm.base).hom ≫ (ev t₁.fiber).hom at h
    rw [h1_ev] at h
    exact h
  have htm_base_id : tm.base = 𝟙 t₁.base :=
    torsor_endo_eq_id_of_ev G Pb tm.base mf₁.base htm_b_id htm_ev'
  apply SliceExtension.hom_ext
  apply eqTot.functor.map_injective
  change tm = eqTot.functor.map (𝟙 z₁)
  rw [CategoryTheory.Functor.map_id]
  exact coGrothendieck_hom_eq_of_base_subsingleton _ (fun _ _ _ => hSubEq) htm_base_id

/-- Fullness on `V`-points of the 2-Yoneda map `eL : h_{Bb} ⟶ StackOver.ofSlice F`. -/
private lemma actionQuotient_point_full (G : Grp (Over S))
    {F₀ F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hS : F.IsStack (Scheme.fppfTopology.over S))
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F₀)
    {Bb : Over S} (Pb : QuotientStackObj G.X Point Bb)
    (mkEq : ∀ {Q : Mod (Over S) G.X},
      (Q ⟶ ({ X := Pb.E, mod := Pb.act } : Mod (Over S) G.X)) → CoherentEquivariantMaps G A Q)
    (ev : ∀ {Q : Mod (Over S) G.X},
      CoherentEquivariantMaps G A Q → (Q ⟶ ({ X := Pb.E, mod := Pb.act } : Mod (Over S) G.X)))
    (hEvMk : ∀ {Q : Mod (Over S) G.X} (a : Q ⟶ ({ X := Pb.E, mod := Pb.act } : Mod (Over S) G.X)),
      ev (mkEq a) = a)
    (hEqOfHom : ∀ {Q : Mod (Over S) G.X} {f₁ f₂ : CoherentEquivariantMaps G A Q}, (f₁ ⟶ f₂) → ev f₁ = ev f₂)
    (hSubEq : ∀ {Q : Mod (Over S) G.X} {f₁ f₂ : CoherentEquivariantMaps G A Q}, Subsingleton (f₁ ⟶ f₂))
    (hEvPre : ∀ {Q₁ Q₂ : Mod (Over S) G.X} (m : Q₁ ⟶ Q₂) (f : CoherentEquivariantMaps G A Q₂),
      ev ((coherentEquivariantMapsPrecomp G A m).obj f) = m ≫ ev f)
    (eqTot : F.CoGrothendieck ≌ StackActionQuotientTotal G A)
    (heqProj : eqTot.functor ⋙ stackActionQuotientProjection G A = Pseudofunctor.CoGrothendieck.forget F)
    (zfib : F.obj ⟨op Bb⟩)
    (isoZ₀ : eqTot.functor.obj ⟨Bb, zfib⟩ ≅
      ⟨⟨Bb, Pb⟩, mkEq (𝟙 ({ X := Pb.E, mod := Pb.act } : Mod (Over S) G.X))⟩)
    (hisoZ₀_base : (stackActionQuotientProjection G A).map isoZ₀.hom =
      eqToHom (CategoryTheory.Functor.congr_obj heqProj ⟨Bb, zfib⟩))
    (V : Scheme.{u}) :
    let y₀ : (StackOver.ofSlice F hG hS).X.toSchPseudofunctor.obj ⟨op Bb.left⟩ :=
      SliceExtension.mk (F := F) Bb.hom zfib
    let eL : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj Bb.left) ⟶
        (StackOver.ofSlice F hG hS).X.toSchPseudofunctor :=
      projectiveBundlePoint (Y := (StackOver.ofSlice F hG hS).X) ⟨Bb.left, y₀⟩
    (eL.app ⟨op V⟩).toFunctor.Full := by
  intro y₀ eL
  refine ⟨fun {x y} m => ?_⟩
  rcases x with ⟨⟨f₁⟩⟩
  rcases y with ⟨⟨f₂⟩⟩
  let y₀' : (sliceExtension F).obj ⟨op Bb.left⟩ := SliceExtension.mk (F := F) Bb.hom zfib
  let x₁ : (sliceExtension F).obj ⟨op V⟩ := (Pseudofunctor.CoGrothendieck.domainCartesianLift y₀' f₁).fiber
  let x₂ : (sliceExtension F).obj ⟨op V⟩ := (Pseudofunctor.CoGrothendieck.domainCartesianLift y₀' f₂).fiber
  let m' : x₁ ⟶ x₂ := m
  let kf₁ : seObj x₁ ⟶ ⟨Bb, zfib⟩ := seMap (Pseudofunctor.CoGrothendieck.cartesianLift y₀' f₁)
  let kf₂ : seObj x₂ ⟶ ⟨Bb, zfib⟩ := seMap (Pseudofunctor.CoGrothendieck.cartesianLift y₀' f₂)
  have hf_eq : f₁ = f₂ :=
    actionQuotient_point_full_eq G A Pb mkEq ev hEvMk hEqOfHom hEvPre
      eqTot heqProj zfib isoZ₀ hisoZ₀_base m' kf₁ kf₂
      (sliceExtension_cartesianLift_base_left F zfib f₁)
      (sliceExtension_cartesianLift_base_left F zfib f₂)
  subst hf_eq
  have hm'_id : m' = 𝟙 x₁ :=
    actionQuotient_point_full_id G A Pb mkEq ev hEvMk hEqOfHom hSubEq hEvPre
      eqTot heqProj zfib isoZ₀ x₁ m' kf₁
  refine ⟨𝟙 _, ?_⟩
  exact (CategoryTheory.Functor.map_id (eL.app ⟨op V⟩).toFunctor (ptObj f₁)).trans hm'_id.symm

/-- Given two `G`-torsors `Q₁` over `U₁` and `Q₂` over `U₂ = U₁` both mapping `G`-equivariantly
to `Pb` over `Bb` along the same base morphism `fOver : U₂ ⟶ Bb`, construct a `G`-torsor
morphism `jBase : ⟨U₁, Q₁⟩ ⟶ ⟨U₂, Q₂⟩` over `eqToHom hU` intertwining the equivariant maps. -/
private lemma torsor_iso_of_common_equivariant_map (G : Grp (Over S))
    {Bb U₁ U₂ : Over S} (Pb : QuotientStackObj G.X Point Bb)
    (Q₁ : QuotientStackObj G.X Point U₁) (Q₂ : QuotientStackObj G.X Point U₂)
    (hU : U₁ = U₂) (fOver : U₂ ⟶ Bb)
    (eps₂ : Q₂.E ⟶ Pb.E) [heps₂ : IsModHom G.X eps₂]
    (hfOver : Q₂.π ≫ fOver = eps₂ ≫ Pb.π)
    (m : (⟨U₁, Q₁⟩ : (quotientSlice G.X Point).CoGrothendieck) ⟶ ⟨Bb, Pb⟩)
    (hm_b : m.base = eqToHom hU ≫ fOver) :
    ∃ jBase : (⟨U₁, Q₁⟩ : (quotientSlice G.X Point).CoGrothendieck) ⟶ ⟨U₂, Q₂⟩,
      jBase.base = eqToHom hU ∧
      ((torsorTotalSpace G).map jBase).hom ≫ eps₂ = ((torsorTotalSpace G).map m).hom := by
  subst hU
  have hm_b' : m.base = fOver := hm_b.trans (Category.id_comp fOver)
  let Q_Pb : QuotientStackObj G.X Pb.E U₁ :=
    { E := Q₂.E, act := Q₂.act, π := Q₂.π, isTorsor := Q₂.isTorsor,
      eps := eps₂, isEquivariant := heps₂ }
  obtain ⟨eQ, heQ⟩ := stackActionMixedTorsor_isoPullback G Pb Q_Pb fOver hfOver.symm
  have hpb_m := torsorTotalSpace_isPullback (G := G) m
  have hm_w : ((torsorTotalSpace G).map m).hom ≫ Pb.π = Q₁.π ≫ fOver :=
    hpb_m.w.trans (congrArg (Q₁.π ≫ ·) hm_b')
  let uHom : Q₁.E ⟶ pullback Pb.π fOver := pullback.lift ((torsorTotalSpace G).map m).hom Q₁.π hm_w
  let uInv : pullback Pb.π fOver ⟶ Q₁.E :=
    hpb_m.lift (pullback.fst Pb.π fOver) (pullback.snd Pb.π fOver)
      (pullback.condition.trans (congrArg (pullback.snd Pb.π fOver ≫ ·) hm_b'.symm))
  let eTfPb : Q₁.E ≅ pullback Pb.π fOver :=
    { hom := uHom
      inv := uInv
      hom_inv_id := by
        apply hpb_m.hom_ext
        · exact (Category.assoc uHom uInv _).trans
            ((congrArg (uHom ≫ ·) (hpb_m.lift_fst _ _ _)).trans
              ((pullback.lift_fst _ _ _).trans (Category.id_comp _).symm))
        · exact (Category.assoc uHom uInv _).trans
            ((congrArg (uHom ≫ ·) (hpb_m.lift_snd _ _ _)).trans
              ((pullback.lift_snd _ _ _).trans (Category.id_comp _).symm))
      inv_hom_id := by
        apply pullback.hom_ext
        · exact (Category.assoc uInv uHom _).trans
            ((congrArg (uInv ≫ ·) (pullback.lift_fst _ _ _)).trans
              ((hpb_m.lift_fst _ _ _).trans (Category.id_comp _).symm))
        · exact (Category.assoc uInv uHom _).trans
            ((congrArg (uInv ≫ ·) (pullback.lift_snd _ _ _)).trans
              ((hpb_m.lift_snd _ _ _).trans (Category.id_comp _).symm)) }
  let jE : Q₁.E ≅ Q₂.E := eTfPb ≪≫ eQ.symm
  have hjE_eps : jE.hom ≫ eps₂ = ((torsorTotalSpace G).map m).hom := by
    have he1 : eQ.hom ≫ pullback.fst Pb.π fOver = eps₂ := by rw [heQ, pullback.lift_fst]
    have h1 : eQ.inv ≫ eps₂ = pullback.fst Pb.π fOver := by
      rw [← he1, ← Category.assoc, eQ.inv_hom_id, Category.id_comp]
    exact (Category.assoc uHom eQ.inv eps₂).trans
      ((congrArg (uHom ≫ ·) h1).trans (pullback.lift_fst _ _ _))
  have hjE_pi : jE.hom ≫ Q₂.π = Q₁.π ≫ eqToHom rfl := by
    have he2 : eQ.hom ≫ pullback.snd Pb.π fOver = Q₂.π := by rw [heQ, pullback.lift_snd]
    have h2 : eQ.inv ≫ Q₂.π = pullback.snd Pb.π fOver := by
      rw [← he2, ← Category.assoc, eQ.inv_hom_id, Category.id_comp]
    exact (Category.assoc uHom eQ.inv Q₂.π).trans
      ((congrArg (uHom ≫ ·) h2).trans ((pullback.lift_snd _ _ _).trans (Category.comp_id Q₁.π).symm))
  have hjE_mod : IsModHom G.X jE.hom := ⟨by
    have hQ_ext : ∀ {W₀ : Over S} {u₁ u₂ : W₀ ⟶ Q₂.E},
        u₁ ≫ eps₂ = u₂ ≫ eps₂ → u₁ ≫ Q₂.π = u₂ ≫ Q₂.π → u₁ = u₂ := by
      intro W₀ u₁ u₂ h1 h2
      apply (cancel_mono eQ.hom).mp
      apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, heQ, pullback.lift_fst, h1]
      · rw [Category.assoc, Category.assoc, heQ, pullback.lift_snd, h2]
    apply hQ_ext
    · rw [Category.assoc, hjE_eps, Category.assoc, IsModHom.smul_hom]
      change γ[G.X, Q₁.E] ≫ ((torsorTotalSpace G).map m).hom =
        MonoidalCategory.whiskerLeft G.X jE.hom ≫ MonoidalCategory.whiskerLeft G.X eps₂ ≫ γ[G.X, Pb.E]
      rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hjE_eps]
      exact ((torsorTotalSpace G).map m).isModHom.smul_hom
    · rw [Category.assoc, hjE_pi, eqToHom_refl, Category.comp_id, Q₁.isTorsor.actOver,
        Category.assoc, Q₂.isTorsor.actOver]
      change CartesianMonoidalCategory.snd G.X Q₁.E ≫ Q₁.π =
        MonoidalCategory.whiskerLeft G.X jE.hom ≫ CartesianMonoidalCategory.snd G.X Q₂.E ≫ Q₂.π
      rw [← Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd, Category.assoc, hjE_pi,
        eqToHom_refl, Category.comp_id]⟩
  let jFibU : Q₁.E ⟶ (QuotientStack.pullbackObj (eqToHom (rfl : U₁ = U₁)) Q₂).E :=
    pullback.lift jE.hom Q₁.π hjE_pi
  let pFst : (QuotientStack.pullbackObj (eqToHom (rfl : U₁ = U₁)) Q₂).E ⟶ Q₂.E :=
    pullback.fst Q₂.π (eqToHom rfl)
  have hfstIso : IsIso pFst := by
    change IsIso (pullback.fst Q₂.π (eqToHom (rfl : U₁ = U₁)))
    refine ⟨⟨pullback.lift (𝟙 Q₂.E) Q₂.π (by rw [Category.id_comp, eqToHom_refl, Category.comp_id]), ?_, ?_⟩⟩
    · apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, Category.comp_id, Category.id_comp]
      · rw [Category.assoc, pullback.lift_snd, pullback.condition, eqToHom_refl,
          Category.comp_id, Category.id_comp]
    · rw [pullback.lift_fst]
  have hjFibU_iso : IsIso jFibU := by
    have hcomp : jFibU ≫ pFst = jE.hom := pullback.lift_fst _ _ _
    have hcompIso : IsIso (jFibU ≫ pFst) := by rw [hcomp]; infer_instance
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ jFibU pFst hfstIso hcompIso
  let jFibHom : Q₁ ⟶ QuotientStack.pullbackObj (eqToHom (rfl : U₁ = U₁)) Q₂ :=
    { u := jFibU
      overT := pullback.lift_snd _ _ _
      isIso := hjFibU_iso
      equivariant := ⟨by
        apply pullback.hom_ext
        · change (γ[G.X, Q₁.E] ≫ jFibU) ≫ pFst =
            (MonoidalCategory.whiskerLeft G.X jFibU ≫ (QuotientStack.pullbackObj (eqToHom rfl) Q₂).act.smul) ≫ pFst
          have hpb_fst : jFibU ≫ pFst = jE.hom := pullback.lift_fst _ _ _
          rw [Category.assoc, Category.assoc, hpb_fst]
          have hfst : (QuotientStack.pullbackObj (eqToHom rfl) Q₂).act.smul ≫ pFst =
              MonoidalCategory.whiskerLeft G.X pFst ≫ γ[G.X, Q₂.E] :=
            (torsorPullbackFst_isModHom G Q₂ (eqToHom rfl)).smul_hom
          rw [hfst, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hpb_fst]
          exact hjE_mod.smul_hom
        · change (γ[G.X, Q₁.E] ≫ jFibU) ≫ (QuotientStack.pullbackObj (eqToHom rfl) Q₂).π =
            (MonoidalCategory.whiskerLeft G.X jFibU ≫ (QuotientStack.pullbackObj (eqToHom rfl) Q₂).act.smul) ≫
              (QuotientStack.pullbackObj (eqToHom rfl) Q₂).π
          rw [Category.assoc, Category.assoc]
          have hpb_snd : jFibU ≫ (QuotientStack.pullbackObj (eqToHom rfl) Q₂).π = Q₁.π := pullback.lift_snd _ _ _
          have hact := (QuotientStack.pullbackObj (eqToHom rfl) Q₂).isTorsor.actOver
          rw [hpb_snd, hact, ← Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd, Category.assoc,
            hpb_snd, Q₁.isTorsor.actOver]⟩
      commutes := by
        apply Over.OverMorphism.ext
        have h1 : jFibU.left ≫ (QuotientStack.pullbackObj (eqToHom rfl) Q₂).eps.left =
            (jFibU ≫ (QuotientStack.pullbackObj (eqToHom rfl) Q₂).eps).left ≫ 𝟙 S :=
          (Over.comp_left _ _).symm.trans (Category.comp_id _).symm
        have h2 : Q₁.eps.left = Q₁.eps.left ≫ 𝟙 S := (Category.comp_id _).symm
        exact h1.trans (((jFibU ≫ (QuotientStack.pullbackObj (eqToHom rfl) Q₂).eps).w.trans
          Q₁.eps.w.symm).trans h2.symm) }
  let jBase : (⟨U₁, Q₁⟩ : (quotientSlice G.X Point).CoGrothendieck) ⟶ ⟨U₁, Q₂⟩ := ⟨eqToHom rfl, jFibHom⟩
  refine ⟨jBase, rfl, ?_⟩
  have htot : ((torsorTotalSpace G).map jBase).hom = jE.hom := pullback.lift_fst _ _ _
  exact (congrArg (· ≫ eps₂) htot).trans hjE_eps

/-- Base equality `(seObj xf).base = (seObj x).base` in `sliceExtension F` from compatible lifts to
`Bb`. -/
private lemma sliceExtension_base_eq_of_lift
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {Bb : Over S} {zfib : F.obj ⟨op Bb⟩} {V : Scheme.{u}}
    (x xf : (sliceExtension F).obj ⟨op V⟩)
    {Ux : Over S} (hUx : Ux = (seObj x).base)
    (fOver : Ux ⟶ Bb) (f : V ⟶ Bb.left)
    (hf_eq : f = eqToHom ((congrArg Comma.left hUx).trans (seEq x)).symm ≫ fOver.left)
    (kf : seObj xf ⟶ ⟨Bb, zfib⟩) (hkf : kf.base.left = eqToHom (seEq xf) ≫ f) :
    (seObj xf).base = (seObj x).base := by
  have hStrF : SliceExtension.g xf = f ≫ Bb.hom := by
    have hw := kf.base.w
    have hSliceG : ∀ (c : (sliceExtension F).obj ⟨op V⟩),
        SliceExtension.g c = eqToHom (seEq c).symm ≫ (seObj c).base.hom := by
      intro c; rcases c with ⟨z, hz⟩; cases hz; exact (Category.id_comp z.base.hom).symm
    calc SliceExtension.g xf
        = eqToHom (seEq xf).symm ≫ (seObj xf).base.hom := hSliceG xf
      _ = eqToHom (seEq xf).symm ≫ kf.base.left ≫ Bb.hom :=
          congrArg (eqToHom (seEq xf).symm ≫ ·) hw.symm
      _ = eqToHom (seEq xf).symm ≫ (eqToHom (seEq xf) ≫ f) ≫ Bb.hom :=
          congrArg (fun u => eqToHom (seEq xf).symm ≫ u ≫ Bb.hom) hkf
      _ = (eqToHom (seEq xf).symm ≫ eqToHom (seEq xf)) ≫ f ≫ Bb.hom := by
          simp only [Category.assoc]
      _ = f ≫ Bb.hom := by rw [eqToHom_trans, eqToHom_refl, Category.id_comp]
  have hzx_g : SliceExtension.g x = f ≫ Bb.hom := by
    subst hUx
    have hw : fOver.left ≫ Bb.hom = (seObj x).base.hom := fOver.w
    have hx_g : SliceExtension.g x = eqToHom (seEq x).symm ≫ (seObj x).base.hom := by
      rcases x with ⟨z, hz⟩; cases hz; exact (Category.id_comp z.base.hom).symm
    calc SliceExtension.g x
        = eqToHom (seEq x).symm ≫ (seObj x).base.hom := hx_g
      _ = eqToHom (seEq x).symm ≫ fOver.left ≫ Bb.hom := by rw [← hw]
      _ = (eqToHom (seEq x).symm ≫ fOver.left) ≫ Bb.hom := (Category.assoc _ _ _).symm
      _ = f ≫ Bb.hom := by rw [hf_eq]
  have hmk1 := congrArg (fun c => (seObj c).base) (SliceExtension.mk_eta xf)
  have hmk2 := congrArg (fun c => (seObj c).base) (SliceExtension.mk_eta x)
  change Over.mk (SliceExtension.g xf) = (seObj xf).base at hmk1
  change Over.mk (SliceExtension.g x) = (seObj x).base at hmk2
  rw [← hmk1, ← hmk2, hStrF, hzx_g]

/-- Base compatibility for a descended morphism `fOver : U ⟶ Bb` over an abstract projection
`G₁ ⋙ Q = forget F`. -/
private lemma actionQuotient_point_essSurj_base_aux
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {E : Type*} [Category E]
    (G₁ : F.CoGrothendieck ⥤ E) (Q : E ⥤ Over S)
    (heqProj : G₁ ⋙ Q = Pseudofunctor.CoGrothendieck.forget F)
    {Bb : Over S} (zfib : F.obj ⟨op Bb⟩) {V : Scheme.{u}}
    (x xf : (sliceExtension F).obj ⟨op V⟩)
    (fOver : Q.obj (G₁.obj (seObj x)) ⟶ Bb)
    (f : V ⟶ Bb.left)
    (hf_eq : f = eqToHom ((congrArg Comma.left
      (CategoryTheory.Functor.congr_obj heqProj (seObj x))).trans (seEq x)).symm ≫ fOver.left)
    (kf : seObj xf ⟶ ⟨Bb, zfib⟩)
    (hkf : kf.base.left = eqToHom (seEq xf) ≫ f)
    (m : Q.obj (G₁.obj (seObj xf)) ⟶ Bb)
    (hm : m = eqToHom (CategoryTheory.Functor.congr_obj heqProj (seObj xf)) ≫ kf.base) :
    ∃ hBaseEq : Q.obj (G₁.obj (seObj xf)) = Q.obj (G₁.obj (seObj x)),
      m = eqToHom hBaseEq ≫ fOver := by
  have h1 : Q.obj (G₁.obj (seObj xf)) = (seObj xf).base :=
    CategoryTheory.Functor.congr_obj heqProj (seObj xf)
  have h2 : Q.obj (G₁.obj (seObj x)) = (seObj x).base :=
    CategoryTheory.Functor.congr_obj heqProj (seObj x)
  have hBaseEq : Q.obj (G₁.obj (seObj xf)) = Q.obj (G₁.obj (seObj x)) :=
    h1.trans ((sliceExtension_base_eq_of_lift x xf h2 fOver f hf_eq kf hkf).trans h2.symm)
  have hf_b := over_comp_eqToHom_left h1 (seEq xf) hm hkf
  exact ⟨hBaseEq, over_hom_eq_eqToHom_comp hBaseEq (congrArg Comma.left h1) (seEq xf)
    ((congrArg Comma.left h2).trans (seEq x)) hf_eq hf_b⟩

/-- Construct a morphism `xf ⟶ x` in `(sliceExtension F).obj ⟨op V⟩` from a descended base map
`fOver` and a lift `kf : seObj xf ⟶ ⟨Bb, zfib⟩`. -/
private lemma actionQuotient_point_essSurj_of_lift (G : Grp (Over S))
    {F₀ F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F₀)
    {Bb : Over S} (Pb : QuotientStackObj G.X Point Bb)
    (mkEq : ∀ {Q : Mod (Over S) G.X},
      (Q ⟶ ({ X := Pb.E, mod := Pb.act } : Mod (Over S) G.X)) → CoherentEquivariantMaps G A Q)
    (ev : ∀ {Q : Mod (Over S) G.X},
      CoherentEquivariantMaps G A Q → (Q ⟶ ({ X := Pb.E, mod := Pb.act } : Mod (Over S) G.X)))
    (hEvMk : ∀ {Q : Mod (Over S) G.X} (a : Q ⟶ ({ X := Pb.E, mod := Pb.act } : Mod (Over S) G.X)),
      ev (mkEq a) = a)
    (hEqOfHom : ∀ {Q : Mod (Over S) G.X} {f₁ f₂ : CoherentEquivariantMaps G A Q}, (f₁ ⟶ f₂) → ev f₁ = ev f₂)
    (hEqOfEv : ∀ {Q : Mod (Over S) G.X} {f₁ f₂ : CoherentEquivariantMaps G A Q}, ev f₁ = ev f₂ → f₁ = f₂)
    (hEvPre : ∀ {Q₁ Q₂ : Mod (Over S) G.X} (m : Q₁ ⟶ Q₂) (f : CoherentEquivariantMaps G A Q₂),
      ev ((coherentEquivariantMapsPrecomp G A m).obj f) = m ≫ ev f)
    (eqTot : F.CoGrothendieck ≌ StackActionQuotientTotal G A)
    (heqProj : eqTot.functor ⋙ stackActionQuotientProjection G A = Pseudofunctor.CoGrothendieck.forget F)
    (zfib : F.obj ⟨op Bb⟩)
    (isoZ₀ : eqTot.functor.obj ⟨Bb, zfib⟩ ≅
      ⟨⟨Bb, Pb⟩, mkEq (𝟙 ({ X := Pb.E, mod := Pb.act } : Mod (Over S) G.X))⟩)
    (hisoZ₀_base : (stackActionQuotientProjection G A).map isoZ₀.hom =
      eqToHom (CategoryTheory.Functor.congr_obj heqProj ⟨Bb, zfib⟩))
    {V : Scheme.{u}}
    (x xf : (sliceExtension F).obj ⟨op V⟩)
    (fOver : (eqTot.functor.obj (seObj x)).base.base ⟶ Bb)
    (hfOver : (eqTot.functor.obj (seObj x)).base.fiber.π ≫ fOver =
      (ev (eqTot.functor.obj (seObj x)).fiber).hom ≫ Pb.π)
    (f : V ⟶ Bb.left)
    (hf_eq : f = eqToHom ((congrArg Comma.left
      (CategoryTheory.Functor.congr_obj heqProj (seObj x))).trans (seEq x)).symm ≫ fOver.left)
    (kf : seObj xf ⟶ ⟨Bb, zfib⟩)
    (hkf : kf.base.left = eqToHom (seEq xf) ≫ f) :
    Nonempty (xf ⟶ x) := by
  let zx := seObj x
  let tx := eqTot.functor.obj zx
  let U : Over S := tx.base.base
  let Q : QuotientStackObj G.X Point U := tx.base.fiber
  let eps : ({ X := Q.E, mod := Q.act } : Mod (Over S) G.X) ⟶ { X := Pb.E, mod := Pb.act } := ev tx.fiber
  have : IsModHom G.X eps.hom := eps.isModHom
  let zf := seObj xf
  let tf := eqTot.functor.obj zf
  let mf := eqTot.functor.map kf ≫ isoZ₀.hom
  have hf_ev := stackActionQuotientTotal_ev_eq G A Pb mkEq ev hEvMk hEqOfHom hEvPre tf mf
  have hi' := comp_eqToHom_rfl_of_eq hisoZ₀_base
  have hf_mb : mf.base.base = eqToHom (CategoryTheory.Functor.congr_obj heqProj zf) ≫ kf.base :=
    eq_of_comp_eqToHom_rfl (functor_comp_map_base_of_iso heqProj kf isoZ₀.hom rfl hi')
  obtain ⟨hBaseEq, hmf_eq⟩ := actionQuotient_point_essSurj_base_aux eqTot.functor
    (stackActionQuotientProjection G A) heqProj zfib x xf fOver f hf_eq kf hkf mf.base.base hf_mb
  obtain ⟨jBase, hjBase_b, hjBase_eps⟩ :=
    torsor_iso_of_common_equivariant_map G Pb tf.base.fiber Q hBaseEq fOver eps.hom hfOver mf.base hmf_eq
  have hjFib_eq : tf.fiber =
      (coherentEquivariantMapsPrecomp G A ((torsorTotalSpace G).map jBase)).obj tx.fiber := by
    apply hEqOfEv
    have hmod : ev tf.fiber = (torsorTotalSpace G).map jBase ≫ ev tx.fiber :=
      Mod.Hom.ext (hf_ev.trans hjBase_eps.symm)
    exact hmod.trans (hEvPre ((torsorTotalSpace G).map jBase) tx.fiber).symm
  let jTot : tf ⟶ tx := ⟨jBase, eqToHom hjFib_eq⟩
  let jZ : zf ⟶ zx := eqTot.functor.preimage jTot
  have hjZ_map : eqTot.functor.map jZ = jTot := eqTot.functor.map_preimage jTot
  have hjB : jZ.base = eqToHom (CategoryTheory.Functor.congr_obj heqProj zf).symm ≫
      jBase.base ≫ eqToHom (CategoryTheory.Functor.congr_obj heqProj zx) := by
    have h := Stacks.CategoryTheory.Functor.map_eq_of_comp_eq
      (Pseudofunctor.CoGrothendieck.forget F) (stackActionQuotientProjection G A)
      eqTot.functor heqProj jZ
    rw [hjZ_map] at h
    exact h
  have hjZ_lift : (totalProj F).IsHomLift (𝟙 V) jZ :=
    IsHomLift.of_fac (totalProj F) _ _ (seEq xf) (seEq x)
      (over_lift_fac_of_eqToHom hBaseEq
        (CategoryTheory.Functor.congr_obj heqProj zf)
        (CategoryTheory.Functor.congr_obj heqProj zx)
        (seEq xf) (seEq x) hjB hjBase_b)
  exact ⟨⟨jZ, hjZ_lift⟩⟩

/-- Essential surjectivity on `V`-points of the 2-Yoneda map `eL : h_{Bb} ⟶ StackOver.ofSlice F`. -/
private lemma actionQuotient_point_essSurj (G : Grp (Over S))
    {F₀ F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hS : F.IsStack (Scheme.fppfTopology.over S))
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F₀)
    {Bb : Over S} (Pb : QuotientStackObj G.X Point Bb)
    (mkEq : ∀ {Q : Mod (Over S) G.X},
      (Q ⟶ ({ X := Pb.E, mod := Pb.act } : Mod (Over S) G.X)) → CoherentEquivariantMaps G A Q)
    (ev : ∀ {Q : Mod (Over S) G.X},
      CoherentEquivariantMaps G A Q → (Q ⟶ ({ X := Pb.E, mod := Pb.act } : Mod (Over S) G.X)))
    (hEvMk : ∀ {Q : Mod (Over S) G.X} (a : Q ⟶ ({ X := Pb.E, mod := Pb.act } : Mod (Over S) G.X)),
      ev (mkEq a) = a)
    (hEqOfHom : ∀ {Q : Mod (Over S) G.X} {f₁ f₂ : CoherentEquivariantMaps G A Q}, (f₁ ⟶ f₂) → ev f₁ = ev f₂)
    (hEqOfEv : ∀ {Q : Mod (Over S) G.X} {f₁ f₂ : CoherentEquivariantMaps G A Q}, ev f₁ = ev f₂ → f₁ = f₂)
    (hEvPre : ∀ {Q₁ Q₂ : Mod (Over S) G.X} (m : Q₁ ⟶ Q₂) (f : CoherentEquivariantMaps G A Q₂),
      ev ((coherentEquivariantMapsPrecomp G A m).obj f) = m ≫ ev f)
    (eqTot : F.CoGrothendieck ≌ StackActionQuotientTotal G A)
    (heqProj : eqTot.functor ⋙ stackActionQuotientProjection G A = Pseudofunctor.CoGrothendieck.forget F)
    (zfib : F.obj ⟨op Bb⟩)
    (isoZ₀ : eqTot.functor.obj ⟨Bb, zfib⟩ ≅
      ⟨⟨Bb, Pb⟩, mkEq (𝟙 ({ X := Pb.E, mod := Pb.act } : Mod (Over S) G.X))⟩)
    (hisoZ₀_base : (stackActionQuotientProjection G A).map isoZ₀.hom =
      eqToHom (CategoryTheory.Functor.congr_obj heqProj ⟨Bb, zfib⟩))
    (V : Scheme.{u}) :
    let y₀ : (StackOver.ofSlice F hG hS).X.toSchPseudofunctor.obj ⟨op Bb.left⟩ :=
      SliceExtension.mk (F := F) Bb.hom zfib
    let eL : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj Bb.left) ⟶
        (StackOver.ofSlice F hG hS).X.toSchPseudofunctor :=
      projectiveBundlePoint (Y := (StackOver.ofSlice F hG hS).X) ⟨Bb.left, y₀⟩
    (eL.app ⟨op V⟩).toFunctor.EssSurj := by
  intro y₀ eL
  refine ⟨fun x => ?_⟩
  let y₀' : (sliceExtension F).obj ⟨op Bb.left⟩ := SliceExtension.mk (F := F) Bb.hom zfib
  let x' : (sliceExtension F).obj ⟨op V⟩ := x
  let tx := eqTot.functor.obj (seObj x')
  let U : Over S := tx.base.base
  let Q : QuotientStackObj G.X Point U := tx.base.fiber
  let : ModObj G.X Q.E := Q.act
  let eps : ({ X := Q.E, mod := Q.act } : Mod (Over S) G.X) ⟶ { X := Pb.E, mod := Pb.act } := ev tx.fiber
  have : IsModHom G.X eps.hom := eps.isModHom
  obtain ⟨fOver, hfOver, _⟩ := torsor_quotient_fppf_descend G Pb Q eps.hom
  let hU_V : tx.base.base.left = V :=
    (congrArg Comma.left (CategoryTheory.Functor.congr_obj heqProj (seObj x'))).trans (seEq x')
  let f : V ⟶ Bb.left := eqToHom hU_V.symm ≫ fOver.left
  let xf : (sliceExtension F).obj ⟨op V⟩ := (Pseudofunctor.CoGrothendieck.domainCartesianLift y₀' f).fiber
  let kf : seObj xf ⟶ ⟨Bb, zfib⟩ := seMap (Pseudofunctor.CoGrothendieck.cartesianLift y₀' f)
  obtain ⟨j⟩ := actionQuotient_point_essSurj_of_lift G A Pb mkEq ev hEvMk hEqOfHom hEqOfEv hEvPre
    eqTot heqProj zfib isoZ₀ hisoZ₀_base x' xf fOver hfOver f rfl kf
    (sliceExtension_cartesianLift_base_left F zfib f)
  let j' : (eL.app ⟨op V⟩).toFunctor.obj (ptObj f) ⟶ x := j
  have hIso : IsIso j' :=
    IsGroupoid.all_isIso (C := (StackOver.ofSlice F hG hS).X.toSchPseudofunctor.obj ⟨op V⟩) j'
  exact ⟨ptObj f, ⟨@asIso _ _ _ _ j' hIso⟩⟩

/-- For a stable pair `b` and the coherent action presentation `(X_Ub, A_Ub)` of `U_b = b.pair.torsorObject.E`,
the scheme quotient `h_{B_b}` is fibrewise equivalent to `stackActionQuotient (Tgrp t) X_Ub A_Ub`
compatibly with the classifying maps to `BT t`. -/
private theorem goodPair_quotient_equiv_actionQuotient {t : ℕ} {v d : ℤ}
    (b : EdidinGrahamStablePair (K := K) t v d)
    (X_Ub : FppfSliceStack S)
    (A_Ub : CoherentGroupPresheafAction (yonedaGrp.obj (Tgrp t)) X_Ub.val)
    (hA : A_Ub.action = (@schemeActionPoints S (Tgrp t) b.pair.torsorObject.E b.pair.torsorObject.act ⋙
      discreteCat.{u, u + 1}).toPseudofunctor') :
    ∃ e : StackOver.Hom
        (StackOver.ofAlgSpace (Over.mk (Spaces.AlgSpace.ofScheme.map b.pair.quotient.hom)))
        (stackActionQuotient (Tgrp t) X_Ub A_Ub),
      let eL : (StackOver.ofAlgSpace (Over.mk (Spaces.AlgSpace.ofScheme.map b.pair.quotient.hom))).X.toSchPseudofunctor ⟶
          (stackActionQuotient (Tgrp t) X_Ub A_Ub).X.toSchPseudofunctor := e.left
      let qL : (stackActionQuotient (Tgrp t) X_Ub A_Ub).X.toSchPseudofunctor ⟶
          (BT t).X.toSchPseudofunctor := (stackActionQuotientForget (Tgrp t) X_Ub A_Ub).left
      let cL : (StackOver.ofAlgSpace (Over.mk (Spaces.AlgSpace.ofScheme.map b.pair.quotient.hom))).X.toSchPseudofunctor ⟶
          (BT t).X.toSchPseudofunctor := b.classifying.left
      e.left.IsFiberwiseEquiv ∧ Nonempty (eL ≫ qL ≅ cL) := by
  let G := Tgrp t
  let Bb := b.pair.quotient
  let Pb : QuotientStackObj G.X Point Bb := b.pair.torsorObject
  let : ModObj G.X b.pair.torsorObject.E := b.pair.torsorObject.act
  let Pmod : Mod (Over S) G.X := { X := b.pair.torsorObject.E, mod := inferInstance }
  obtain ⟨mkEq, ev, hEvMk, hEqOfHom, hEqOfEv, hSubEq, hEvPre⟩ :=
    schemeAction_equivariantMaps_spec G b.pair.torsorObject.E A_Ub hA
  let Pres := stackActionQuotientSlicePresentation G X_Ub A_Ub
  let F := Pres.1
  let eqTot : F.CoGrothendieck ≌ StackActionQuotientTotal G A_Ub := Pres.2.val
  have heqProj : eqTot.functor ⋙ stackActionQuotientProjection G A_Ub =
      Pseudofunctor.CoGrothendieck.forget F := Pres.2.property
  have hP := stackActionQuotient_isStack G X_Ub A_Ub F eqTot heqProj
  let QStack := stackActionQuotient G X_Ub A_Ub
  let qUb := stackActionQuotientForget G X_Ub A_Ub
  let t₀ : StackActionQuotientTotal G A_Ub := ⟨⟨Bb, Pb⟩, mkEq (𝟙 Pmod)⟩
  let z₀' : F.CoGrothendieck := eqTot.inverse.obj t₀
  let isoT₀ : eqTot.functor.obj z₀' ≅ t₀ := eqTot.counitIso.app t₀
  let isoBase₀ : z₀'.base ≅ Bb :=
    eqToIso (CategoryTheory.Functor.congr_obj heqProj.symm z₀') ≪≫
      (stackActionQuotientProjection G A_Ub).mapIso isoT₀
  let zfib : F.obj ⟨op Bb⟩ := (F.map isoBase₀.inv.op.toLoc).toFunctor.obj z₀'.fiber
  let z₀ : F.CoGrothendieck := ⟨Bb, zfib⟩
  let kz₀ : z₀ ⟶ z₀' := Pseudofunctor.CoGrothendieck.cartesianLift z₀'.fiber isoBase₀.inv
  have hkz₀_iso : IsIso kz₀ := by
    have hEndoIso : ∀ (x : F.CoGrothendieck) (u : x ⟶ x), u.base = 𝟙 x.base → IsIso u := by
      intro x u hu
      have : IsGroupoid (F.obj ⟨op x.base⟩) := hP.1 (op x.base)
      let v : x.fiber ⟶ x.fiber :=
        u.fiber ≫ eqToHom (congrArg (fun g => (F.map g.op.toLoc).toFunctor.obj x.fiber) hu) ≫
          (F.mapId ⟨op x.base⟩).hom.toNatTrans.app x.fiber
      have : IsIso v := IsGroupoid.all_isIso (C := F.obj ⟨op x.base⟩) v
      have hEq : (Pseudofunctor.CoGrothendieck.ι F x.base).map v = u := by
        fapply Pseudofunctor.CoGrothendieck.Hom.ext
        · exact hu.symm
        · change (u.fiber ≫ eqToHom _ ≫ (F.mapId ⟨op x.base⟩).hom.toNatTrans.app x.fiber) ≫
              (F.mapId ⟨op x.base⟩).inv.toNatTrans.app x.fiber =
            u.fiber ≫ eqToHom _
          simp only [Category.assoc, Cat.Hom.hom_inv_id_toNatTrans_app, Category.comp_id]
      rw [← hEq]
      exact Functor.map_isIso (Pseudofunctor.CoGrothendieck.ι F x.base) v
    let eComp : (F.map isoBase₀.hom.op.toLoc).toFunctor.obj
          ((F.map isoBase₀.inv.op.toLoc).toFunctor.obj z₀'.fiber) ≅ z₀'.fiber :=
      ((Cat.Hom.toNatIso (F.mapComp isoBase₀.inv.op.toLoc isoBase₀.hom.op.toLoc)).app z₀'.fiber).symm ≪≫
        eqToIso (congrArg (fun g => (F.map g.op.toLoc).toFunctor.obj z₀'.fiber) isoBase₀.hom_inv_id) ≪≫
        (Cat.Hom.toNatIso (F.mapId ⟨op z₀'.base⟩)).app z₀'.fiber
    let l : z₀' ⟶ z₀ := ⟨isoBase₀.hom, eComp.inv⟩
    have : IsIso (l ≫ kz₀) := hEndoIso z₀' (l ≫ kz₀) isoBase₀.hom_inv_id
    have : IsIso (kz₀ ≫ l) := hEndoIso z₀ (kz₀ ≫ l) isoBase₀.inv_hom_id
    let r' := l ≫ inv (kz₀ ≫ l)
    let l' := inv (l ≫ kz₀) ≫ l
    have hr : kz₀ ≫ r' = 𝟙 z₀ := by rw [← Category.assoc, IsIso.hom_inv_id]
    have hl : l' ≫ kz₀ = 𝟙 z₀' := by rw [Category.assoc, IsIso.inv_hom_id]
    have hlr : l' = r' := by
      calc l' = l' ≫ 𝟙 z₀ := (Category.comp_id _).symm
        _ = l' ≫ kz₀ ≫ r' := by rw [hr]
        _ = (l' ≫ kz₀) ≫ r' := (Category.assoc _ _ _).symm
        _ = r' := by rw [hl, Category.id_comp]
    exact ⟨⟨r', hr, hlr ▸ hl⟩⟩
  let isoZ₀ : eqTot.functor.obj z₀ ≅ t₀ := eqTot.functor.mapIso (asIso kz₀) ≪≫ isoT₀
  have hisoZ₀_base : (stackActionQuotientProjection G A_Ub).map isoZ₀.hom =
      eqToHom (CategoryTheory.Functor.congr_obj heqProj z₀) := by
    have h1 : (stackActionQuotientProjection G A_Ub).map (eqTot.functor.map kz₀) =
        eqToHom (CategoryTheory.Functor.congr_obj heqProj z₀) ≫ isoBase₀.inv ≫
          eqToHom (CategoryTheory.Functor.congr_obj heqProj z₀').symm :=
      CategoryTheory.Functor.congr_hom heqProj kz₀
    have h2 : isoBase₀.inv ≫ eqToHom (CategoryTheory.Functor.congr_obj heqProj z₀').symm =
        (stackActionQuotientProjection G A_Ub).map isoT₀.inv :=
      (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (eqToHom_trans (CategoryTheory.Functor.congr_obj heqProj z₀')
          (CategoryTheory.Functor.congr_obj heqProj z₀').symm)).trans (Category.comp_id _))
    have h3 : (stackActionQuotientProjection G A_Ub).map (eqTot.functor.map kz₀) =
        eqToHom (CategoryTheory.Functor.congr_obj heqProj z₀) ≫
          (stackActionQuotientProjection G A_Ub).map isoT₀.inv :=
      h1.trans (congrArg (_ ≫ ·) h2)
    have hcomp : (stackActionQuotientProjection G A_Ub).map isoZ₀.hom =
        (stackActionQuotientProjection G A_Ub).map (eqTot.functor.map kz₀) ≫
          (stackActionQuotientProjection G A_Ub).map isoT₀.hom :=
      CategoryTheory.Functor.map_comp _ _ _
    have hinv : (stackActionQuotientProjection G A_Ub).map isoT₀.inv ≫
        (stackActionQuotientProjection G A_Ub).map isoT₀.hom = 𝟙 _ :=
      (CategoryTheory.Functor.map_comp _ _ _).symm.trans
        ((congrArg _ isoT₀.inv_hom_id).trans (CategoryTheory.Functor.map_id _ _))
    exact hcomp.trans ((congrArg (· ≫ _) h3).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hinv).trans (Category.comp_id _))))
  let y₀ : QStack.X.toSchPseudofunctor.obj ⟨op Bb.left⟩ := SliceExtension.mk (F := F) Bb.hom zfib
  let eL : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj Bb.left) ⟶ QStack.X.toSchPseudofunctor :=
    projectiveBundlePoint (Y := QStack.X) ⟨Bb.left, y₀⟩
  have hStr : ∀ (V : Scheme.{u}) (a : (schemeStack Bb.left).toSchPseudofunctor.obj ⟨op V⟩),
      QStack.str ((eL.app ⟨op V⟩).toFunctor.obj a) =
        (StackOver.ofAlgSpace (Over.mk (Spaces.AlgSpace.ofScheme.map Bb.hom))).str a := by
    intro V a
    rcases a with ⟨⟨f⟩⟩
    have hbase : (seMap (Pseudofunctor.CoGrothendieck.cartesianLift y₀ f)).base.left =
        eqToHom (seEq ((eL.app ⟨op V⟩).toFunctor.obj (ptObj f))) ≫ f := by
      have h := sliceExtensionTotalComparison_base_left F (Pseudofunctor.CoGrothendieck.cartesianLift y₀ f)
      change (seMap (Pseudofunctor.CoGrothendieck.cartesianLift y₀ f)).base.left =
        eqToHom (seEq ((eL.app ⟨op V⟩).toFunctor.obj (ptObj f))) ≫ f ≫ eqToHom rfl at h
      exact h.trans (congrArg (eqToHom _ ≫ ·) (Category.comp_id f))
    have hw : (seMap (Pseudofunctor.CoGrothendieck.cartesianLift y₀ f)).base.left ≫ Bb.hom =
        (seObj ((eL.app ⟨op V⟩).toFunctor.obj (ptObj f))).base.hom :=
      (seMap (Pseudofunctor.CoGrothendieck.cartesianLift y₀ f)).base.w
    have hSliceG : ∀ (c : QStack.X.toSchPseudofunctor.obj ⟨op V⟩),
        SliceExtension.g c = eqToHom (seEq c).symm ≫ (seObj c).base.hom := by
      intro c; rcases c with ⟨z, hz⟩; cases hz; exact (Category.id_comp z.base.hom).symm
    change SliceExtension.g ((eL.app ⟨op V⟩).toFunctor.obj (ptObj f)) = f ≫ Bb.hom
    erw [hSliceG, ← hw, hbase, ← Category.assoc, ← Category.assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp]
  let eHom : StackOver.Hom
      (StackOver.ofAlgSpace (Over.mk (Spaces.AlgSpace.ofScheme.map Bb.hom))) QStack :=
    StackOver.Hom.mk' eL hStr
  let qUbL : QStack.X.toSchPseudofunctor ⟶ (BT t).X.toSchPseudofunctor := qUb.left
  let cBL : (StackOver.ofAlgSpace (Over.mk (Spaces.AlgSpace.ofScheme.map Bb.hom))).X.toSchPseudofunctor ⟶
      (BT t).X.toSchPseudofunctor := b.classifying.left
  have hTri : Nonempty (eL ≫ qUbL ≅ cBL) := by
    refine schemeStack_strongTrans_iso_exists (eL ≫ qUbL) cBL ?_
    have heId : (eL.app ⟨op Bb.left⟩).toFunctor.obj (ptObj (𝟙 Bb.left)) ≅ y₀ :=
      (Cat.Hom.toNatIso ((sliceExtension F).mapId ⟨op Bb.left⟩)).app y₀
    have hqObj : Nonempty ((qUb.left.app ⟨op Bb.left⟩).toFunctor.obj y₀ ≅
        (SliceExtension.mk (F := quotientSlice G.X Point) Bb.hom Pb :
          (BT t).X.toSchPseudofunctor.obj ⟨op Bb.left⟩)) := by
      have hgrp : ∀ U : (Over S)ᵒᵖ, IsGroupoid ((quotientSlice G.X Point).obj ⟨U⟩) :=
        fun U => inferInstanceAs (IsGroupoid (QuotientStackObj G.X Point U.unop))
      obtain ⟨eM, heM⟩ := StackOver.ofSliceMap_comparison hP.1 hgrp hP.2
        (quotientSlice_isStack G.X Point) (stackActionQuotientSliceForget G X_Ub A_Ub)
      let fForg := eqTot.functor ⋙ Pseudofunctor.CoGrothendieck.forget _
      let overMap : fForg ⋙ Pseudofunctor.CoGrothendieck.forget (quotientSlice G.X Point) ≅
          Pseudofunctor.CoGrothendieck.forget F := eqToIso heqProj
      let eF : Pseudofunctor.CoGrothendieck.map (stackActionQuotientSliceForget G X_Ub A_Ub) ≅ fForg :=
        strongTransOfFibredFunctorIso hgrp fForg overMap
      have heF := strongTransOfFibredFunctorIso_base hgrp fForg overMap
      let xImg : (BT t).X.toSchPseudofunctor.obj ⟨op Bb.left⟩ :=
        (qUb.left.app ⟨op Bb.left⟩).toFunctor.obj y₀
      let j1 : seObj xImg ≅ (Pseudofunctor.CoGrothendieck.map (stackActionQuotientSliceForget G X_Ub A_Ub)).obj z₀ :=
        eM.app ⟨Bb.left, y₀⟩
      let j2 : (Pseudofunctor.CoGrothendieck.map (stackActionQuotientSliceForget G X_Ub A_Ub)).obj z₀ ≅
          (eqTot.functor.obj z₀).base := eF.app z₀
      let j3 : (eqTot.functor.obj z₀).base ≅ t₀.base :=
        (Pseudofunctor.CoGrothendieck.forget _).mapIso isoZ₀
      let jTot : seObj xImg ≅ (⟨Bb, Pb⟩ : (quotientSlice G.X Point).CoGrothendieck) := j1 ≪≫ j2 ≪≫ j3
      have hbase_eq : (seObj xImg).base = Bb := by
        have hx_g : SliceExtension.g xImg = Bb.hom := by
          exact congrArg (fun m => ((m.app ⟨op Bb.left⟩).toFunctor.obj y₀).down.as) qUb.w
        have hmk := congrArg (fun c => (seObj c).base) (SliceExtension.mk_eta xImg)
        change Over.mk (SliceExtension.g xImg) = (seObj xImg).base at hmk
        rw [← hmk, hx_g]; rfl
      have hj1_base : j1.hom.base = eqToHom hbase_eq := by
        have hM := heM ⟨Bb.left, y₀⟩
        have h := @IsHomLift.fac' _ _ _ _ (Pseudofunctor.CoGrothendieck.forget (quotientSlice G.X Point))
          _ _ _ _ (𝟙 Bb) j1.hom hM
        change j1.hom.base = eqToHom _ ≫ 𝟙 Bb ≫ eqToHom _ at h
        exact h.trans ((congrArg (eqToHom _ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _))
      have hjBase : jTot.hom.base = eqToHom hbase_eq := by
        have h2 : j2.hom.base ≫ (eqToIso heqProj).hom.app z₀ = 𝟙 Bb := heF z₀
        have h23 : j2.hom.base ≫ j3.hom.base = 𝟙 Bb := by
          change j2.hom.base ≫ (stackActionQuotientProjection G A_Ub).map isoZ₀.hom = 𝟙 Bb
          rw [hisoZ₀_base]
          exact (congrArg (j2.hom.base ≫ ·) (eqToHom_app heqProj z₀).symm).trans h2
        change j1.hom.base ≫ j2.hom.base ≫ j3.hom.base = eqToHom hbase_eq
        exact (congrArg (j1.hom.base ≫ ·) h23).trans ((Category.comp_id j1.hom.base).trans hj1_base)
      have hjLift : (totalProj (quotientSlice G.X Point)).IsHomLift (𝟙 Bb.left) jTot.hom := by
        refine IsHomLift.of_fac (totalProj (quotientSlice G.X Point)) _ _ (seEq xImg) rfl ?_
        have heqL : ∀ {A₁ A₂ : Over S} (h : A₁ = A₂),
            (eqToHom h).left = eqToHom (congrArg Comma.left h) := by rintro A₁ _ rfl; rfl
        change 𝟙 Bb.left = eqToHom (seEq xImg).symm ≫ jTot.hom.base.left ≫ eqToHom rfl
        rw [hjBase, heqL hbase_eq, eqToHom_refl, Category.comp_id, eqToHom_trans, eqToHom_refl]
      let tgt : (BT t).X.toSchPseudofunctor.obj ⟨op Bb.left⟩ :=
        SliceExtension.mk (F := quotientSlice G.X Point) Bb.hom Pb
      have hIso : IsIso (⟨jTot.hom, hjLift⟩ : xImg ⟶ tgt) :=
        IsGroupoid.all_isIso (C := (BT t).X.toSchPseudofunctor.obj ⟨op Bb.left⟩) _
      exact ⟨@asIso _ _ _ _ (⟨jTot.hom, hjLift⟩ : xImg ⟶ tgt) hIso⟩
    exact ⟨(qUb.left.app ⟨op Bb.left⟩).toFunctor.mapIso heId ≪≫ hqObj.some ≪≫ b.classifies.some.symm⟩
  have heEquiv : eHom.left.IsFiberwiseEquiv := by
    rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
    intro V
    have hFaith : (eL.app ⟨op V⟩).toFunctor.Faithful :=
      ⟨fun {x y} f₁ f₂ _ => by cases f₁; cases f₂; rfl⟩
    have hFull : (eL.app ⟨op V⟩).toFunctor.Full :=
      actionQuotient_point_full G hP.1 hP.2 A_Ub Pb mkEq ev hEvMk hEqOfHom hSubEq hEvPre
        eqTot heqProj zfib isoZ₀ hisoZ₀_base V
    have hEss : (eL.app ⟨op V⟩).toFunctor.EssSurj :=
      actionQuotient_point_essSurj G hP.1 hP.2 A_Ub Pb mkEq ev hEvMk hEqOfHom hEqOfEv hEvPre
        eqTot heqProj zfib isoZ₀ hisoZ₀_base V
    exact ⟨hFaith, hFull, hEss⟩
  exact ⟨eHom, heEquiv, hTri⟩

/-- The 2-fibre product `h_{B_a} ×_{BT} h_{B_b}` of the classifying maps of two stable pairs is
separated, Deligne–Mumford, and of finite type over `S`. -/
private theorem classifying_twoFibreProduct_dm_ft {t : ℕ} {v d : ℤ}
    (a b : EdidinGrahamStablePair (K := K) t v d) :
    IsSeparatedDMFiniteType (StackOver.twoFibreProduct a.classifying b.classifying) := by
  let G := Tgrp t
  let : ModObj G.X b.pair.torsorObject.E := b.pair.torsorObject.act
  obtain ⟨X_Ub, A_Ub, hX_val, hA_act, _, _⟩ :=
    stackActionQuotient_ofScheme G b.pair.torsorObject.E
  have hX_Ub : IsSeparatedDMFiniteType (StackOver.ofSlice X_Ub.val X_Ub.property.1 X_Ub.property.2) :=
    goodPair_openTorsor_dm_ft b X_Ub hX_val
  have : IsSeparated a.pair.quotient.hom := a.pair.separated
  have : LocallyOfFiniteType a.pair.quotient.hom := a.pair.finiteType
  have : QuasiCompact a.pair.quotient.hom := a.pair.quasiCompact
  have hMixedUb : IsSeparatedDMFiniteType
      (stackActionMixedQuotient G X_Ub A_Ub a.pair.quotient a.pair.torsorObject) :=
    stackActionMixedQuotient_isSeparatedFiniteTypeDM rfl G X_Ub A_Ub
      a.pair.quotient a.pair.torsorObject hX_Ub
  -- Step 1: Replace `cStd_a` by `a.classifying` on the right leg.
  let cStd := Classical.choose (torsor_classifyingMap_exists (T t) a.pair.quotient a.pair.torsorObject)
  have hcStd := Classical.choose_spec (torsor_classifyingMap_exists (T t) a.pair.quotient a.pair.torsorObject)
  let cStdL : (schemeStack a.pair.quotient.left).toSchPseudofunctor ⟶ (BT t).X.toSchPseudofunctor :=
    cStd.left
  let cAL : (schemeStack a.pair.quotient.left).toSchPseudofunctor ⟶ (BT t).X.toSchPseudofunctor :=
    a.classifying.left
  let eClassA : cStdL ≅ cAL :=
    schemeStack_strongTrans_iso_of_id cStdL cAL (hcStd.some ≪≫ a.classifies.some.symm)
  let idA : (schemeStack a.pair.quotient.left).toSchPseudofunctor ⟶
      (schemeStack a.pair.quotient.left).toSchPseudofunctor := Pseudofunctor.StrongTrans.id _
  let qUb := stackActionQuotientForget G X_Ub A_Ub
  let eRightA := TauCeti.Stack.twoFiberProduct.mapRight.{u + 1, u} qUb.left idA
    (eClassA ≪≫ (λ_ cAL).symm)
  have hStr1 : ∀ (W : Scheme.{u})
      (x : (stackActionMixedQuotient G X_Ub A_Ub a.pair.quotient a.pair.torsorObject).X.toSchPseudofunctor.obj ⟨op W⟩),
      (StackOver.twoFibreProduct qUb a.classifying).str ((eRightA.app ⟨op W⟩).toFunctor.obj x) =
        (stackActionMixedQuotient G X_Ub A_Ub a.pair.quotient a.pair.torsorObject).str x := by
    intro W x
    have hfst : ((eRightA.app ⟨op W⟩).toFunctor.obj x).fst ≅ x.fst :=
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
        (TauCeti.Stack.twoFiberProduct.mapRightCompFst.{u + 1, u} qUb.left idA _) ⟨op W⟩)).app x
    exact Discrete.eq_of_hom (((stackActionQuotient G X_Ub A_Ub).toBase.app ⟨op W⟩).toFunctor.map hfst.hom)
  let e1 : StackOver.Hom (stackActionMixedQuotient G X_Ub A_Ub a.pair.quotient a.pair.torsorObject)
      (StackOver.twoFibreProduct qUb a.classifying) := StackOver.Hom.mk' eRightA hStr1
  have he1 : e1.left.IsFiberwiseEquiv := by
    rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
    intro W
    have : (idA.app ⟨op W⟩).toFunctor.IsEquivalence := by change (𝟭 _).IsEquivalence; infer_instance
    exact TauCeti.Stack.twoFiberProduct.isEquivalence_mapRight_app.{u + 1, u} qUb.left idA _ ⟨op W⟩
  have hDM1 : IsSeparatedDMFiniteType (StackOver.twoFibreProduct qUb a.classifying) :=
    isSeparatedDMFiniteType_of_isFiberwiseEquiv e1 he1 hMixedUb
  -- Step 2: Swap legs to `StackOver.twoFibreProduct a.classifying qUb`.
  obtain ⟨eSwap, heSwap⟩ := twoFiberProduct_swap_hom qUb a.classifying
  have hDM2 : IsSeparatedDMFiniteType (StackOver.twoFibreProduct a.classifying qUb) :=
    isSeparatedDMFiniteType_of_isFiberwiseEquiv eSwap heSwap hDM1
  -- Step 3: Replace `qUb` by `b.classifying` on the right leg using the quasi-inverse of `e_b'`.
  obtain ⟨eB, heB, ⟨hTriB⟩⟩ := goodPair_quotient_equiv_actionQuotient b X_Ub A_Ub hA_act
  let eBL : (StackOver.ofAlgSpace (Over.mk (Spaces.AlgSpace.ofScheme.map b.pair.quotient.hom))).X.toSchPseudofunctor ⟶
      (stackActionQuotient G X_Ub A_Ub).X.toSchPseudofunctor := eB.left
  let qUbL : (stackActionQuotient G X_Ub A_Ub).X.toSchPseudofunctor ⟶ (BT t).X.toSchPseudofunctor :=
    qUb.left
  let cBL : (StackOver.ofAlgSpace (Over.mk (Spaces.AlgSpace.ofScheme.map b.pair.quotient.hom))).X.toSchPseudofunctor ⟶
      (BT t).X.toSchPseudofunctor := b.classifying.left
  have heBInst : ∀ W : LocallyDiscrete Scheme.{u}ᵒᵖ, (eBL.app W).toFunctor.IsEquivalence :=
    fun ⟨⟨W⟩⟩ => (StackInGroupoids.Hom.isFiberwiseEquiv_iff eB.left).mp heB W
  let EB := @Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence _ _ _ _ eBL heBInst
  let eRightB_tri : qUbL ≅ EB.inv ≫ cBL :=
    (λ_ qUbL).symm ≪≫ Bicategory.whiskerRightIso EB.counit.symm qUbL ≪≫
      (α_ EB.inv eBL qUbL) ≪≫ Bicategory.whiskerLeftIso EB.inv hTriB
  let eRightB := TauCeti.Stack.twoFiberProduct.mapRight.{u + 1, u} cAL EB.inv eRightB_tri
  have hStr3 : ∀ (W : Scheme.{u})
      (x : (StackOver.twoFibreProduct a.classifying qUb).X.toSchPseudofunctor.obj ⟨op W⟩),
      (StackOver.twoFibreProduct a.classifying b.classifying).str ((eRightB.app ⟨op W⟩).toFunctor.obj x) =
        (StackOver.twoFibreProduct a.classifying qUb).str x := by
    intro W x
    have hfst : ((eRightB.app ⟨op W⟩).toFunctor.obj x).fst ≅ x.fst :=
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
        (TauCeti.Stack.twoFiberProduct.mapRightCompFst.{u + 1, u} cAL EB.inv eRightB_tri) ⟨op W⟩)).app x
    exact Discrete.eq_of_hom ((StackOver.ofAlgSpace (Over.mk (Spaces.AlgSpace.ofScheme.map a.pair.quotient.hom))).toBase.app ⟨op W⟩ |>.toFunctor.map hfst.hom)
  let e3 : StackOver.Hom (StackOver.twoFibreProduct a.classifying qUb)
      (StackOver.twoFibreProduct a.classifying b.classifying) := StackOver.Hom.mk' eRightB hStr3
  have he3 : e3.left.IsFiberwiseEquiv := by
    rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
    intro W
    have : (EB.inv.app ⟨op W⟩).toFunctor.IsEquivalence :=
      (EB.appEquivalence ⟨op W⟩).isEquivalence_inverse
    exact TauCeti.Stack.twoFiberProduct.isEquivalence_mapRight_app.{u + 1, u} cAL EB.inv eRightB_tri ⟨op W⟩
  exact isSeparatedDMFiniteType_of_isFiberwiseEquiv e3 he3 hDM2

/-- Every mixed space `a.mixed q` of a stable pair is separated, Deligne–Mumford, and of finite type over `S`. -/
private theorem egMixed_isSeparatedDMFiniteType {t : ℕ} {v d : ℤ}
    (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj (Tgrp t)) X.val)
    (hX : IsSeparatedDMFiniteType (StackOver.ofSlice X.val X.property.1 X.property.2))
    (a : EdidinGrahamStablePair (K := K) t v d) :
    IsSeparatedDMFiniteType (a.mixed (stackActionQuotientForget (Tgrp t) X A)) := by
  let q := stackActionQuotientForget (Tgrp t) X A
  have : IsSeparated a.pair.quotient.hom := a.pair.separated
  have : LocallyOfFiniteType a.pair.quotient.hom := a.pair.finiteType
  have : QuasiCompact a.pair.quotient.hom := a.pair.quasiCompact
  have hStd : IsSeparatedDMFiniteType
      (stackActionMixedQuotient (Tgrp t) X A a.pair.quotient a.pair.torsorObject) :=
    stackActionMixedQuotient_isSeparatedFiniteTypeDM rfl (Tgrp t) X A
      a.pair.quotient a.pair.torsorObject hX
  let cStd := Classical.choose (torsor_classifyingMap_exists (T t) a.pair.quotient a.pair.torsorObject)
  have hcStd : Nonempty ((cStd.left.app ⟨op a.pair.quotient.left⟩).toFunctor.obj ⟨⟨𝟙 a.pair.quotient.left⟩⟩ ≅
      (show (BT t).X.toSchPseudofunctor.obj ⟨op a.pair.quotient.left⟩ from
        SliceExtension.mk a.pair.quotient.hom a.pair.torsorObject)) :=
    Classical.choose_spec (torsor_classifyingMap_exists (T t) a.pair.quotient a.pair.torsorObject)
  let cStdL : (schemeStack a.pair.quotient.left).toSchPseudofunctor ⟶ (BT t).X.toSchPseudofunctor :=
    cStd.left
  let cAL : (schemeStack a.pair.quotient.left).toSchPseudofunctor ⟶ (BT t).X.toSchPseudofunctor :=
    a.classifying.left
  let α : (cStdL.app ⟨op a.pair.quotient.left⟩).toFunctor.obj ⟨⟨𝟙 a.pair.quotient.left⟩⟩ ≅
      (cAL.app ⟨op a.pair.quotient.left⟩).toFunctor.obj ⟨⟨𝟙 a.pair.quotient.left⟩⟩ :=
    hcStd.some ≪≫ a.classifies.some.symm
  let eClass : cStdL ≅ cAL :=
    schemeStack_strongTrans_iso_of_id cStdL cAL α
  let idB : (schemeStack a.pair.quotient.left).toSchPseudofunctor ⟶
      (schemeStack a.pair.quotient.left).toSchPseudofunctor :=
    Pseudofunctor.StrongTrans.id _
  let eRight : cStdL ≅ idB ≫ cAL :=
    eClass ≪≫ (λ_ cAL).symm
  let qL : (stackActionQuotient (Tgrp t) X A).X.toSchPseudofunctor ⟶ (BT t).X.toSchPseudofunctor :=
    q.left
  let eMap := TauCeti.Stack.twoFiberProduct.mapRight.{u + 1, u} qL idB eRight
  have hStr : ∀ (W : Scheme.{u})
      (x : (stackActionMixedQuotient (Tgrp t) X A a.pair.quotient a.pair.torsorObject).X.toSchPseudofunctor.obj ⟨op W⟩),
      (a.mixed q).str ((eMap.app ⟨op W⟩).toFunctor.obj x) =
        (stackActionMixedQuotient (Tgrp t) X A a.pair.quotient a.pair.torsorObject).str x := by
    intro W x
    have hfst : ((eMap.app ⟨op W⟩).toFunctor.obj x).fst ≅ x.fst :=
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
        (TauCeti.Stack.twoFiberProduct.mapRightCompFst.{u + 1, u} qL idB eRight) ⟨op W⟩)).app x
    exact Discrete.eq_of_hom
      (((stackActionQuotient (Tgrp t) X A).toBase.app ⟨op W⟩).toFunctor.map hfst.hom)
  let eOver : StackOver.Hom
      (stackActionMixedQuotient (Tgrp t) X A a.pair.quotient a.pair.torsorObject)
      (a.mixed q) :=
    StackOver.Hom.mk' eMap hStr
  have heEquiv : eOver.left.IsFiberwiseEquiv := by
    rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
    intro W
    have : (idB.app ⟨op W⟩).toFunctor.IsEquivalence := by
      change (𝟭 _).IsEquivalence
      infer_instance
    exact TauCeti.Stack.twoFiberProduct.isEquivalence_mapRight_app.{u + 1, u} qL idB eRight ⟨op W⟩
  exact isSeparatedDMFiniteType_of_isFiberwiseEquiv eOver heEquiv hStd

/-- Every common refinement `a.common b q` of two stable pairs is separated, Deligne–Mumford,
and of finite type over `S`. -/
private theorem egCommon_isSeparatedDMFiniteType {t : ℕ} {v d : ℤ}
    (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj (Tgrp t)) X.val)
    (hX : IsSeparatedDMFiniteType (StackOver.ofSlice X.val X.property.1 X.property.2))
    (a b : EdidinGrahamStablePair (K := K) t v d) :
    IsSeparatedDMFiniteType (a.common b (stackActionQuotientForget (Tgrp t) X A)) := by
  let q := stackActionQuotientForget (Tgrp t) X A
  have hMa : IsSeparatedDMFiniteType (a.mixed q) := egMixed_isSeparatedDMFiniteType X A hX a
  have hBab : IsSeparatedDMFiniteType (StackOver.twoFibreProduct a.classifying b.classifying) :=
    classifying_twoFibreProduct_dm_ft a b
  have hBa : IsSeparatedDMFiniteType
      (StackOver.ofAlgSpace (Over.mk (Spaces.AlgSpace.ofScheme.map a.pair.quotient.hom))) := by
    have : IsSeparated a.pair.quotient.hom := a.pair.separated
    have : LocallyOfFiniteType a.pair.quotient.hom := a.pair.finiteType
    have : QuasiCompact a.pair.quotient.hom := a.pair.quasiCompact
    have hSch : IsSeparatedDMFiniteType
        ⟨schemeStack a.pair.quotient.left, schemeStackMap a.pair.quotient.hom⟩ :=
      schemeStackOver_dm_ft a.pair.quotient
    let idL : (schemeStack a.pair.quotient.left).toSchPseudofunctor ⟶
        (StackOver.ofAlgSpace (Over.mk (Spaces.AlgSpace.ofScheme.map a.pair.quotient.hom))).X.toSchPseudofunctor :=
      Pseudofunctor.StrongTrans.id _
    let eId : StackOver.Hom ⟨schemeStack a.pair.quotient.left, schemeStackMap a.pair.quotient.hom⟩
        (StackOver.ofAlgSpace (Over.mk (Spaces.AlgSpace.ofScheme.map a.pair.quotient.hom))) :=
      StackOver.Hom.mk' idL (fun _ _ => rfl)
    have heId : eId.left.IsFiberwiseEquiv := by
      rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
      intro W; change (𝟭 _).IsEquivalence; infer_instance
    exact isSeparatedDMFiniteType_of_isFiberwiseEquiv eId heId hSch
  let f₁ := StackOver.twoFibreProductSnd q a.classifying
  let f₂ := StackOver.twoFibreProductFst a.classifying b.classifying
  have hProdSepDM := product_separated_dm_stack f₁ f₂ hMa.2.2 hBa.2.2 hBab.2.2
    hMa.2.1 hBa.2.1 hBab.2.1 hMa.1 hBa.1 hBab.1
  have hProdFT := twoFibreProduct_finiteType f₁ f₂ hMa.1 hBa.1 hBab.1
    hMa.2.1 hBa.2.1 hBab.2.1 hMa.2.2 hBa.2.2 hBab.2.2
  have hProd : IsSeparatedDMFiniteType (StackOver.twoFibreProduct f₁ f₂) :=
    ⟨hProdSepDM.2, hProdSepDM.1, hProdFT⟩
  obtain ⟨ePast, hePast⟩ := twoFiberProduct_pasting_hom q a.classifying b.classifying
  exact isSeparatedDMFiniteType_of_isFiberwiseEquiv ePast hePast hProd

/-- Geometry of mixed spaces and both projections from their common refinement. -/
@[blueprint "eg_mixed_comparison_geometry"]
theorem egMixedComparisonGeometry (t : ℕ)
    (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj (Tgrp t)) X.val)
    (hX : IsSeparatedDMFiniteType (StackOver.ofSlice X.val X.property.1 X.property.2))
    (v : ℤ) :
    let X₀ := StackOver.ofSlice X.val X.property.1 X.property.2
    let q := stackActionQuotientForget (Tgrp t) X A
    let d : ℤ := sSup {m : ℤ | ∃ x : GeometricPoint X₀.X, HasDimensionAt X₀ x m}
    EdidinGrahamChowComparisons q v d := by
  intro X₀ q d
  have hMixedDM : ∀ a : EdidinGrahamStablePair (K := K) t v d,
      IsSeparatedDMFiniteType (a.mixed q) :=
    egMixed_isSeparatedDMFiniteType X A hX
  have hCompDM : ∀ a b : EdidinGrahamStablePair (K := K) t v d,
      IsSeparatedDMFiniteType (a.common b q) :=
    egCommon_isSeparatedDMFiniteType X A hX
  have hFstFlat : ∀ a b : EdidinGrahamStablePair (K := K) t v d,
      IsFlatMorphismDMStacks (a.commonFst b q).left := by
    intro a b W tW U p hpE hpS
    obtain ⟨p₁, hp₁E, hp₁S, heq₁⟩ := fst_atlas_transport (a.toQuotient q).left (b.toQuotient q).left
      (fun _ => inferInstance) tW p hpE hpS
    obtain ⟨p₂, hp₂E, hp₂S, heq₂⟩ := fst_atlas_transport q.left b.classifying.left
      (fun _ => inferInstance) (tW ≫ (a.toQuotient q).left) p₁ hp₁E hp₁S
    erw [heq₁, heq₂]
    exact (classifying_atlas_flat_and_pureDim b ((tW ≫ (a.toQuotient q).left) ≫ q.left)
      p₂ hp₂E hp₂S).1
  have hSndFlat : ∀ a b : EdidinGrahamStablePair (K := K) t v d,
      IsFlatMorphismDMStacks (a.commonSnd b q).left := by
    intro a b W tW U p hpE hpS
    obtain ⟨p₁, hp₁E, hp₁S, heq₁⟩ := snd_atlas_transport (a.toQuotient q).left (b.toQuotient q).left
      (fun _ => inferInstance) (fun _ => inferInstance) tW p hpE hpS
    obtain ⟨p₂, hp₂E, hp₂S, heq₂⟩ := fst_atlas_transport q.left a.classifying.left
      (fun _ => inferInstance) (tW ≫ (b.toQuotient q).left) p₁ hp₁E hp₁S
    erw [heq₁, heq₂]
    exact (classifying_atlas_flat_and_pureDim a ((tW ≫ (b.toQuotient q).left) ≫ q.left)
      p₂ hp₂E hp₂S).1
  have hFstDim : ∀ a b : EdidinGrahamStablePair (K := K) t v d,
      IsPureRelativeDimensionDMStacks (a.commonFst b q).left b.pair.dimension := by
    intro a b W tW
    refine ⟨?_, ?_⟩
    · exact (dmStackFibreProduct_isDeligneMumford (a.commonFst b q).left tW
        (hCompDM a b).1 (hMixedDM a).1 (schemeStack_isDeligneMumford W)).exists_etale_atlas
    · intro U p hpE hpS
      obtain ⟨p₁, hp₁E, hp₁S, heq₁⟩ := fst_atlas_transport (a.toQuotient q).left (b.toQuotient q).left
        (fun _ => inferInstance) tW p hpE hpS
      obtain ⟨p₂, hp₂E, hp₂S, heq₂⟩ := fst_atlas_transport q.left b.classifying.left
        (fun _ => inferInstance) (tW ≫ (a.toQuotient q).left) p₁ hp₁E hp₁S
      erw [heq₁, heq₂]
      exact (classifying_atlas_flat_and_pureDim b ((tW ≫ (a.toQuotient q).left) ≫ q.left)
        p₂ hp₂E hp₂S).2.1
  have hSndDim : ∀ a b : EdidinGrahamStablePair (K := K) t v d,
      IsPureRelativeDimensionDMStacks (a.commonSnd b q).left a.pair.dimension := by
    intro a b W tW
    refine ⟨?_, ?_⟩
    · exact (dmStackFibreProduct_isDeligneMumford (a.commonSnd b q).left tW
        (hCompDM a b).1 (hMixedDM b).1 (schemeStack_isDeligneMumford W)).exists_etale_atlas
    · intro U p hpE hpS
      obtain ⟨p₁, hp₁E, hp₁S, heq₁⟩ := snd_atlas_transport (a.toQuotient q).left (b.toQuotient q).left
        (fun _ => inferInstance) (fun _ => inferInstance) tW p hpE hpS
      obtain ⟨p₂, hp₂E, hp₂S, heq₂⟩ := fst_atlas_transport q.left a.classifying.left
        (fun _ => inferInstance) (tW ≫ (b.toQuotient q).left) p₁ hp₁E hp₁S
      erw [heq₁, heq₂]
      exact (classifying_atlas_flat_and_pureDim a ((tW ≫ (b.toQuotient q).left) ≫ q.left)
        p₂ hp₂E hp₂S).2.1
  exact ⟨hMixedDM, hCompDM, hFstFlat, hSndFlat, hFstDim, hSndDim⟩

end HodgeAtoms.Stack
