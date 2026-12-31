module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_tensor
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.finite_locally_free_twist_cancel
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.CategoryTheory.Abelian.ShortExact
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stack_tautological_line_subbundle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.cycle_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.dimension_over_field
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change_public.twoFibreProductFst
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_public.stackProjectiveBundle
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_pullbackMap
public import Mathlib.Algebra.Category.Ring.Topology
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Order.SuccPred.Fin
public import Mathlib.Topology.AlexandrovDiscrete
public import Mathlib.Topology.Sheaves.Abelian
public import TauCeti.RingTheory.Nagata
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_tautological_quotient.scheme_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_tautological_quotient.trans
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_tautological_quotient.pointwise
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_ofTrans
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtaleSection.api
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.api.stackFiniteLocallyFree_trans_id
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.api.stackFiniteLocallyFree_trans_comp
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_transApp_slice_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_trans_pullback
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.dense_open_dimension_helpers.etaleAtlas_points_surjective
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_section_cancellation_public.isRepresentableEtale_of_presheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
import StacksFrontier.AlgebraicGeometry.Stacks.Quasicoherent.BigSiteColimits.AffineGeneratedRelations
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.EpiLocallySurjective
import StacksFrontier.Topology.Sheaves.RingedSpace.SheafifyOpens
import TauCeti.CategoryTheory.Sites.ShortExact
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

section ProjTautQuot

private theorem moduleCat_conj_comp {R : RingCat.{u}} {A B C D E : ModuleCat.{u} R}
    (e₁ : A ≅ B) (i : B ⟶ C) (e₂ : E ≅ C) (q : C ⟶ D) :
    (e₁.hom ≫ i ≫ e₂.inv) ≫ (e₂.hom ≫ q) = e₁.hom ≫ i ≫ q := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

private theorem moduleCat_conj_inj {R : RingCat.{u}} {A B C E : ModuleCat.{u} R}
    (e₁ : A ≅ B) (i : B ⟶ C) (e₂ : E ≅ C) (hi : Function.Injective i.hom) :
    Function.Injective (e₁.hom ≫ i ≫ e₂.inv).hom := by
  intro a₁ a₂ ha
  have h1 : (e₂.hom.hom ((e₁.hom ≫ i ≫ e₂.inv).hom a₁)) =
      (e₂.hom.hom ((e₁.hom ≫ i ≫ e₂.inv).hom a₂)) := congrArg e₂.hom.hom ha
  have h2 : i.hom (e₁.hom.hom a₁) = i.hom (e₁.hom.hom a₂) := by
    have hsimp : (e₁.hom ≫ i ≫ e₂.inv) ≫ e₂.hom = e₁.hom ≫ i := by
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact (congrArg (fun φ => φ.hom a₁) hsimp).symm.trans
      (h1.trans (congrArg (fun φ => φ.hom a₂) hsimp))
  have h3 := hi h2
  have h4 := congrArg e₁.inv.hom h3
  have hl := congrArg (fun φ => φ.hom a₁) e₁.hom_inv_id
  have hr := congrArg (fun φ => φ.hom a₂) e₁.hom_inv_id
  exact hl.symm.trans (h4.trans hr)

private theorem moduleCat_conj_ex {R : RingCat.{u}} {A B C D E : ModuleCat.{u} R}
    (e₁ : A ≅ B) (i : B ⟶ C) (e₂ : E ≅ C) (q : C ⟶ D)
    (hex : ∀ v : C, q.hom v = 0 → ∃ b : B, i.hom b = v) :
    ∀ v : E, (e₂.hom ≫ q).hom v = 0 → ∃ a : A, (e₁.hom ≫ i ≫ e₂.inv).hom a = v := by
  intro v hv
  obtain ⟨b, hb⟩ := hex (e₂.hom.hom v) hv
  refine ⟨e₁.inv.hom b, ?_⟩
  have h1 : e₁.hom.hom (e₁.inv.hom b) = b := congrArg (fun φ => φ.hom b) e₁.inv_hom_id
  have h2 : e₂.inv.hom (e₂.hom.hom v) = v := congrArg (fun φ => φ.hom v) e₂.hom_inv_id
  change e₂.inv.hom (i.hom (e₁.hom.hom (e₁.inv.hom b))) = v
  rw [h1, hb, h2]

/-- Naturality of a test-scheme quotient map into a Cartesian module assembled from
transitions, given the transition compatibility square. -/
private theorem stackQuotMapApp_naturality_of_square
    {Z Yb : StackInGroupoids.{u}} {p : StackInGroupoids.Hom Z Yb}
    {Fmod : StackFiniteLocallyFreeModule Yb}
    {obj : ∀ z : Z.toSchPseudofunctor.CoGrothendieck, FiniteLocallyFreeSheaf z.base}
    {trans : ∀ {z' z : Z.toSchPseudofunctor.CoGrothendieck} (a : z' ⟶ z),
      (FiniteLocallyFreeSheaf.pullback a.base).obj (obj z) ≅ obj z'}
    {trans_id : ∀ (z : Z.toSchPseudofunctor.CoGrothendieck),
      trans (𝟙 z) = (FiniteLocallyFreeSheaf.pullbackId z.base).app (obj z)}
    {trans_comp : ∀ {z'' z' z : Z.toSchPseudofunctor.CoGrothendieck} (a : z'' ⟶ z') (b : z' ⟶ z),
      trans (a ≫ b) =
        ((FiniteLocallyFreeSheaf.pullbackComp a.base b.base).symm.app (obj z) ≪≫
          (FiniteLocallyFreeSheaf.pullback a.base).mapIso (trans b)) ≪≫ trans a}
    (quotπ : ∀ z : Z.toSchPseudofunctor.CoGrothendieck,
      (Fmod.pullback ((Pseudofunctor.CoGrothendieck.map p).obj z)).obj ⟶ (obj z).obj)
    {z' z : Z.toSchPseudofunctor.CoGrothendieck} (a : z' ⟶ z)
    (hsquare :
      (stackFiniteLocallyFree_trans Fmod ((Pseudofunctor.CoGrothendieck.map p).map a)).hom.hom ≫
          quotπ z' =
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj a.base
            (Fmod.pullback ((Pseudofunctor.CoGrothendieck.map p).obj z))) ≫
          (Scheme.Modules.pullback a.base).map (quotπ z) ≫
          eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj a.base (obj z)).symm ≫
          (trans a).hom.hom) :
    let app : ∀ w : Z.toSchPseudofunctor.CoGrothendieck,
        Fmod.carrier.val.obj (op ((Pseudofunctor.CoGrothendieck.map p).obj w)) ⟶
          (obj w).obj.val.obj (op ⊤) := fun w =>
      (Fmod.pullbackIso ((Pseudofunctor.CoGrothendieck.map p).obj w)).hom.app
          (op (Over.mk (𝟙 ((Pseudofunctor.CoGrothendieck.map p).obj w)))) ≫
        ((Scheme.Modules.pullbackId (((Pseudofunctor.CoGrothendieck.map p).obj w).base)).hom.app
          (Fmod.pullback ((Pseudofunctor.CoGrothendieck.map p).obj w)).obj).val.app (op ⊤) ≫
        (quotπ w).val.app (op ⊤)
    (stackFiniteLocallyFree_pullback p Fmod).carrier.val.map a.op ≫
        (ModuleCat.restrictScalars _).map (app z') =
      app z ≫ (stackFiniteLocallyFree_ofTrans obj trans trans_id trans_comp).carrier.val.map a.op := by
  intro app
  apply ModuleCat.hom_ext
  ext s
  set X := (Pseudofunctor.CoGrothendieck.map p).obj z
  set X' := (Pseudofunctor.CoGrothendieck.map p).obj z'
  set aY := (Pseudofunctor.CoGrothendieck.map p).map a
  set v0 := ((Fmod.pullbackIso X).hom.app (op (Over.mk (𝟙 X)))).hom s
  set u0 : (Fmod.pullback X).obj.val.obj (op ⊤) :=
    (((Scheme.Modules.pullbackId X.base).hom.app (Fmod.pullback X).obj).val.app (op ⊤)).hom v0
  have hnatEl : ((Fmod.pullbackIso X).hom.app (op (Over.mk aY))).hom
        ((Fmod.carrier.val.map aY.op).hom s) =
      aY.base.pullbackSections (Fmod.pullback X).obj ⊤ u0 := by
    let g : Over.mk aY ⟶ Over.mk (𝟙 X) := Over.homMk aY (Category.comp_id aY)
    have hnat := (Fmod.pullbackIso X).hom.naturality g.op
    have h2 : ((Fmod.pullbackIso X).hom.app (op (Over.mk aY))).hom
          ((Fmod.carrier.val.map aY.op).hom s) =
        ((Fmod.pullback X).obj.bigPresheaf.map
          ((Over.post (Pseudofunctor.CoGrothendieck.forget Yb.toSchPseudofunctor) (X := X)).map g).op).hom v0 := by
      exact congrArg (fun φ => ModuleCat.Hom.hom φ s) hnat
    refine Eq.trans h2 ?_
    refine Eq.trans (AlgebraicGeometry.Scheme.Modules.bigPresheaf_map_apply
      (Fmod.pullback X).obj ((Over.post (Pseudofunctor.CoGrothendieck.forget Yb.toSchPseudofunctor) (X := X)).map g) _) ?_
    refine Eq.trans (AlgebraicGeometry.Scheme.Modules.bigSectionsRestrict_apply
      (Fmod.pullback X).obj ((Over.post (Pseudofunctor.CoGrothendieck.forget Yb.toSchPseudofunctor) (X := X)).map g) _) ?_
    have hv0 : v0 =
        (((Scheme.Modules.pullbackId X.base).inv.app (Fmod.pullback X).obj).val.app (op ⊤)).hom u0 := by
      have h := congrArg (fun φ => φ.app (Fmod.pullback X).obj)
        (Scheme.Modules.pullbackId X.base).hom_inv_id
      exact (congrArg (fun φ => φ.app ⊤ v0) h).symm
    have hsec : aY.base.pullbackSections ((Scheme.Modules.pullback (𝟙 X.base)).obj
          (Fmod.pullback X).obj) ⊤ v0 =
        (((Scheme.Modules.pullback aY.base).map
          ((Scheme.Modules.pullbackId X.base).inv.app (Fmod.pullback X).obj)).app (aY.base ⁻¹ᵁ ⊤))
          (aY.base.pullbackSections (Fmod.pullback X).obj ⊤ u0) := by
      rw [hv0]
      exact (AlgebraicGeometry.Scheme.Hom.pullbackSections_naturality aY.base (Fmod.pullback X).obj ⊤
        ((Scheme.Modules.pullbackId X.base).inv.app (Fmod.pullback X).obj) u0).symm
    refine Eq.trans (congrArg (fun t => (((Scheme.Modules.pullbackComp aY.base (𝟙 X.base)).hom.app
          (Fmod.pullback X).obj ≫ (Scheme.Modules.pullbackCongr (Category.comp_id aY.base)).hom.app
          (Fmod.pullback X).obj).app ⊤ t)) hsec) ?_
    refine Eq.trans (congrArg (fun φ => φ.app ⊤
      ((((Scheme.Modules.pullback aY.base).map
        ((Scheme.Modules.pullbackId X.base).inv.app (Fmod.pullback X).obj)).app (aY.base ⁻¹ᵁ ⊤))
        (aY.base.pullbackSections (Fmod.pullback X).obj ⊤ u0)))
      (AlgebraicGeometry.Scheme.Modules.pullbackComp_id_hom aY.base (Fmod.pullback X).obj)) ?_
    have hcancelId := congrArg (fun φ => φ.app (Fmod.pullback X).obj)
      (Scheme.Modules.pullbackId X.base).inv_hom_id
    simp only [NatTrans.comp_app] at hcancelId
    show (((Scheme.Modules.pullback aY.base).map
          ((Scheme.Modules.pullbackId X.base).inv.app (Fmod.pullback X).obj) ≫
        (Scheme.Modules.pullback aY.base).map
          ((Scheme.Modules.pullbackId X.base).hom.app (Fmod.pullback X).obj)).app ⊤
        (aY.base.pullbackSections (Fmod.pullback X).obj ⊤ u0)) =
      aY.base.pullbackSections (Fmod.pullback X).obj ⊤ u0
    rw [← (Scheme.Modules.pullback aY.base).map_comp, hcancelId]
    change (((Scheme.Modules.pullback aY.base).map (𝟙 ((Fmod.pullback X).obj))).app ⊤)
        (aY.base.pullbackSections (Fmod.pullback X).obj ⊤ u0) =
      aY.base.pullbackSections (Fmod.pullback X).obj ⊤ u0
    rw [(Scheme.Modules.pullback aY.base).map_id]
    rfl
  have htrans_app : (((Scheme.Modules.pullbackId X'.base).hom.app (Fmod.pullback X').obj).val.app (op ⊤)).hom
        (((Fmod.pullbackIso X').hom.app (op (Over.mk (𝟙 X')))).hom
          ((Fmod.carrier.val.map aY.op).hom s)) =
      ((stackFiniteLocallyFree_trans Fmod aY).hom.hom.val.app (op ⊤)).hom
        (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj aY.base (Fmod.pullback X)).symm).val.app
          (op ⊤)).hom (aY.base.pullbackSections (Fmod.pullback X).obj ⊤ u0)) := by
    have hcancelInv : ((Fmod.pullbackIso X).inv.app (op (Over.mk aY))).hom
          (((Fmod.pullbackIso X).hom.app (op (Over.mk aY))).hom ((Fmod.carrier.val.map aY.op).hom s)) =
        (Fmod.carrier.val.map aY.op).hom s := by
      have h := congrArg (fun φ => φ.app (op (Over.mk aY))) (Fmod.pullbackIso X).hom_inv_id
      exact congrArg (fun φ => φ.hom ((Fmod.carrier.val.map aY.op).hom s)) h
    have hcancelF : ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj aY.base (Fmod.pullback X))).val.app
          (op ⊤)).hom
        (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj aY.base (Fmod.pullback X)).symm).val.app
          (op ⊤)).hom (aY.base.pullbackSections (Fmod.pullback X).obj ⊤ u0)) =
        aY.base.pullbackSections (Fmod.pullback X).obj ⊤ u0 := by
      have h := congrArg (fun φ => φ.val.app (op ⊤))
        (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj aY.base (Fmod.pullback X))).inv_hom_id
      exact congrArg (fun φ => φ.hom (aY.base.pullbackSections (Fmod.pullback X).obj ⊤ u0)) h
    have h := stackFiniteLocallyFree_transApp_top_slice Fmod aY
    refine Eq.symm ?_
    refine Eq.trans (congrArg (fun φ => φ.hom
      (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj aY.base (Fmod.pullback X)).symm).val.app
        (op ⊤)).hom (aY.base.pullbackSections (Fmod.pullback X).obj ⊤ u0))) h) ?_
    show (((Scheme.Modules.pullbackId X'.base).hom.app (Fmod.pullback X').obj).val.app (op ⊤)).hom
        (((Fmod.pullbackIso X').hom.app (op (Over.mk (𝟙 X')))).hom
          (((Fmod.pullbackIso X).inv.app (op (Over.mk aY))).hom
            (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj aY.base (Fmod.pullback X))).val.app
              (op ⊤)).hom
              (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj aY.base (Fmod.pullback X)).symm).val.app
                (op ⊤)).hom (aY.base.pullbackSections (Fmod.pullback X).obj ⊤ u0))))) = _
    rw [hcancelF, ← hnatEl, hcancelInv]
  have hsq_app := congrArg (fun φ => φ.val.app (op ⊤)) hsquare
  show ((quotπ z').val.app (op ⊤)).hom
      ((((Scheme.Modules.pullbackId X'.base).hom.app (Fmod.pullback X').obj).val.app (op ⊤)).hom
        (((Fmod.pullbackIso X').hom.app (op (Over.mk (𝟙 X')))).hom
          ((Fmod.carrier.val.map aY.op).hom s))) =
    (stackFiniteLocallyFree_restrictOfTrans obj trans a)
      (((quotπ z).val.app (op ⊤)).hom u0)
  rw [htrans_app]
  have h1 := congrArg (fun φ => φ.hom
    (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj a.base (Fmod.pullback X)).symm).val.app
      (op ⊤)).hom (a.base.pullbackSections (Fmod.pullback X).obj ⊤ u0))) hsq_app
  refine Eq.trans h1 ?_
  have hcancelE : ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj a.base (Fmod.pullback X))).val.app
        (op ⊤)).hom
      (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj a.base (Fmod.pullback X)).symm).val.app
        (op ⊤)).hom (a.base.pullbackSections (Fmod.pullback X).obj ⊤ u0)) =
      a.base.pullbackSections (Fmod.pullback X).obj ⊤ u0 := by
    have h := congrArg (fun φ => φ.val.app (op ⊤))
      (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj a.base (Fmod.pullback X))).inv_hom_id
    exact congrArg (fun φ => φ.hom (a.base.pullbackSections (Fmod.pullback X).obj ⊤ u0)) h
  have hnatsec : (((Scheme.Modules.pullback a.base).map (quotπ z)).val.app
        (op ⊤)).hom (a.base.pullbackSections (Fmod.pullback X).obj ⊤ u0) =
      a.base.pullbackSections (obj z).obj ⊤ (((quotπ z).val.app (op ⊤)).hom u0) :=
    AlgebraicGeometry.Scheme.Hom.pullbackSections_naturality a.base (Fmod.pullback X).obj ⊤
      (quotπ z) u0
  exact congrArg (fun t => ((trans a).hom.hom.val.app (op ⊤)).hom
    (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj a.base (obj z)).symm).val.app (op ⊤)).hom t))
    ((congrArg (fun t => (((Scheme.Modules.pullback a.base).map (quotπ z)).val.app (op ⊤)).hom t)
      hcancelE).trans hnatsec)

/-- If a complex `L ⟶ E ⟶ Q` of Cartesian finite locally free modules on a stack is
left exact on global sections at every test-scheme point, then its small étale restriction
forms a limit kernel fork of abelian sheaves. -/
private theorem etale_isLimit_kernelFork_of_pointwise
    {Z : StackInGroupoids.{u}}
    {Lmod Emod Qmod : StackFiniteLocallyFreeModule Z}
    (ι : Lmod.carrier ⟶ Emod.carrier)
    (q : Emod.carrier ⟶ Qmod.carrier)
    (hcomp : ι ≫ q = 0)
    (hinj_pt : ∀ z : Z.toSchPseudofunctor.CoGrothendieck,
      Function.Injective (ι.val.app (op z)).hom)
    (hex_pt : ∀ (z : Z.toSchPseudofunctor.CoGrothendieck) (x : Emod.carrier.val.obj (op z)),
      (q.val.app (op z)).hom x = 0 → ∃ a : Lmod.carrier.val.obj (op z),
        (ι.val.app (op z)).hom a = x) :
    let f := stackFiniteLocallyFree_toEtaleMap ι
    let g := stackFiniteLocallyFree_toEtaleMap q
    let hfg : f ≫ g = 0 :=
      (stackFiniteLocallyFree_toEtaleMap_comp ι q).symm.trans
        (by rw [hcomp]; exact stackFiniteLocallyFree_toEtaleMap_zero)
    let Sab := (ShortComplex.mk f g hfg).map
      (SheafOfModules.toSheaf.{u + 1} (structureSheaf Z.toSchPseudofunctor))
    Nonempty (IsLimit (KernelFork.ofι Sab.f Sab.zero)) := by
  intro f g hfg Sab
  have htoEt_zero : ∀ (M : StackFiniteLocallyFreeModule Z)
      (W : (AlgebraicSpaceEtaleObject Z.toSchPseudofunctor)ᵒᵖ),
      stackFiniteLocallyFree_toEtaleSection M W 0 = 0 := fun M W => by
    have h := stackFiniteLocallyFree_toEtaleSection_add M W 0 0
    rw [zero_add] at h
    exact add_left_cancel (a := stackFiniteLocallyFree_toEtaleSection M W 0) (by rw [← h, add_zero])
  let mkIm : ∀ {M N : StackFiniteLocallyFreeModule Z} (δ : M.carrier ⟶ N.carrier)
      (W : (AlgebraicSpaceEtaleObject Z.toSchPseudofunctor)ᵒᵖ),
      ModuleCat.sectionsSubmodule (etaleSectionsFunctor M.carrier W.unop) →
      ModuleCat.sectionsSubmodule (etaleSectionsFunctor N.carrier W.unop) :=
    fun {M N} δ W s =>
      ⟨fun j => (δ.val.app (op (etaleElemToCoGroth W.unop j))).hom (s.1 j),
        fun {_ _} u => by
          have hnat := congrArg (fun φ => φ.hom (s.1 _))
            (δ.val.naturality (etaleElemHomToCoGroth W.unop u).op)
          exact hnat.symm.trans (congrArg (δ.val.app _).hom (s.2 u))⟩
  have hinj_W : ∀ W : (AlgebraicSpaceEtaleObject Z.toSchPseudofunctor)ᵒᵖ,
      Function.Injective (Sab.f.hom.app W) := by
    intro W a₁ a₂ ha
    obtain ⟨s₁, rfl⟩ := (stackFiniteLocallyFree_toEtaleSection_bijective Lmod W).surjective a₁
    obtain ⟨s₂, rfl⟩ := (stackFiniteLocallyFree_toEtaleSection_bijective Lmod W).surjective a₂
    change ((stackFiniteLocallyFree_toEtaleMap ι).val.app W).hom
        (stackFiniteLocallyFree_toEtaleSection Lmod W s₁) =
      ((stackFiniteLocallyFree_toEtaleMap ι).val.app W).hom
        (stackFiniteLocallyFree_toEtaleSection Lmod W s₂) at ha
    rw [stackFiniteLocallyFree_toEtaleMap_section ι W s₁ (mkIm ι W s₁) (fun _ => rfl),
      stackFiniteLocallyFree_toEtaleMap_section ι W s₂ (mkIm ι W s₂) (fun _ => rfl)] at ha
    have hpre := (stackFiniteLocallyFree_toEtaleSection_bijective Emod W).injective ha
    apply congrArg (stackFiniteLocallyFree_toEtaleSection Lmod W)
    apply Subtype.ext
    funext j
    have hj := congrFun (congrArg Subtype.val hpre) j
    exact hinj_pt (etaleElemToCoGroth W.unop j) hj
  have hex_W : ∀ (W : (AlgebraicSpaceEtaleObject Z.toSchPseudofunctor)ᵒᵖ)
      (x : Sab.X₂.obj.obj W), Sab.g.hom.app W x = 0 →
      ∃ a : Sab.X₁.obj.obj W, Sab.f.hom.app W a = x := by
    intro W x hx
    obtain ⟨s, rfl⟩ := (stackFiniteLocallyFree_toEtaleSection_bijective Emod W).surjective x
    change ((stackFiniteLocallyFree_toEtaleMap q).val.app W).hom
        (stackFiniteLocallyFree_toEtaleSection Emod W s) = 0 at hx
    rw [stackFiniteLocallyFree_toEtaleMap_section q W s (mkIm q W s) (fun _ => rfl),
      ← htoEt_zero Qmod W] at hx
    have hpre := (stackFiniteLocallyFree_toEtaleSection_bijective Qmod W).injective hx
    have hpt : ∀ j : W.unop.V.obj.Elements,
        ∃ a : Lmod.carrier.val.obj (op (etaleElemToCoGroth W.unop j)),
          (ι.val.app (op (etaleElemToCoGroth W.unop j))).hom a = s.1 j := fun j => by
      have hj : (q.val.app (op (etaleElemToCoGroth W.unop j))).hom (s.1 j) = 0 :=
        congrFun (congrArg Subtype.val hpre) j
      exact hex_pt (etaleElemToCoGroth W.unop j) (s.1 j) hj
    choose a ha using hpt
    have hcompat : ∀ {j j' : W.unop.V.obj.Elements} (u : j ⟶ j'),
        (etaleSectionsFunctor Lmod.carrier W.unop).map u (a j) = a j' := by
      intro j j' u
      apply hinj_pt (etaleElemToCoGroth W.unop j')
      have hnat := congrArg (fun φ => φ.hom (a j))
        (ι.val.naturality (etaleElemHomToCoGroth W.unop u).op)
      refine hnat.trans ?_
      change (Emod.carrier.val.map (etaleElemHomToCoGroth W.unop u).op).hom
          ((ι.val.app (op (etaleElemToCoGroth W.unop j))).hom (a j)) = _
      rw [ha j, ha j']
      exact s.2 u
    let aFam : ModuleCat.sectionsSubmodule (etaleSectionsFunctor Lmod.carrier W.unop) :=
      ⟨a, fun {_ _} u => hcompat u⟩
    refine ⟨stackFiniteLocallyFree_toEtaleSection Lmod W aFam, ?_⟩
    change ((stackFiniteLocallyFree_toEtaleMap ι).val.app W).hom
        (stackFiniteLocallyFree_toEtaleSection Lmod W aFam) = _
    exact stackFiniteLocallyFree_toEtaleMap_section ι W aFam s ha
  refine ⟨KernelFork.IsLimit.ofι Sab.f Sab.zero (fun {G} k hk => ?_) (fun {G} k hk => ?_)
    (fun {G} k hk m hm => ?_)⟩
  · have hzero : ∀ (W : (AlgebraicSpaceEtaleObject Z.toSchPseudofunctor)ᵒᵖ)
        (x : G.obj.obj W), Sab.g.hom.app W (k.hom.app W x) = 0 := fun W x => by
      have h := congrArg (fun φ => φ.hom.app W x) hk
      exact h
    let liftFun : ∀ (W : (AlgebraicSpaceEtaleObject Z.toSchPseudofunctor)ᵒᵖ),
        G.obj.obj W → Sab.X₁.obj.obj W :=
      fun W x => (hex_W W (k.hom.app W x) (hzero W x)).choose
    have hlift : ∀ (W : (AlgebraicSpaceEtaleObject Z.toSchPseudofunctor)ᵒᵖ)
        (x : G.obj.obj W), Sab.f.hom.app W (liftFun W x) = k.hom.app W x :=
      fun W x => (hex_W W (k.hom.app W x) (hzero W x)).choose_spec
    exact
      { hom :=
          { app := fun W => AddCommGrpCat.ofHom
              { toFun := liftFun W
                map_zero' := hinj_W W (by
                  rw [hlift W 0]
                  exact (map_zero (ConcreteCategory.hom (k.hom.app W))).trans
                    (map_zero (ConcreteCategory.hom (Sab.f.hom.app W))).symm)
                map_add' := fun x y => hinj_W W (by
                  rw [hlift W (x + y)]
                  exact (map_add (ConcreteCategory.hom (k.hom.app W)) x y).trans
                    ((congrArg₂ (· + ·) (hlift W x).symm (hlift W y).symm).trans
                      (map_add (ConcreteCategory.hom (Sab.f.hom.app W))
                        (liftFun W x) (liftFun W y)).symm)) }
            naturality := fun {W W'} u => by
              ext x
              apply hinj_W W'
              change Sab.f.hom.app W' (liftFun W' (G.obj.map u x)) =
                Sab.f.hom.app W' (Sab.X₁.obj.map u (liftFun W x))
              rw [hlift W']
              have hnatf := congrArg (fun φ => φ (liftFun W x)) (Sab.f.hom.naturality u)
              have hnatk := congrArg (fun φ => φ x) (k.hom.naturality u)
              exact hnatk.trans ((congrArg (Sab.X₂.obj.map u) (hlift W x).symm).trans hnatf.symm) } }
  · ext W x
    exact (hex_W W (k.hom.app W x) (congrArg (fun φ => φ.hom.app W x) hk)).choose_spec
  · ext W x
    apply hinj_W W
    have h1 : Sab.f.hom.app W (m.hom.app W x) = k.hom.app W x :=
      congrArg (fun φ => φ.hom.app W x) hm
    have h2 : Sab.f.hom.app W ((hex_W W (k.hom.app W x)
        (congrArg (fun φ => φ.hom.app W x) hk)).choose) = k.hom.app W x :=
      (hex_W W (k.hom.app W x) (congrArg (fun φ => φ.hom.app W x) hk)).choose_spec
    exact h1.trans h2.symm

/-- If a Cartesian quotient morphism `q : p^* F ⟶ Q` assembled from test-point quotients
`quotπ` is an epimorphism of scheme modules at every test-scheme point, then its small
étale restriction is locally surjective as a morphism of abelian sheaves. -/
private theorem etale_isLocallySurjective_of_pointwise
    {Z Yb : StackInGroupoids.{u}} {p : StackInGroupoids.Hom Z Yb}
    {Fmod : StackFiniteLocallyFreeModule Yb}
    {obj : ∀ z : Z.toSchPseudofunctor.CoGrothendieck, FiniteLocallyFreeSheaf z.base}
    {trans : ∀ {z' z : Z.toSchPseudofunctor.CoGrothendieck} (a : z' ⟶ z),
      (FiniteLocallyFreeSheaf.pullback a.base).obj (obj z) ≅ obj z'}
    {trans_id : ∀ (z : Z.toSchPseudofunctor.CoGrothendieck),
      trans (𝟙 z) = (FiniteLocallyFreeSheaf.pullbackId z.base).app (obj z)}
    {trans_comp : ∀ {z'' z' z : Z.toSchPseudofunctor.CoGrothendieck} (a : z'' ⟶ z') (b : z' ⟶ z),
      trans (a ≫ b) =
        ((FiniteLocallyFreeSheaf.pullbackComp a.base b.base).symm.app (obj z) ≪≫
          (FiniteLocallyFreeSheaf.pullback a.base).mapIso (trans b)) ≪≫ trans a}
    (quotπ : ∀ z : Z.toSchPseudofunctor.CoGrothendieck,
      (Fmod.pullback ((Pseudofunctor.CoGrothendieck.map p).obj z)).obj ⟶ (obj z).obj)
    (hepi : ∀ z : Z.toSchPseudofunctor.CoGrothendieck, Epi (quotπ z))
    (hsquare : ∀ {z' z : Z.toSchPseudofunctor.CoGrothendieck} (a : z' ⟶ z),
      (stackFiniteLocallyFree_trans Fmod ((Pseudofunctor.CoGrothendieck.map p).map a)).hom.hom ≫
          quotπ z' =
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj a.base
            (Fmod.pullback ((Pseudofunctor.CoGrothendieck.map p).obj z))) ≫
          (Scheme.Modules.pullback a.base).map (quotπ z) ≫
          eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj a.base (obj z)).symm ≫
          (trans a).hom.hom)
    (qMap : (stackFiniteLocallyFree_pullback p Fmod).carrier ⟶
      (stackFiniteLocallyFree_ofTrans obj trans trans_id trans_comp).carrier)
    (hqMap_app : ∀ z : Z.toSchPseudofunctor.CoGrothendieck,
      qMap.val.app (op z) =
        (Fmod.pullbackIso ((Pseudofunctor.CoGrothendieck.map p).obj z)).hom.app
            (op (Over.mk (𝟙 ((Pseudofunctor.CoGrothendieck.map p).obj z)))) ≫
          ((Scheme.Modules.pullbackId (((Pseudofunctor.CoGrothendieck.map p).obj z).base)).hom.app
            (Fmod.pullback ((Pseudofunctor.CoGrothendieck.map p).obj z)).obj).val.app (op ⊤) ≫
          (quotπ z).val.app (op ⊤)) :
    Sheaf.IsLocallySurjective
      ((SheafOfModules.toSheaf.{u + 1} (structureSheaf Z.toSchPseudofunctor)).map
        (stackFiniteLocallyFree_toEtaleMap qMap)) := by
  let Emod := stackFiniteLocallyFree_pullback p Fmod
  let Qmod := stackFiniteLocallyFree_ofTrans obj trans trans_id trans_comp
  let gShf := (SheafOfModules.toSheaf.{u + 1} (structureSheaf Z.toSchPseudofunctor)).map
    (stackFiniteLocallyFree_toEtaleMap qMap)
  have elemHom_comp : ∀ {U : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor}
      {j₁ j₂ j₃ : U.V.obj.Elements} (u₁ : j₁ ⟶ j₂) (u₂ : j₂ ⟶ j₃),
      etaleElemHomToCoGroth U (u₁ ≫ u₂) =
        etaleElemHomToCoGroth U u₂ ≫ etaleElemHomToCoGroth U u₁ := by
    intro U j₁ j₂ j₃ u₁ u₂
    show (Pseudofunctor.CoGrothendieck.map U.v).map _ =
      (Pseudofunctor.CoGrothendieck.map U.v).map _ ≫
        (Pseudofunctor.CoGrothendieck.map U.v).map _
    rw [← CategoryTheory.Functor.map_comp]
    congr 1
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ ?_ ?_
    · simp
    · exact Discrete.hom_eq
  refine ⟨fun {W} s => ?_⟩
  obtain ⟨s₀, hs₀⟩ := (stackFiniteLocallyFree_toEtaleSection_bijective Qmod (op W)).surjective s
  let S : Sieve W := Presheaf.imageSieve gShf.hom s
  let R : Presieve W := fun V f => IsEtaleSpaceHom (EtaleSiteHom.φ f) ∧ S.arrows f
  have hR_le : Sieve.generate R ≤ S := by
    intro V f hf
    obtain ⟨U, u, r, hr, rfl⟩ := hf
    exact S.downward_closed hr.2 u
  apply (etaleTopology Z.toSchPseudofunctor).superset_covering hR_le
  apply Precoverage.generate_mem_toGrothendieck
  refine ⟨fun _ _ hf => hf.1, fun x => ?_⟩
  -- Step 1: pick an étale scheme atlas `a : h_T ⟶ W.V` hitting `x` at `t₀ : T`.
  obtain ⟨T, a, ha⟩ := W.V.property.exists_etaleAtlas
  obtain ⟨t₀, ht₀⟩ := etaleAtlas_points_surjective a ha x
  let a' : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T ⟶ W.V := ⟨a⟩
  have haet : IsEtaleSpaceHom a' := isEtaleSpaceHom_of_etaleAtlas a' ha
  let V_T : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor :=
    { V := TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T
      v := (ofPresheafHom a'.hom).vcomp W.v
      isEtale := compositionRepresentableEtale _ _ ((isEtaleSpaceHom_iff _).1 haet) W.isEtale }
  let f_T : V_T ⟶ W := (⟨a', Iso.refl _⟩ : EtaleSiteHom V_T W)
  let j_T : V_T.V.obj.Elements := Functor.elementsMk (yoneda.obj T) (op T) (𝟙 T)
  let z_T : Z.toSchPseudofunctor.CoGrothendieck := etaleElemToCoGroth V_T j_T
  let s_T : ModuleCat.sectionsSubmodule (etaleSectionsFunctor Qmod.carrier V_T) :=
    (stackFiniteLocallyFree_etalePresheaf Qmod.carrier).map f_T.op s₀
  let q_sec : (obj z_T).obj.val.obj (op ⊤) := s_T.1 j_T
  -- Step 2: `quotπ z_T` is Zariski-locally surjective on `T = z_T.base`, so `q_sec` lifts on an
  -- open neighborhood `U` of `t₀`.
  have : HasSheafify (Opens.grothendieckTopology z_T.base) AddCommGrpCat.{u} :=
    Stacks.Topology.RingedSpaceSheafifyOpens.opensHasSheafifyAddCommGrpCat
      (X := z_T.base.toRingedSpace)
  have : (Opens.grothendieckTopology z_T.base).WEqualsLocallyBijective AddCommGrpCat.{u} :=
    Stacks.Topology.RingedSpaceSheafifyOpens.opensWEqualsLocallyBijectiveAddCommGrpCat
      (X := z_T.base.toRingedSpace)
  have hloc_T : Presheaf.IsLocallySurjective (Opens.grothendieckTopology z_T.base)
      ((PresheafOfModules.toPresheaf z_T.base.ringCatSheaf.obj).map (quotπ z_T).val) :=
    (Stacks.SheafOfModules.EpiMono.epi_iff_isLocallySurjective (quotπ z_T)).1 (hepi z_T)
  have hcov_T := hloc_T.imageSieve_mem q_sec
  obtain ⟨U₀, inc, hinc, ht₀U⟩ := hcov_T t₀ (Set.mem_univ t₀)
  obtain ⟨u, hu⟩ := hinc
  let U : T.Opens := U₀
  -- Step 3: build the open subscheme chart `V_U ⟶ V_T ⟶ W`.
  let ι_U : U.toScheme ⟶ T := U.ι
  have hpre_et : MorphismProperty.presheaf @Etale (yoneda.map ι_U) :=
    MorphismProperty.relative_map (P := @Etale) (F := yoneda) inferInstance
  have hι_et : IsEtaleSpaceHom (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map ι_U) :=
    (isEtaleSpaceHom_iff _).2 (isRepresentableEtale_of_presheaf
      (W := TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T) (yoneda.map ι_U) hpre_et)
  let V_U : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor :=
    { V := TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj U.toScheme
      v := (ofPresheafHom (yoneda.map ι_U)).vcomp V_T.v
      isEtale := compositionRepresentableEtale _ _ ((isEtaleSpaceHom_iff _).1 hι_et) V_T.isEtale }
  let f_U : V_U ⟶ V_T :=
    (⟨TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map ι_U, Iso.refl _⟩ : EtaleSiteHom V_U V_T)
  let f_x : V_U ⟶ W := f_U ≫ f_T
  have hfx_et : IsEtaleSpaceHom (EtaleSiteHom.φ f_x) :=
    isEtaleSpaceHom_comp _ _ hι_et haet
  have hfx_pt : ∃ y : Points V_U.V.obj, Points.map (EtaleSiteHom.φ f_x).hom y = x := by
    refine ⟨schemePoint U.toScheme ⟨t₀, ht₀U⟩, ?_⟩
    have hcomp_pts : ∀ {F₁ F₂ F₃ : SchemePresheaf.{u}} (φ : F₁ ⟶ F₂) (ψ : F₂ ⟶ F₃)
        (pt : Points F₁), Points.map (φ ≫ ψ) pt = Points.map ψ (Points.map φ pt) := by
      intro F₁ F₂ F₃ φ ψ pt
      obtain ⟨r, rfl⟩ := Points.exists_rep pt
      simp only [Points.map_mk]
      rfl
    change Points.map (yoneda.map ι_U ≫ a) (schemePoint U.toScheme ⟨t₀, ht₀U⟩) = x
    rw [hcomp_pts, schemePoint_map ι_U ⟨t₀, ht₀U⟩]
    exact ht₀
  -- Step 4: pull `u` back along `a_U : z_U ⟶ z_T` to lift `s` over `V_U`.
  let j_U : V_U.V.obj.Elements := Functor.elementsMk (yoneda.obj U.toScheme) (op U.toScheme) (𝟙 U.toScheme)
  let z_U : Z.toSchPseudofunctor.CoGrothendieck := etaleElemToCoGroth V_U j_U
  let m_U : j_T ⟶ (NatTrans.mapElements f_U.φ.hom).obj j_U :=
    ⟨ι_U.op, by
      change (yoneda.obj T).map ι_U.op (𝟙 T) = 𝟙 U.toScheme ≫ ι_U
      simp⟩
  let a_U : z_U ⟶ z_T := etaleSiteHomToCoGroth f_U j_U ≫ etaleElemHomToCoGroth V_T m_U
  have ha_U_base : a_U.base = ι_U := Category.id_comp ι_U
  have hpre_U : a_U.base ⁻¹ᵁ U = ⊤ := by
    rw [ha_U_base]
    exact U.ι_preimage_self
  let X_T := (Pseudofunctor.CoGrothendieck.map p).obj z_T
  let X_U := (Pseudofunctor.CoGrothendieck.map p).obj z_U
  let aY := (Pseudofunctor.CoGrothendieck.map p).map a_U
  let u_pb : ((Scheme.Modules.pullback a_U.base).obj (Fmod.pullback X_T).obj).val.obj (op ⊤) :=
    (((Scheme.Modules.pullback a_U.base).obj (Fmod.pullback X_T).obj).val.map
      (eqToHom hpre_U.symm).op).hom (a_U.base.pullbackSections (Fmod.pullback X_T).obj U u)
  let v_U : (Fmod.pullback X_U).obj.val.obj (op ⊤) :=
    ((stackFiniteLocallyFree_trans Fmod aY).hom.hom.val.app (op ⊤)).hom
      (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj a_U.base (Fmod.pullback X_T)).symm).val.app
        (op ⊤)).hom u_pb)
  let e_top : Emod.carrier.val.obj (op z_U) :=
    ((Fmod.pullbackIso X_U).inv.app (op (Over.mk (𝟙 X_U)))).hom
      ((((Scheme.Modules.pullbackId X_U.base).inv.app (Fmod.pullback X_U).obj).val.app (op ⊤)).hom v_U)
  have he_top_map : (qMap.val.app (op z_U)).hom e_top =
      (Qmod.carrier.val.map a_U.op).hom q_sec := by
    have hq_ev : (qMap.val.app (op z_U)).hom e_top = ((quotπ z_U).val.app (op ⊤)).hom v_U := by
      rw [hqMap_app z_U]
      have h1 : ((Fmod.pullbackIso X_U).hom.app (op (Over.mk (𝟙 X_U)))).hom e_top =
          (((Scheme.Modules.pullbackId X_U.base).inv.app (Fmod.pullback X_U).obj).val.app (op ⊤)).hom v_U := by
        have h := congrArg (fun φ => φ.app (op (Over.mk (𝟙 X_U)))) (Fmod.pullbackIso X_U).inv_hom_id
        exact congrArg (fun φ => φ.hom
          ((((Scheme.Modules.pullbackId X_U.base).inv.app (Fmod.pullback X_U).obj).val.app (op ⊤)).hom v_U)) h
      have h2 : (((Scheme.Modules.pullbackId X_U.base).hom.app (Fmod.pullback X_U).obj).val.app (op ⊤)).hom
            ((((Scheme.Modules.pullbackId X_U.base).inv.app (Fmod.pullback X_U).obj).val.app (op ⊤)).hom v_U) =
          v_U := by
        have h := congrArg (fun φ => φ.app (Fmod.pullback X_U).obj)
          (Scheme.Modules.pullbackId X_U.base).inv_hom_id
        exact congrArg (fun φ => φ.app ⊤ v_U) h
      show ((quotπ z_U).val.app (op ⊤)).hom
          ((((Scheme.Modules.pullbackId X_U.base).hom.app (Fmod.pullback X_U).obj).val.app (op ⊤)).hom
            (((Fmod.pullbackIso X_U).hom.app (op (Over.mk (𝟙 X_U)))).hom e_top)) = _
      rw [h1, h2]
    refine hq_ev.trans ?_
    have hsq_app := congrArg (fun φ => φ.val.app (op ⊤)) (hsquare a_U)
    have hsq_el := congrArg (fun φ => φ.hom
      (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj a_U.base (Fmod.pullback X_T)).symm).val.app
        (op ⊤)).hom u_pb)) hsq_app
    refine hsq_el.trans ?_
    have hcancelE : ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj a_U.base (Fmod.pullback X_T))).val.app
          (op ⊤)).hom
        (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj a_U.base (Fmod.pullback X_T)).symm).val.app
          (op ⊤)).hom u_pb) = u_pb := by
      have h := congrArg (fun φ => φ.val.app (op ⊤))
        (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj a_U.base (Fmod.pullback X_T))).inv_hom_id
      exact congrArg (fun φ => φ.hom u_pb) h
    have hpb_eq : (((Scheme.Modules.pullback a_U.base).map (quotπ z_T)).val.app (op ⊤)).hom u_pb =
        a_U.base.pullbackSections (obj z_T).obj ⊤ q_sec := by
      have hnat_res := congrArg (fun φ => φ.hom (a_U.base.pullbackSections (Fmod.pullback X_T).obj U u))
        (((Scheme.Modules.pullback a_U.base).map (quotπ z_T)).val.naturality (eqToHom hpre_U.symm).op)
      refine hnat_res.trans ?_
      change (((Scheme.Modules.pullback a_U.base).obj (obj z_T).obj).val.map (eqToHom hpre_U.symm).op).hom
          ((((Scheme.Modules.pullback a_U.base).map (quotπ z_T)).app (a_U.base ⁻¹ᵁ U))
            (a_U.base.pullbackSections (Fmod.pullback X_T).obj U u)) = _
      rw [Scheme.Hom.pullbackSections_naturality a_U.base (Fmod.pullback X_T).obj U (quotπ z_T) u]
      have hstep : (((Scheme.Modules.pullback a_U.base).obj (obj z_T).obj).val.map
            (eqToHom hpre_U.symm).op).hom
          (a_U.base.pullbackSections (obj z_T).obj U ((quotπ z_T).app U u)) =
        (((Scheme.Modules.pullback a_U.base).obj (obj z_T).obj).val.map
            (eqToHom hpre_U.symm).op).hom
          (a_U.base.pullbackSections (obj z_T).obj U (((obj z_T).obj.presheaf.map inc.op) q_sec)) :=
        congrArg (fun t => (((Scheme.Modules.pullback a_U.base).obj (obj z_T).obj).val.map
          (eqToHom hpre_U.symm).op).hom (a_U.base.pullbackSections (obj z_T).obj U t)) hu
      refine hstep.trans ?_
      rw [← Scheme.Hom.pullbackSections_restrict a_U.base (obj z_T).obj ⊤ inc q_sec]
      change ((((Scheme.Modules.pullback a_U.base).obj (obj z_T).obj).presheaf.map
          ((TopologicalSpace.Opens.map a_U.base.base).map inc).op ≫
        ((Scheme.Modules.pullback a_U.base).obj (obj z_T).obj).presheaf.map
          (eqToHom hpre_U.symm).op)
          (a_U.base.pullbackSections (obj z_T).obj ⊤ q_sec)) = _
      rw [← Functor.map_comp, ← op_comp]
      have htop : (eqToHom hpre_U.symm ≫ (TopologicalSpace.Opens.map a_U.base.base).map inc :
          (⊤ : z_U.base.Opens) ⟶ a_U.base ⁻¹ᵁ (⊤ : z_T.base.Opens)) = 𝟙 ⊤ :=
        Subsingleton.elim _ _
      exact (congrArg (fun f : (⊤ : z_U.base.Opens) ⟶ a_U.base ⁻¹ᵁ (⊤ : z_T.base.Opens) =>
        (((Scheme.Modules.pullback a_U.base).obj (obj z_T).obj).presheaf.map f.op)
          (a_U.base.pullbackSections (obj z_T).obj ⊤ q_sec)) htop).trans
        (by
          change (((Scheme.Modules.pullback a_U.base).obj (obj z_T).obj).presheaf.map
            (𝟙 (op (⊤ : z_U.base.Opens)))) _ = _
          rw [CategoryTheory.Functor.map_id]
          rfl)
    show ((trans a_U).hom.hom.val.app (op ⊤)).hom
        (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj a_U.base (obj z_T)).symm).val.app (op ⊤)).hom
          ((((Scheme.Modules.pullback a_U.base).map (quotπ z_T)).val.app (op ⊤)).hom
            (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj a_U.base (Fmod.pullback X_T))).val.app (op ⊤)).hom
              (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj a_U.base (Fmod.pullback X_T)).symm).val.app
                (op ⊤)).hom u_pb)))) =
      (stackFiniteLocallyFree_restrictOfTrans obj trans a_U) q_sec
    rw [hcancelE, hpb_eq]
    rfl
  have hres_jU : ((stackFiniteLocallyFree_etalePresheaf Qmod.carrier).map f_x.op s₀).1 j_U =
      (Qmod.carrier.val.map a_U.op).hom q_sec := by
    have hcomp_s : (stackFiniteLocallyFree_etalePresheaf Qmod.carrier).presheaf.map f_x.op s₀ =
        (stackFiniteLocallyFree_etalePresheaf Qmod.carrier).presheaf.map f_U.op s_T := by
      change (stackFiniteLocallyFree_etalePresheaf Qmod.carrier).presheaf.map (f_T.op ≫ f_U.op) s₀ = _
      rw [Functor.map_comp]
      rfl
    change ((stackFiniteLocallyFree_etalePresheaf Qmod.carrier).presheaf.map f_x.op s₀).1 j_U = _
    rw [hcomp_s]
    change (Qmod.carrier.val.presheaf.map (etaleSiteHomToCoGroth f_U j_U).op)
        (s_T.1 ((NatTrans.mapElements f_U.φ.hom).obj j_U)) = _
    have hcompat_T := s_T.2 m_U
    change (Qmod.carrier.val.presheaf.map (etaleElemHomToCoGroth V_T m_U).op) q_sec =
        s_T.1 ((NatTrans.mapElements f_U.φ.hom).obj j_U) at hcompat_T
    rw [← hcompat_T]
    change (Qmod.carrier.val.presheaf.map (etaleElemHomToCoGroth V_T m_U).op ≫
      Qmod.carrier.val.presheaf.map (etaleSiteHomToCoGroth f_U j_U).op) q_sec = _
    rw [← Functor.map_comp]
    rfl
  -- Extend `e_top` to a compatible family over `V_U` via Yoneda.
  let mkHom : ∀ k : V_U.V.obj.Elements, j_U ⟶ k := fun k =>
    ⟨k.2.op, Category.comp_id k.2⟩
  let e_fam : ModuleCat.sectionsSubmodule (etaleSectionsFunctor Emod.carrier V_U) :=
    ⟨fun k => (Emod.carrier.val.presheaf.map (etaleElemHomToCoGroth V_U (mkHom k)).op) e_top,
      fun {k₁ k₂} g => by
        have hmk : mkHom k₁ ≫ g = mkHom k₂ := by
          apply Functor.Elements.hom_ext
          change k₁.2.op ≫ g.1 = k₂.2.op
          have hg : (yoneda.obj U.toScheme).map g.1 k₁.2 = k₂.2 := g.2
          have hg' : g.1.unop ≫ k₁.2 = k₂.2 := hg
          exact congrArg Quiver.Hom.op hg'
        change (Emod.carrier.val.presheaf.map (etaleElemHomToCoGroth V_U (mkHom k₁)).op ≫
            Emod.carrier.val.presheaf.map (etaleElemHomToCoGroth V_U g).op) e_top =
          (Emod.carrier.val.presheaf.map (etaleElemHomToCoGroth V_U (mkHom k₂)).op) e_top
        rw [← Functor.map_comp, ← op_comp, ← elemHom_comp, hmk]⟩
  have he_fam_eq : ∀ k : V_U.V.obj.Elements,
      (qMap.val.app (op (etaleElemToCoGroth V_U k))).hom (e_fam.1 k) =
        ((stackFiniteLocallyFree_etalePresheaf Qmod.carrier).map f_x.op s₀).1 k := by
    intro k
    change (qMap.val.app (op (etaleElemToCoGroth V_U k))).hom
        ((Emod.carrier.val.map (etaleElemHomToCoGroth V_U (mkHom k)).op).hom e_top) = _
    have hnat_q := congrArg (fun φ => φ.hom e_top)
      (qMap.val.naturality (etaleElemHomToCoGroth V_U (mkHom k)).op)
    refine hnat_q.trans ?_
    change (Qmod.carrier.val.map (etaleElemHomToCoGroth V_U (mkHom k)).op).hom
        ((qMap.val.app (op z_U)).hom e_top) = _
    rw [he_top_map, ← hres_jU]
    exact ((stackFiniteLocallyFree_etalePresheaf Qmod.carrier).map f_x.op s₀).2 (mkHom k)
  refine ⟨V_U, f_x, ⟨hfx_et, ?_⟩, hfx_pt⟩
  refine ⟨stackFiniteLocallyFree_toEtaleSection Emod (op V_U) e_fam, ?_⟩
  change ((stackFiniteLocallyFree_toEtaleMap qMap).val.app (op V_U)).hom
      (stackFiniteLocallyFree_toEtaleSection Emod (op V_U) e_fam) =
    (stackFiniteLocallyFree_toEtale Qmod).val.map f_x.op s
  rw [← hs₀, stackFiniteLocallyFree_toEtaleMap_section qMap (op V_U) e_fam _ he_fam_eq,
    stackFiniteLocallyFree_toEtaleSection_naturality]

/-- Generic assembly of a Cartesian quotient module and short exact étale sequence from
pointwise scheme-level short exactness and transition compatibility, stated over an
abstract stack `Z`. -/
private theorem stackQuot_exists_of_pointwise
    {Z Yb : StackInGroupoids.{u}} {p : StackInGroupoids.Hom Z Yb}
    {Fmod : StackFiniteLocallyFreeModule Yb}
    {Lmod : StackFiniteLocallyFreeModule Z}
    (ι : Lmod.carrier ⟶ (stackFiniteLocallyFree_pullback p Fmod).carrier)
    (obj : ∀ z : Z.toSchPseudofunctor.CoGrothendieck, FiniteLocallyFreeSheaf z.base)
    (trans : ∀ {z' z : Z.toSchPseudofunctor.CoGrothendieck} (a : z' ⟶ z),
      (FiniteLocallyFreeSheaf.pullback a.base).obj (obj z) ≅ obj z')
    (trans_id : ∀ (z : Z.toSchPseudofunctor.CoGrothendieck),
      trans (𝟙 z) = (FiniteLocallyFreeSheaf.pullbackId z.base).app (obj z))
    (trans_comp : ∀ {z'' z' z : Z.toSchPseudofunctor.CoGrothendieck} (a : z'' ⟶ z') (b : z' ⟶ z),
      trans (a ≫ b) =
        ((FiniteLocallyFreeSheaf.pullbackComp a.base b.base).symm.app (obj z) ≪≫
          (FiniteLocallyFreeSheaf.pullback a.base).mapIso (trans b)) ≪≫ trans a)
    (incl_sch : ∀ z : Z.toSchPseudofunctor.CoGrothendieck,
      (Lmod.pullback z).obj ⟶ (Fmod.pullback ((Pseudofunctor.CoGrothendieck.map p).obj z)).obj)
    (quotπ : ∀ z : Z.toSchPseudofunctor.CoGrothendieck,
      (Fmod.pullback ((Pseudofunctor.CoGrothendieck.map p).obj z)).obj ⟶ (obj z).obj)
    (hzero : ∀ z : Z.toSchPseudofunctor.CoGrothendieck, incl_sch z ≫ quotπ z = 0)
    (hse : ∀ z : Z.toSchPseudofunctor.CoGrothendieck,
      (ShortComplex.mk (incl_sch z) (quotπ z) (hzero z)).ShortExact)
    (eL : ∀ z : Z.toSchPseudofunctor.CoGrothendieck,
      Lmod.carrier.val.obj (op z) ≅ (Lmod.pullback z).obj.val.obj (op ⊤))
    (hι_app : ∀ z : Z.toSchPseudofunctor.CoGrothendieck,
      ι.val.app (op z) =
        (eL z).hom ≫
          (incl_sch z).val.app (op ⊤) ≫
          (((Scheme.Modules.pullbackId (((Pseudofunctor.CoGrothendieck.map p).obj z).base)).inv.app
            (Fmod.pullback ((Pseudofunctor.CoGrothendieck.map p).obj z)).obj).val.app (op ⊤)) ≫
          (Fmod.pullbackIso ((Pseudofunctor.CoGrothendieck.map p).obj z)).inv.app
            (op (Over.mk (𝟙 ((Pseudofunctor.CoGrothendieck.map p).obj z)))))
    (hsquare : ∀ {z' z : Z.toSchPseudofunctor.CoGrothendieck} (a : z' ⟶ z),
      (stackFiniteLocallyFree_trans Fmod ((Pseudofunctor.CoGrothendieck.map p).map a)).hom.hom ≫
          quotπ z' =
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj a.base
            (Fmod.pullback ((Pseudofunctor.CoGrothendieck.map p).obj z))) ≫
          (Scheme.Modules.pullback a.base).map (quotπ z) ≫
          eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj a.base (obj z)).symm ≫
          (trans a).hom.hom)
    {r : ℕ}
    (hrank : ∀ (z : Z.toSchPseudofunctor.CoGrothendieck) (t : z.base), (obj z).rank t = r) :
    ∃ (Q : StackFiniteLocallyFreeModule Z)
      (qMap : (stackFiniteLocallyFree_pullback p Fmod).carrier ⟶ Q.carrier),
      (∀ (z : Z.toSchPseudofunctor.CoGrothendieck) (t : z.base),
        (Q.pullback z).rank t = r) ∧
      ∃ hcomp : stackFiniteLocallyFree_toEtaleMap ι ≫
          stackFiniteLocallyFree_toEtaleMap qMap = 0,
        (ShortComplex.mk (stackFiniteLocallyFree_toEtaleMap ι)
          (stackFiniteLocallyFree_toEtaleMap qMap) hcomp).ShortExact := by
  let Q : StackFiniteLocallyFreeModule Z :=
    stackFiniteLocallyFree_ofTrans obj trans trans_id trans_comp
  let qMapApp : ∀ y : (Z.toSchPseudofunctor.CoGrothendieck)ᵒᵖ,
      (stackFiniteLocallyFree_pullback p Fmod).carrier.val.obj y ⟶
        Q.carrier.val.obj y := fun y =>
    let x := (Pseudofunctor.CoGrothendieck.map p).obj y.unop
    (Fmod.pullbackIso x).hom.app (op (Over.mk (𝟙 x))) ≫
      ((Scheme.Modules.pullbackId x.base).hom.app (Fmod.pullback x).obj).val.app (op ⊤) ≫
      (quotπ y.unop).val.app (op ⊤)
  let qMap : (stackFiniteLocallyFree_pullback p Fmod).carrier ⟶ Q.carrier :=
    { val :=
        { app := qMapApp
          naturality := fun {_ _} a =>
            stackQuotMapApp_naturality_of_square quotπ a.unop (hsquare a.unop) } }
  let eE : ∀ z : Z.toSchPseudofunctor.CoGrothendieck,
      (stackFiniteLocallyFree_pullback p Fmod).carrier.val.obj (op z) ≅
        (Fmod.pullback ((Pseudofunctor.CoGrothendieck.map p).obj z)).obj.val.obj (op ⊤) := fun z =>
    let x := (Pseudofunctor.CoGrothendieck.map p).obj z
    { hom := (Fmod.pullbackIso x).hom.app (op (Over.mk (𝟙 x))) ≫
        ((Scheme.Modules.pullbackId x.base).hom.app (Fmod.pullback x).obj).val.app (op ⊤)
      inv := (((Scheme.Modules.pullbackId x.base).inv.app (Fmod.pullback x).obj).val.app (op ⊤)) ≫
        (Fmod.pullbackIso x).inv.app (op (Over.mk (𝟙 x)))
      hom_inv_id := by
        have h1 : (Fmod.pullbackIso x).hom.app (op (Over.mk (𝟙 x))) ≫
            (Fmod.pullbackIso x).inv.app (op (Over.mk (𝟙 x))) = 𝟙 _ :=
          congrArg (fun α => α.app (op (Over.mk (𝟙 x)))) (Fmod.pullbackIso x).hom_inv_id
        have h2 : (((Scheme.Modules.pullbackId x.base).hom.app (Fmod.pullback x).obj).val.app (op ⊤)) ≫
            (((Scheme.Modules.pullbackId x.base).inv.app (Fmod.pullback x).obj).val.app (op ⊤)) = 𝟙 _ :=
          congrArg (fun α => α.val.app (op ⊤))
            ((Scheme.Modules.pullbackId x.base).app (Fmod.pullback x).obj).hom_inv_id
        exact (Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ _) h2).trans (Category.id_comp _)))).trans h1)
      inv_hom_id := by
        have h1 : (Fmod.pullbackIso x).inv.app (op (Over.mk (𝟙 x))) ≫
            (Fmod.pullbackIso x).hom.app (op (Over.mk (𝟙 x))) = 𝟙 _ :=
          congrArg (fun α => α.app (op (Over.mk (𝟙 x)))) (Fmod.pullbackIso x).inv_hom_id
        have h2 : (((Scheme.Modules.pullbackId x.base).inv.app (Fmod.pullback x).obj).val.app (op ⊤)) ≫
            (((Scheme.Modules.pullbackId x.base).hom.app (Fmod.pullback x).obj).val.app (op ⊤)) = 𝟙 _ :=
          congrArg (fun α => α.val.app (op ⊤))
            ((Scheme.Modules.pullbackId x.base).app (Fmod.pullback x).obj).inv_hom_id
        exact (Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ _) h1).trans (Category.id_comp _)))).trans h2) }
  have hι_iso : ∀ z : Z.toSchPseudofunctor.CoGrothendieck,
      ι.val.app (op z) = (eL z).hom ≫ (incl_sch z).val.app (op ⊤) ≫ (eE z).inv := fun z =>
    (hι_app z).trans (congrArg ((eL z).hom ≫ ·) (Category.assoc _ _ _).symm)
  have hq_iso : ∀ z : Z.toSchPseudofunctor.CoGrothendieck,
      qMap.val.app (op z) = (eE z).hom ≫ (quotπ z).val.app (op ⊤) := fun z =>
    (Category.assoc _ _ _).symm
  have hcomp_carrier : ι ≫ qMap = 0 := by
    apply SheafOfModules.Hom.ext
    apply PresheafOfModules.hom_ext
    intro y
    change ι.val.app y ≫ qMap.val.app y = 0
    have h3 : ((incl_sch y.unop).val.app (op ⊤)) ≫ ((quotπ y.unop).val.app (op ⊤)) =
        ((0 : (Lmod.pullback y.unop).obj ⟶ (obj y.unop).obj).val.app (op ⊤)) :=
      congrArg (fun φ => φ.val.app (op ⊤)) (hzero y.unop)
    exact (congrArg₂ (· ≫ ·) (hι_iso y.unop) (hq_iso y.unop)).trans
      ((moduleCat_conj_comp (eL y.unop) ((incl_sch y.unop).val.app (op ⊤)) (eE y.unop)
        ((quotπ y.unop).val.app (op ⊤))).trans
        ((congrArg ((eL y.unop).hom ≫ ·) h3).trans Limits.comp_zero))
  have hinj_pt : ∀ z : Z.toSchPseudofunctor.CoGrothendieck,
      Function.Injective (ι.val.app (op z)).hom := fun z => by
    have hinj_sch : Function.Injective ((incl_sch z).val.app (op ⊤)).hom :=
      Stacks.SheafOfModules.injective_val_app_of_isLimit_kernelFork (hse z).fIsKernel (op ⊤)
    have h := moduleCat_conj_inj (eL z) ((incl_sch z).val.app (op ⊤)) (eE z) hinj_sch
    exact (hι_iso z).symm ▸ h
  have hex_pt : ∀ (z : Z.toSchPseudofunctor.CoGrothendieck)
      (v : (stackFiniteLocallyFree_pullback p Fmod).carrier.val.obj (op z)),
      (qMap.val.app (op z)).hom v = 0 →
      ∃ a : Lmod.carrier.val.obj (op z), (ι.val.app (op z)).hom a = v := fun z v hv => by
    have h := moduleCat_conj_ex (eL z) ((incl_sch z).val.app (op ⊤)) (eE z)
      ((quotπ z).val.app (op ⊤))
      (fun w hw => Stacks.SheafOfModules.mem_range_val_app_of_isLimit_kernelFork
        (hse z).fIsKernel (op ⊤) hw)
      v ((congrArg (fun φ => φ.hom v) (hq_iso z)).symm.trans hv)
    obtain ⟨a, ha⟩ := h
    exact ⟨a, (congrArg (fun φ => φ.hom a) (hι_iso z)).trans ha⟩
  have hcomp_et : stackFiniteLocallyFree_toEtaleMap ι ≫
      stackFiniteLocallyFree_toEtaleMap qMap = 0 :=
    (stackFiniteLocallyFree_toEtaleMap_comp ι qMap).symm.trans
      (by rw [hcomp_carrier]; exact stackFiniteLocallyFree_toEtaleMap_zero)
  refine ⟨Q, qMap, hrank, hcomp_et, ?_⟩
  obtain ⟨hker⟩ := etale_isLimit_kernelFork_of_pointwise ι qMap hcomp_carrier hinj_pt hex_pt
  have hloc : Sheaf.IsLocallySurjective
      ((SheafOfModules.toSheaf.{u + 1} (structureSheaf Z.toSchPseudofunctor)).map
        (stackFiniteLocallyFree_toEtaleMap qMap)) :=
    etale_isLocallySurjective_of_pointwise quotπ (fun z => (hse z).epi_g) hsquare qMap (fun _ => rfl)
  let S := ShortComplex.mk (stackFiniteLocallyFree_toEtaleMap ι)
    (stackFiniteLocallyFree_toEtaleMap qMap) hcomp_et
  let Sab := S.map (SheafOfModules.toSheaf.{u + 1} (structureSheaf Z.toSchPseudofunctor))
  exact CategoryTheory.ShortExact.reflects_shortExact_of_faithful
    (SheafOfModules.toSheaf.{u + 1} (structureSheaf Z.toSchPseudofunctor))
    (@ShortComplex.shortExact_of_isLocallySurjective _ _ _ Sab hker hloc)

end ProjTautQuot

/-- The tautological quotient `Q = p^* F / 𝒪(-1)` on the stack projective bundle: a locally
free module of rank `ρ - 1` with `p^* F ⟶ Q` making the tautological sequence short exact over
the étale site. -/
@[blueprint "projective_bundle_tautological_quotient"]
theorem projectiveBundleTautologicalQuotient
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    {ρ : ℕ} (hρ : 1 ≤ ρ)
    (F : StackFiniteLocallyFreeModule Y.X)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = ρ) :
    let P := (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY.1 F ρ hF))
    let p := (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY.1 F ρ hF))
    let taut := stackTautologicalLineSubbundle Y hY.1 F hF
    ∃ (Q : StackFiniteLocallyFreeModule P.X)
      (qMap : (stackFiniteLocallyFree_pullback p.left F).carrier ⟶ Q.carrier),
      (∀ (y : P.X.toSchPseudofunctor.CoGrothendieck) (t : y.base),
        (Q.pullback y).rank t = ρ - 1) ∧
      ∃ hcomp : stackFiniteLocallyFree_toEtaleMap taut.inclusion ≫
          stackFiniteLocallyFree_toEtaleMap qMap = 0,
        (ShortComplex.mk (stackFiniteLocallyFree_toEtaleMap taut.inclusion)
          (stackFiniteLocallyFree_toEtaleMap qMap) hcomp).ShortExact :=
  @stackQuot_exists_of_pointwise
    (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY.1 F ρ hF)).X
    Y.X
    (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY.1 F ρ hF)).left
    F
    (stackTautologicalLineSubbundle Y hY.1 F hF).line
    (stackTautologicalLineSubbundle Y hY.1 F hF).inclusion
    (@projTautQuotObj _ Y hY.1 F ρ hF hρ)
    (@projTautQuotTrans _ Y hY.1 F ρ hF hρ)
    (@projTautQuotTrans_id _ Y hY.1 F ρ hF hρ)
    (@projTautQuotTrans_comp _ Y hY.1 F ρ hF hρ)
    (fun z => tautologicalInclAtPoint Y hY.1 F hF z)
    (fun z => (projTautQuotπ Y hY.1 F hF hρ z).hom)
    (fun z =>
      (congrArg (· ≫ (projTautQuotπ Y hY.1 F hF hρ z).hom)
        (projTautInclFLF_hom Y hY.1 F hF z).symm).trans
        ((congrArg ((projTautInclFLF Y hY.1 F hF z).hom ≫ ·)
          (projTautQuotπ_hom Y hY.1 F hF hρ z)).trans
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ _) (cokernel.condition _)).trans Limits.zero_comp))))
    (fun z => by
      let S₁ := ShortComplex.mk (tautologicalInclAtPoint Y hY.1 F hF z)
        (projTautQuotπ Y hY.1 F hF hρ z).hom
        ((congrArg (· ≫ (projTautQuotπ Y hY.1 F hF hρ z).hom)
          (projTautInclFLF_hom Y hY.1 F hF z).symm).trans
          ((congrArg ((projTautInclFLF Y hY.1 F hF z).hom ≫ ·)
            (projTautQuotπ_hom Y hY.1 F hF hρ z)).trans
            ((Category.assoc _ _ _).symm.trans
              ((congrArg (· ≫ _) (cokernel.condition _)).trans Limits.zero_comp))))
      let S₂ := ShortComplex.mk (projTautInclFLF Y hY.1 F hF z).hom
        (projTautQuotπ Y hY.1 F hF hρ z).hom
        (show (projTautInclFLF Y hY.1 F hF z).hom ≫ (projTautQuotπ Y hY.1 F hF hρ z).hom = 0 from by
          rw [projTautQuotπ_hom, ← Category.assoc, cokernel.condition, Limits.zero_comp])
      let e : S₁ ≅ S₂ := ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
        ((Category.id_comp _).trans
          ((projTautInclFLF_hom Y hY.1 F hF z).trans (Category.comp_id _).symm))
        ((Category.id_comp _).trans (Category.comp_id _).symm)
      exact (ShortComplex.shortExact_iff_of_iso e).2 (projTautSchemeShortExact Y hY.1 F hF hρ z))
    (fun _ => Iso.refl _)
    (fun z => (Category.id_comp (stackTautologicalInclusionApp Y hY.1 F hF (op z))).symm)
    (fun {_ _} a => by
      have hsq := projTautQuotπ_trans Y hY.1 F hF hρ a
      have hpb := stackFiniteLocallyFree_trans_pullback
        (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale F)
          (stackFiniteLocallyFree_toEtale_hasRank hY.1 F ρ hF)).left F a
      rw [hpb] at hsq
      exact hsq)
    (ρ - 1)
    (fun y t => projTautQuotObj_rank Y hY.1 F hF hρ y t)

end HodgeAtoms.Stack
