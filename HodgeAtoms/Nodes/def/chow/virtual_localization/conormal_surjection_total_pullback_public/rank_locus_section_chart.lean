module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.squareCellComponent
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleChartMorphism
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_total_pullback_public.rank_locus_conormal_compare
public import HodgeAtoms.Nodes.def.stack_layer.cogrothendieck_map_iso
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.property_transfer
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.«def».chow.stack_deformation_base_change.centre_ideal
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow_base_change
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.inducedPullbackCompat_helpers.bundle_pullback_map_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.inducedPullbackCompat_helpers.scheme_deformation_lift
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_exists.section_base_change
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.chartCompatible.general.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.l2Bridge
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.smooth_chart_of_square
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_module_cell_map
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleChartMorphism.api
import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.structure_presheaf_is_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.composition_representable_etale_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- Constructs matched étale closed base-change charts `B₀` (of `w₀`, with étale surjective `j₀`)
and `B₁` (of `w₁`, over the same étale atlas of `Z` via the fibrewise equivalence `ψ`), together
with smooth charts `A₁`, `A₀`, `A_F` over `B₀.t ≫ pZ`. -/
theorem exists_rankLocus_matched_charts
    {K : Type u} [Field K]
    {W₁ W₀ Z : StackOver (Spec (CommRingCat.of K))}
    {w₁ : StackOver.Hom W₁ Z} {w₀ : StackOver.Hom W₀ Z}
    (hZ : IsSeparatedDMFiniteType Z)
    (hw₁ : IsClosedImmersion w₁.left) (hw₀ : IsClosedImmersion w₀.left)
    {L₁ L₀ F₀ X₀ : StackInGroupoids.{u}}
    {p₁ : StackInGroupoids.Hom W₁.X L₁} {p₀ : StackInGroupoids.Hom W₀.X L₀}
    {f₁ : StackInGroupoids.Hom L₁ X₀} {f₀ : StackInGroupoids.Hom L₀ X₀}
    {fF : StackInGroupoids.Hom F₀ X₀} {pZ : StackInGroupoids.Hom Z.X X₀}
    (cell₁ : (show W₁.X.toSchPseudofunctor ⟶ L₁.toSchPseudofunctor from p₁) ≫
        (show L₁.toSchPseudofunctor ⟶ X₀.toSchPseudofunctor from f₁) ≅
      (show W₁.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from w₁.left) ≫
        (show Z.X.toSchPseudofunctor ⟶ X₀.toSchPseudofunctor from pZ))
    (hsq₁ : IsTwoCartesian p₁ w₁.left f₁ pZ)
    (cell₀ : (show W₀.X.toSchPseudofunctor ⟶ L₀.toSchPseudofunctor from p₀) ≫
        (show L₀.toSchPseudofunctor ⟶ X₀.toSchPseudofunctor from f₀) ≅
      (show W₀.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from w₀.left) ≫
        (show Z.X.toSchPseudofunctor ⟶ X₀.toSchPseudofunctor from pZ))
    (hsq₀ : IsTwoCartesian p₀ w₀.left f₀ pZ)
    (hfF : IsClosedImmersion fF)
    (hpZ : IsRepresentableWith (HoldsViaSome @Smooth) pZ)
    (ψ : StackOver.Hom W₀ W₁) (hψEquiv : ψ.left.IsFiberwiseEquiv)
    (hψw : @Iso (W₀.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (ψ.left.vcomp w₁.left) w₀.left) :
    let idZ : StackOver.Hom Z Z := 𝟙 (StackOver.toOver Z)
    let sq : (show W₀.X.toSchPseudofunctor ⟶ W₁.X.toSchPseudofunctor from ψ.left) ≫
        (show W₁.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from w₁.left) ≅
      (show W₀.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from w₀.left) ≫
        (show Z.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from idZ.left) :=
      hψw ≪≫ (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) w₀.left).symm
    ∃ (B₀ : ClosedBaseChangeChart w₀.left)
      (_ : IsRepresentableWith (HoldsViaSome @Etale) B₀.t)
      (j₀ : StackInGroupoids.Hom (schemeStack B₀.u.base) W₀.X)
      (_ : (j₀.app ⟨op B₀.u.base⟩).toFunctor.obj ⟨⟨𝟙 B₀.u.base⟩⟩ = B₀.u.fiber)
      (_ : IsRepresentableWith (HoldsViaSome @Etale) j₀)
      (_ : IsRepresentableWith (HoldsViaSome @Surjective) j₀)
      (B₁ : ClosedBaseChangeChart w₁.left)
      (_ : IsRepresentableWith (HoldsViaSome @Etale) B₁.t)
      (j₁ : StackInGroupoids.Hom (schemeStack B₁.u.base) W₁.X)
      (_ : (j₁.app ⟨op B₁.u.base⟩).toFunctor.obj ⟨⟨𝟙 B₁.u.base⟩⟩ = B₁.u.fiber)
      (gW : (map ψ.left).obj B₀.u ⟶ B₁.u)
      (gZ : (map idZ.left).obj (schemePointObject B₀.t) ⟶ schemePointObject B₁.t),
      Flat (show B₀.T ⟶ B₁.T from gZ.base) ∧
      ((map w₁.left).map gW ≫ B₁.arrow =
        squareCellComponent ψ.left w₁.left w₀.left idZ.left sq B₀.u ≫
          (map idZ.left).map B₀.arrow ≫ gZ) ∧
      ∃ (_ : IsPullback B₀.immersion (show B₀.u.base ⟶ B₁.u.base from gW.base)
          (show B₀.T ⟶ B₁.T from gZ.base) B₁.immersion)
        (A₁ : ClosedBaseChangeChart f₁)
        (_ : IsRepresentableWith (HoldsViaSome @Smooth) A₁.t)
        (a₁ : (map p₁).obj B₁.u ⟶ A₁.u)
        (b₁ : (map pZ).obj (schemePointObject B₁.t) ⟶ schemePointObject A₁.t)
        (_ : (map f₁).map a₁ ≫ A₁.arrow =
          squareCellComponent p₁ f₁ w₁.left pZ cell₁ B₁.u ≫ (map pZ).map B₁.arrow ≫ b₁)
        (_ : IsPullback B₁.immersion (show B₁.u.base ⟶ A₁.u.base from a₁.base)
          (show B₁.T ⟶ A₁.T from b₁.base) A₁.immersion)
        (A₀ : ClosedBaseChangeChart f₀)
        (_ : IsRepresentableWith (HoldsViaSome @Smooth) A₀.t)
        (a₀ : (map p₀).obj B₀.u ⟶ A₀.u)
        (b₀ : (map pZ).obj (schemePointObject B₀.t) ⟶ schemePointObject A₀.t)
        (_ : (map f₀).map a₀ ≫ A₀.arrow =
          squareCellComponent p₀ f₀ w₀.left pZ cell₀ B₀.u ≫ (map pZ).map B₀.arrow ≫ b₀)
        (_ : IsPullback B₀.immersion (show B₀.u.base ⟶ A₀.u.base from a₀.base)
          (show B₀.T ⟶ A₀.T from b₀.base) A₀.immersion)
        (A_F : ClosedBaseChangeChart fF)
        (_ : IsRepresentableWith (HoldsViaSome @Smooth) A_F.t)
        (β₁ : schemePointObject A₁.t ⟶ schemePointObject A_F.t)
        (β₀ : schemePointObject A₀.t ⟶ schemePointObject A_F.t),
        (show B₀.T ⟶ B₁.T from gZ.base) ≫ (b₁.base ≫ β₁.base) = b₀.base ≫ β₀.base ∧
        (map pZ).map ((map w₁.left).map gW ≫ B₁.arrow) ≫ b₁ ≫ β₁ =
          (map pZ).map ((coGrothendieckMapIso hψw).hom.app B₀.u) ≫
            (map pZ).map B₀.arrow ≫ b₀ ≫ β₀ := by
  intro idZ sq
  obtain ⟨T, t₀, ht₀, hs₀⟩ := hZ.1.exists_etale_atlas
  obtain ⟨U₀, i₀, j₀, hi₀, hT₀⟩ := exists_scheme_closed_chart w₀.left hw₀ t₀
  obtain ⟨c₀, hc₀, hc₀t⟩ := hT₀.exists_terminal_arrow
  have hcl₀ : AlgebraicGeometry.IsClosedImmersion (show U₀ ⟶ T from c₀.base) := hc₀ ▸ hi₀
  let B₀ : ClosedBaseChangeChart w₀.left :=
    { T := T, t := t₀, u := schemePointObject j₀, arrow := c₀, closed := hcl₀, cartesian := hc₀t }
  have hj₀_et : IsRepresentableWith (HoldsViaSome @Etale) j₀ :=
    isRepresentableWith_fst_of_isTwoCartesian hT₀ ht₀
  have hj₀_surj : IsRepresentableWith (HoldsViaSome @Surjective) j₀ :=
    isRepresentableWith_fst_of_isTwoCartesian hT₀ hs₀
  -- Build B₁ over the same T and t₀ via ψ
  let j₁ : StackInGroupoids.Hom (schemeStack U₀) W₁.X := j₀.vcomp ψ.left
  have hψcart : IsTwoCartesian ψ.left w₀.left w₁.left (𝟙 Z.X.toSchPseudofunctor) := by
    refine isTwoCartesian_of_isFiberwiseEquiv hψEquiv
      (StackInGroupoids.Hom.isFiberwiseEquiv_id Z.X) sq.hom.as ?_
    intro U
    simpa only [Pseudofunctor.StrongTrans.isoApp_hom] using
      (Pseudofunctor.StrongTrans.isoApp sq U).isIso_hom
  have hT₁ : IsTwoCartesian j₁ (schemeStackMap i₀) w₁.left t₀ :=
    isTwoCartesian_of_iso_bottom
      (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) t₀)
      (isTwoCartesian_paste_left hψcart hT₀ rfl rfl)
  obtain ⟨c₁_raw, hc₁_raw_base, hc₁_raw_term⟩ := hT₁.exists_terminal_arrow
  let c₁ : (map w₁.left).obj ((map ψ.left).obj B₀.u) ⟶ schemePointObject t₀ :=
    (coGrothendieckMapIso hψw).hom.app B₀.u ≫ B₀.arrow
  have hc₁_base : (show U₀ ⟶ T from c₁.base) = B₀.immersion := by
    change ((coGrothendieckMapIso hψw).hom.app B₀.u).base ≫ B₀.arrow.base = B₀.immersion
    rw [coGrothendieckMapIso_hom_app, Pseudofunctor.CoGrothendieck.ι_map_base]
    exact Category.id_comp _
  have hcl₁ : AlgebraicGeometry.IsClosedImmersion (show U₀ ⟶ T from c₁.base) :=
    hc₁_base.symm ▸ B₀.closed
  have : Mono (show U₀ ⟶ T from c₁.base) := inferInstance
  have hc₁_term : Nonempty (IsTerminal (CostructuredArrow.mk c₁)) :=
    terminal_arrow_of_base_eq (ν := w₁.left) (a := schemePointObject j₁)
      (d := (map ψ.left).obj B₀.u) (t := schemePointObject t₀) c₁_raw hc₁_raw_term c₁ (Iso.refl _)
      (((hc₁_raw_base.trans hc₀.symm).trans hc₁_base.symm).trans (Category.id_comp _).symm)
  let B₁ : ClosedBaseChangeChart w₁.left :=
    { T := T, t := t₀, u := (map ψ.left).obj B₀.u, arrow := c₁, closed := hcl₁,
      cartesian := hc₁_term }
  let gW : (map ψ.left).obj B₀.u ⟶ B₁.u := 𝟙 ((map ψ.left).obj B₀.u)
  let gZ : (map idZ.left).obj (schemePointObject B₀.t) ⟶ schemePointObject B₁.t :=
    𝟙 (schemePointObject t₀)
  have hgZ_base : (show B₀.T ⟶ B₁.T from gZ.base) = 𝟙 T := rfl
  have hgZ_flat : Flat (show B₀.T ⟶ B₁.T from gZ.base) := hgZ_base.symm ▸ inferInstance
  have hgW_base : (show B₀.u.base ⟶ B₁.u.base from gW.base) = 𝟙 U₀ := rfl
  have sqB : IsPullback B₀.immersion (show B₀.u.base ⟶ B₁.u.base from gW.base)
      (show B₀.T ⟶ B₁.T from gZ.base) B₁.immersion := by
    have : IsIso (show B₀.u.base ⟶ B₁.u.base from gW.base) :=
      hgW_base.symm ▸ CategoryTheory.IsIso.id U₀
    have : IsIso (show B₀.T ⟶ B₁.T from gZ.base) :=
      hgZ_base.symm ▸ CategoryTheory.IsIso.id T
    refine IsPullback.of_vert_isIso ⟨?_⟩
    rw [hgW_base, hgZ_base, Category.comp_id]
    erw [Category.id_comp]
    exact hc₁_base.symm
  have hg_comm : (map w₁.left).map gW ≫ B₁.arrow =
      squareCellComponent ψ.left w₁.left w₀.left idZ.left sq B₀.u ≫
        (map idZ.left).map B₀.arrow ≫ gZ := by
    have hsq_pt : squareCellComponent ψ.left w₁.left w₀.left idZ.left sq B₀.u =
        (coGrothendieckMapIso hψw).hom.app B₀.u := by
      dsimp only [squareCellComponent, totalModificationComponent]
      have hL : (Pseudofunctor.CoGrothendieck.mapCompIso ψ.left w₁.left).inv.app B₀.u = 𝟙 _ := rfl
      have hR : (Pseudofunctor.CoGrothendieck.mapCompIso w₀.left idZ.left).hom.app B₀.u = 𝟙 _ := rfl
      rw [hL, hR]
      erw [Category.id_comp, Category.comp_id]
      rw [coGrothendieckMapIso_hom_app, Functor.mapIso_hom, Iso.app_hom, Cat.Hom.toNatIso_hom,
        Pseudofunctor.StrongTrans.isoApp_hom]
      congr 1
      change (hψw.hom.as.app ⟨op B₀.u.base⟩).toNatTrans.app B₀.u.fiber ≫ 𝟙 _ = _
      exact Category.comp_id _
    have hmap_id : (map idZ.left).map B₀.arrow = B₀.arrow :=
      Pseudofunctor.CoGrothendieck.map_id_map B₀.arrow
    dsimp only [gW, gZ]
    rw [CategoryTheory.Functor.map_id, Category.id_comp, hsq_pt, hmap_id]
    erw [Category.comp_id]
  -- Smooth charts A₁, A₀, A_F over t₀ ≫ pZ
  have hsmoothB : ∀ (t : StackInGroupoids.Hom (schemeStack T) Z.X)
      (m : schemePointObject t₀ ⟶ schemePointObject t),
      m.base = 𝟙 _ → IsRepresentableWith (HoldsViaSome @Smooth) (t.vcomp pZ) := by
    intro t m hm
    obtain ⟨m', hm', -⟩ := StackBigFlatSite.factor_over Z.X.toSchPseudofunctor Z.X.isGroupoid
      (𝟙 (schemePointObject t)) m (𝟙 _) ((congrArg (𝟙 _ ≫ ·) hm).trans (Category.id_comp _))
    obtain ⟨e⟩ := nonempty_iso_of_schemePointObject_arrow t t₀ m' (𝟙 T) hm'
    have ht : IsRepresentableWith (HoldsViaSome @Etale) t := by
      let hid : @Iso ((schemeStack T).toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor)
          Pseudofunctor.StrongTrans.homCategory t₀ ((schemeStackMap (𝟙 T)).vcomp t₀) :=
        (Bicategory.leftUnitor
            (show (schemeStack T).toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from t₀)).symm ≪≫
          @Bicategory.whiskerRightIso SchPseudofunctor _ (schemeStack T).toSchPseudofunctor
            (schemeStack T).toSchPseudofunctor Z.X.toSchPseudofunctor
            (𝟙 (schemeStack T).toSchPseudofunctor) (schemeStackMap (𝟙 T))
            (@eqToIso ((schemeStack T).toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor)
              Pseudofunctor.StrongTrans.homCategory
              (𝟙 (schemeStack T).toSchPseudofunctor) (schemeStackMap (𝟙 T))
              schemeStackMap_id_eq.symm) t₀
      exact isRepresentableWith_of_iso (hid ≪≫ e) ht₀
    exact compositionRepresentableEtaleSmooth t pZ ht hpZ
  obtain ⟨A₁, hA₁, a₁, a₁', b₁, b₁', ha₁a₁', hb₁b₁', hb₁'b₁, ha₁'a₁, hab₁⟩ :=
    exists_closedBaseChangeChart_of_square cell₁ hsq₁ hw₁ (p := schemePointObject t₀)
      B₁.arrow B₁.cartesian hsmoothB
  have ha₁_iso : IsIso (show B₁.u.base ⟶ A₁.u.base from a₁.base) :=
    ⟨a₁'.base, congrArg (fun k => k.base) ha₁a₁', congrArg (fun k => k.base) ha₁'a₁⟩
  have hb₁_iso : IsIso (show B₁.T ⟶ A₁.T from b₁.base) :=
    ⟨b₁'.base, congrArg (fun k => k.base) hb₁b₁', congrArg (fun k => k.base) hb₁'b₁⟩
  have sq₁ : IsPullback B₁.immersion (show B₁.u.base ⟶ A₁.u.base from a₁.base)
      (show B₁.T ⟶ A₁.T from b₁.base) A₁.immersion := by
    refine IsPullback.of_vert_isIso ⟨?_⟩
    have h := congrArg (fun k => k.base) hab₁
    rw [Pseudofunctor.CoGrothendieck.categoryStruct_comp_base,
      Pseudofunctor.CoGrothendieck.categoryStruct_comp_base,
      Pseudofunctor.CoGrothendieck.categoryStruct_comp_base,
      squareCellComponent_base, Category.id_comp] at h
    exact h.symm
  obtain ⟨A₀, hA₀, a₀, a₀', b₀, b₀', ha₀a₀', hb₀b₀', hb₀'b₀, ha₀'a₀, hab₀⟩ :=
    exists_closedBaseChangeChart_of_square cell₀ hsq₀ hw₀ (p := schemePointObject t₀)
      B₀.arrow B₀.cartesian hsmoothB
  have ha₀_iso : IsIso (show B₀.u.base ⟶ A₀.u.base from a₀.base) :=
    ⟨a₀'.base, congrArg (fun k => k.base) ha₀a₀', congrArg (fun k => k.base) ha₀'a₀⟩
  have hb₀_iso : IsIso (show B₀.T ⟶ A₀.T from b₀.base) :=
    ⟨b₀'.base, congrArg (fun k => k.base) hb₀b₀', congrArg (fun k => k.base) hb₀'b₀⟩
  have sq₀ : IsPullback B₀.immersion (show B₀.u.base ⟶ A₀.u.base from a₀.base)
      (show B₀.T ⟶ A₀.T from b₀.base) A₀.immersion := by
    refine IsPullback.of_vert_isIso ⟨?_⟩
    have h := congrArg (fun k => k.base) hab₀
    rw [Pseudofunctor.CoGrothendieck.categoryStruct_comp_base,
      Pseudofunctor.CoGrothendieck.categoryStruct_comp_base,
      Pseudofunctor.CoGrothendieck.categoryStruct_comp_base,
      squareCellComponent_base, Category.id_comp] at h
    exact h.symm
  -- Smooth chart A_F of fF over t₀ ≫ pZ
  obtain ⟨UF, iF, jF, hiF, hTF⟩ := exists_scheme_closed_chart fF hfF (t₀.vcomp pZ)
  obtain ⟨cF, hcF, hcFt⟩ := hTF.exists_terminal_arrow
  have hclF : AlgebraicGeometry.IsClosedImmersion (show UF ⟶ T from cF.base) := hcF ▸ hiF
  let A_F : ClosedBaseChangeChart fF :=
    { T := T, t := t₀.vcomp pZ, u := schemePointObject jF, arrow := cF,
      closed := hclF, cartesian := hcFt }
  have hA_F : IsRepresentableWith (HoldsViaSome @Smooth) A_F.t :=
    compositionRepresentableEtaleSmooth t₀ pZ ht₀ hpZ
  let β₁ : schemePointObject A₁.t ⟶ schemePointObject A_F.t := b₁'
  let β₀ : schemePointObject A₀.t ⟶ schemePointObject A_F.t := b₀'
  have hβ_base : (show B₀.T ⟶ B₁.T from gZ.base) ≫ (b₁.base ≫ β₁.base) = b₀.base ≫ β₀.base := by
    have h1 : b₁.base ≫ β₁.base = 𝟙 T := congrArg (fun k => k.base) hb₁b₁'
    have h0 : b₀.base ≫ β₀.base = 𝟙 T := congrArg (fun k => k.base) hb₀b₀'
    rw [hgZ_base, h1, h0, Category.id_comp]
  have hβ_arrow : (map pZ).map ((map w₁.left).map gW ≫ B₁.arrow) ≫ b₁ ≫ β₁ =
      (map pZ).map ((coGrothendieckMapIso hψw).hom.app B₀.u) ≫
        (map pZ).map B₀.arrow ≫ b₀ ≫ β₀ := by
    change (map pZ).map ((map w₁.left).map (𝟙 ((map ψ.left).obj B₀.u)) ≫
        (coGrothendieckMapIso hψw).hom.app B₀.u ≫ B₀.arrow) ≫ (b₁ ≫ b₁') =
      (map pZ).map ((coGrothendieckMapIso hψw).hom.app B₀.u) ≫ (map pZ).map B₀.arrow ≫ (b₀ ≫ b₀')
    rw [CategoryTheory.Functor.map_id, Category.id_comp, hb₁b₁', hb₀b₀', Functor.map_comp,
      Category.assoc]
  exact ⟨B₀, ht₀, j₀, rfl, hj₀_et, hj₀_surj, B₁, ht₀, j₁, rfl, gW, gZ, hgZ_flat, hg_comm,
    sqB, A₁, hA₁, a₁, b₁, hab₁, sq₁, A₀, hA₀, a₀, b₀, hab₀, sq₀, A_F, hA_F, β₁, β₀,
    hβ_base, hβ_arrow⟩

/-- At the atlas point `y₀ = schemePointObject cB₀` of matched charts `B₀ ⟶ B₁`, the universal
section of `G₁.bundle` at `c ≫ G₁.embed` equals the pullback along `Θ` of the universal section
at `G₀.embed ≫ u₀`, given the chartwise linear-map comparison `hqB_eq`. -/
theorem rankLocus_universal_section_eq_at_chart
    {K : Type u} [Field K]
    {W₁ W₀ Z : StackOver (Spec (CommRingCat.of K))}
    {w₁ : StackOver.Hom W₁ Z} {w₀ : StackOver.Hom W₀ Z}
    {hW₁ : IsSeparatedDMFiniteType W₁} {hW₀ : IsSeparatedDMFiniteType W₀}
    (hZ : IsSeparatedDMFiniteType Z)
    {s : ℕ} {L₁ L₀ F₀ : StackInGroupoids.{u}}
    {N : StackFiniteLocallyFreeModule F₀}
    {p₁ : StackInGroupoids.Hom W₁.X L₁} {j₁ : StackInGroupoids.Hom L₁ F₀}
    {p₀ : StackInGroupoids.Hom W₀.X L₀} {j₀ : StackInGroupoids.Hom L₀ F₀}
    (G₁ : NormalConeEmbeddingInBundle w₁ hW₁ s
      (stackFiniteLocallyFree_pullback p₁ (stackFiniteLocallyFree_pullback j₁ N)))
    (p : StackOver.Hom Z Z) (ψ : StackOver.Hom W₀ W₁)
    {sq : (show W₀.X.toSchPseudofunctor ⟶ W₁.X.toSchPseudofunctor from ψ.left) ≫
        (show W₁.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from w₁.left) ≅
      (show W₀.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from w₀.left) ≫
        (show Z.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from p.left)}
    (α : @Iso (W₀.X.toSchPseudofunctor ⟶ F₀.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (show W₀.X.toSchPseudofunctor ⟶ F₀.toSchPseudofunctor from ψ.left.vcomp (p₁.vcomp j₁))
      (show W₀.X.toSchPseudofunctor ⟶ F₀.toSchPseudofunctor from p₀.vcomp j₀))
    (G₀ : NormalConeEmbeddingInBundle w₀ hW₀ s
      (stackFiniteLocallyFree_pullback p₀ (stackFiniteLocallyFree_pullback j₀ N)))
    (χ₁ : @Iso ((G₁.deformation.zero.toStackOver G₁.deformation.total).X.toSchPseudofunctor ⟶
        W₁.X.toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory
      (G₁.embed.left.vcomp G₁.bundle.proj) G₁.deformation.zeroProjection.left)
    (hcomm₁ : @Iso ((G₁.deformation.zero.toStackOver G₁.deformation.total).X.toSchPseudofunctor ⟶
        Z.X.toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory
      (G₁.deformation.zeroProjection.left.vcomp w₁.left)
      ((G₁.deformation.zero.inclusionOver G₁.deformation.total).left.vcomp
        G₁.deformation.projection.left))
    (χ₀ : @Iso ((G₀.deformation.zero.toStackOver G₀.deformation.total).X.toSchPseudofunctor ⟶
        W₀.X.toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory
      (G₀.embed.left.vcomp G₀.bundle.proj) G₀.deformation.zeroProjection.left)
    (hcomm₀ : @Iso ((G₀.deformation.zero.toStackOver G₀.deformation.total).X.toSchPseudofunctor ⟶
        Z.X.toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory
      (G₀.deformation.zeroProjection.left.vcomp w₀.left)
      ((G₀.deformation.zero.inclusionOver G₀.deformation.total).left.vcomp
        G₀.deformation.projection.left))
    (m : StackOver.Hom G₀.deformation.total G₁.deformation.total)
    (hmpar : m.left.vcomp G₁.deformation.parameter = G₀.deformation.parameter)
    (μ : @Iso (G₀.deformation.total.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (m.left.vcomp G₁.deformation.projection.left)
      (G₀.deformation.projection.left.vcomp p.left))
    (c : StackOver.Hom (G₀.deformation.zero.toStackOver G₀.deformation.total)
      (G₁.deformation.zero.toStackOver G₁.deformation.total))
    (η : @Iso ((G₀.deformation.zero.toStackOver G₀.deformation.total).X.toSchPseudofunctor ⟶
        G₁.deformation.total.X.toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory
      (c.left.vcomp (G₁.deformation.zero.inclusionOver G₁.deformation.total).left)
      ((G₀.deformation.zero.inclusionOver G₀.deformation.total).left.vcomp m.left))
    (κ : @Iso ((G₀.deformation.zero.toStackOver G₀.deformation.total).X.toSchPseudofunctor ⟶
        W₁.X.toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory
      (c.left.vcomp G₁.deformation.zeroProjection.left)
      (G₀.deformation.zeroProjection.left.vcomp ψ.left))
    (hκ_eq : ∀ y : (G₀.deformation.zero.toStackOver G₀.deformation.total).X.toSchPseudofunctor.CoGrothendieck,
      (map w₁.left).map ((coGrothendieckMapIso κ).hom.app y) ≫
        squareCellComponent ψ.left w₁.left w₀.left p.left sq
          ((map G₀.deformation.zeroProjection.left).obj y) ≫
        (map p.left).map ((coGrothendieckMapIso hcomm₀).hom.app y) =
      (coGrothendieckMapIso hcomm₁).hom.app ((map c.left).obj y) ≫
        (map G₁.deformation.projection.left).map ((coGrothendieckMapIso η).hom.app y) ≫
        (coGrothendieckMapIso μ).hom.app
          ((map (G₀.deformation.zero.inclusionOver G₀.deformation.total).left).obj y))
    (u₀ : StackInGroupoids.Hom G₀.bundle.total G₁.bundle.total)
    (hsec_u₀ : ∀ y : G₀.bundle.total.toSchPseudofunctor.CoGrothendieck,
      ∃ h : (map G₁.bundle.proj).obj ((map u₀).obj y) =
          (map ψ.left).obj ((map G₀.bundle.proj).obj y),
        G₁.bundle.universal.1 (op ((map u₀).obj y)) =
          ((stackFiniteLocallyFree_pullback p₁ (stackFiniteLocallyFree_pullback j₁ N)).carrier.val.presheaf ⋙
              CategoryTheory.forget AddCommGrpCat).map (eqToHom h).op
            ((stackFiniteLocallyFree_iterPullback_presheafIso p₁ j₁ p₀ j₀ ψ.left α N).hom.app
              (op ((map G₀.bundle.proj).obj y)) (G₀.bundle.universal.1 (op y))))
    (B₁ : ClosedBaseChangeChart w₁.left) (jB₁ : StackInGroupoids.Hom (schemeStack B₁.u.base) W₁.X)
    (hjB₁ : (jB₁.app ⟨op B₁.u.base⟩).toFunctor.obj ⟨⟨𝟙 B₁.u.base⟩⟩ = B₁.u.fiber)
    (B₀ : ClosedBaseChangeChart w₀.left) (jB₀ : StackInGroupoids.Hom (schemeStack B₀.u.base) W₀.X)
    (hjB₀ : (jB₀.app ⟨op B₀.u.base⟩).toFunctor.obj ⟨⟨𝟙 B₀.u.base⟩⟩ = B₀.u.fiber)
    (gW : (map ψ.left).obj B₀.u ⟶ B₁.u)
    (gZ : (map p.left).obj (schemePointObject B₀.t) ⟶ schemePointObject B₁.t)
    [Flat (show B₀.T ⟶ B₁.T from gZ.base)]
    (hg_comm : (map w₁.left).map gW ≫ B₁.arrow =
      squareCellComponent ψ.left w₁.left w₀.left p.left sq B₀.u ≫
        (map p.left).map B₀.arrow ≫ gZ)
    (sqB : IsPullback B₀.immersion (show B₀.u.base ⟶ B₁.u.base from gW.base)
      (show B₀.T ⟶ B₁.T from gZ.base) B₁.immersion)
    (qB₁ : (N.pullback ((map j₁).obj ((map p₁).obj B₁.u))).dual.obj ⟶ B₁.immersion.conormal.obj)
    (qB₀ : (N.pullback ((map j₀).obj ((map p₀).obj B₀.u))).dual.obj ⟶ B₀.immersion.conormal.obj)
    (hqB_eq :
      let g_N : (map j₀).obj ((map p₀).obj B₀.u) ⟶ (map j₁).obj ((map p₁).obj B₁.u) :=
        (iterPullbackMapIso p₁ j₁ p₀ j₀ ψ.left α).inv.app B₀.u ≫
          (map j₁).map ((map p₁).map gW)
      have hg_N_base : g_N.base = gW.base := by
        change ((iterPullbackMapIso p₁ j₁ p₀ j₀ ψ.left α).inv.app B₀.u).base ≫ gW.base = gW.base
        rw [iterPullbackMapIso_inv_app_base]
        exact Category.id_comp _
      have sqB' : IsPullback B₀.immersion g_N.base (show B₀.T ⟶ B₁.T from gZ.base) B₁.immersion :=
        hg_N_base.symm ▸ sqB
      (dualPullbackIsoOfIso g_N.base
          (N.pullback ((map j₁).obj ((map p₁).obj B₁.u)))
          (N.pullback ((map j₀).obj ((map p₀).obj B₀.u)))
          (stackFiniteLocallyFree_trans N g_N)).inv ≫
        (Scheme.Modules.pullback g_N.base).map qB₁ ≫
        conormalCartesianMap sqB' = qB₀)
    -- Chart clause outputs for G₁ at B₁
    (chartComp₁ : @Iso ((schemeStack B₁.u.base).toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory ((schemeStackMap B₁.immersion).vcomp B₁.t)
      (jB₁.vcomp w₁.left))
    (sG₁ : (Over.mk B₁.immersion.normalConeToBase).left ⟶
      (Scheme.IdealSheafData.deformationSpace B₁.immersion.ker).left)
    (dB₁ : StackInGroupoids.Hom
      (schemeStack (Scheme.IdealSheafData.deformationSpace B₁.immersion.ker).left)
      G₁.deformation.total.X)
    (cB₁ : StackInGroupoids.Hom (schemeStack (Over.mk B₁.immersion.normalConeToBase).left)
      (G₁.deformation.zero.toStackOver G₁.deformation.total).X)
    (hsG₁ : IsCanonicalDeformationSpecialFibre B₁.immersion sG₁)
    (hsg₁ : sG₁ ≫ ((Scheme.IdealSheafData.deformationSpace B₁.immersion.ker).hom ≫
        (𝔸(PUnit.{u + 1}; B₁.T) ↘ B₁.T)) =
      (Over.mk B₁.immersion.normalConeToBase).hom ≫ B₁.immersion)
    (hdB₁_par : dB₁.vcomp G₁.deformation.parameter =
      schemeStackMap ((Scheme.IdealSheafData.deformationSpace B₁.immersion.ker).hom ≫
        AffineSpace.map PUnit.{u + 1}
          (show B₁.T ⟶ Spec (CommRingCat.of K) from
            Z.str ((B₁.t.app ⟨op B₁.T⟩).toFunctor.obj ⟨⟨𝟙 B₁.T⟩⟩))))
    (m_G₁ : (map G₁.bundle.proj).obj
      (⟨(Over.mk B₁.immersion.normalConeToBase).left,
        ((cB₁.vcomp G₁.embed.left).app ⟨op (Over.mk B₁.immersion.normalConeToBase).left⟩).toFunctor.obj
          ⟨⟨𝟙 (Over.mk B₁.immersion.normalConeToBase).left⟩⟩⟩ :
        Pseudofunctor.CoGrothendieck G₁.bundle.total.toSchPseudofunctor) ⟶ B₁.u)
    (hm_G₁ : m_G₁.base = (Over.mk B₁.immersion.normalConeToBase).hom)
    (hmap_G₁ : (Over.isoMk (Iso.refl (Over.mk B₁.immersion.normalConeToBase).left)
        ((Category.id_comp m_G₁.base).trans hm_G₁) :
        Over.mk B₁.immersion.normalConeToBase ≅ Over.mk m_G₁.base).hom ≫
      bundleChartMorphism G₁.bundle m_G₁ =
      normalConeToTotalSpace B₁.immersion
        ((stackFiniteLocallyFree_pullback p₁ (stackFiniteLocallyFree_pullback j₁ N)).pullback B₁.u)
        qB₁)
    (hcompat_G₁ : ChartClauseCompatible χ₁ hcomm₁ B₁ jB₁ hjB₁ sG₁ dB₁ cB₁ hsg₁ chartComp₁ m_G₁ hm_G₁)
    -- Chart clause outputs for G₀ at B₀
    (chartComp₀ : @Iso ((schemeStack B₀.u.base).toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory ((schemeStackMap B₀.immersion).vcomp B₀.t)
      (jB₀.vcomp w₀.left))
    (sG₀ : (Over.mk B₀.immersion.normalConeToBase).left ⟶
      (Scheme.IdealSheafData.deformationSpace B₀.immersion.ker).left)
    (dB₀ : StackInGroupoids.Hom
      (schemeStack (Scheme.IdealSheafData.deformationSpace B₀.immersion.ker).left)
      G₀.deformation.total.X)
    (cB₀ : StackInGroupoids.Hom (schemeStack (Over.mk B₀.immersion.normalConeToBase).left)
      (G₀.deformation.zero.toStackOver G₀.deformation.total).X)
    (hsG₀ : IsCanonicalDeformationSpecialFibre B₀.immersion sG₀)
    (hsg₀ : sG₀ ≫ ((Scheme.IdealSheafData.deformationSpace B₀.immersion.ker).hom ≫
        (𝔸(PUnit.{u + 1}; B₀.T) ↘ B₀.T)) =
      (Over.mk B₀.immersion.normalConeToBase).hom ≫ B₀.immersion)
    (hdB₀_par : dB₀.vcomp G₀.deformation.parameter =
      schemeStackMap ((Scheme.IdealSheafData.deformationSpace B₀.immersion.ker).hom ≫
        AffineSpace.map PUnit.{u + 1}
          (show B₀.T ⟶ Spec (CommRingCat.of K) from
            Z.str ((B₀.t.app ⟨op B₀.T⟩).toFunctor.obj ⟨⟨𝟙 B₀.T⟩⟩))))
    (m_G₀ : (map G₀.bundle.proj).obj
      (⟨(Over.mk B₀.immersion.normalConeToBase).left,
        ((cB₀.vcomp G₀.embed.left).app ⟨op (Over.mk B₀.immersion.normalConeToBase).left⟩).toFunctor.obj
          ⟨⟨𝟙 (Over.mk B₀.immersion.normalConeToBase).left⟩⟩⟩ :
        Pseudofunctor.CoGrothendieck G₀.bundle.total.toSchPseudofunctor) ⟶ B₀.u)
    (hm_G₀ : m_G₀.base = (Over.mk B₀.immersion.normalConeToBase).hom)
    (hmap_G₀ : (Over.isoMk (Iso.refl (Over.mk B₀.immersion.normalConeToBase).left)
        ((Category.id_comp m_G₀.base).trans hm_G₀) :
        Over.mk B₀.immersion.normalConeToBase ≅ Over.mk m_G₀.base).hom ≫
      bundleChartMorphism G₀.bundle m_G₀ =
      normalConeToTotalSpace B₀.immersion
        ((stackFiniteLocallyFree_pullback p₀ (stackFiniteLocallyFree_pullback j₀ N)).pullback B₀.u)
        qB₀)
    (hcompat_G₀ : ChartClauseCompatible χ₀ hcomm₀ B₀ jB₀ hjB₀ sG₀ dB₀ cB₀ hsg₀ chartComp₀ m_G₀ hm_G₀)
    (Θ : @Iso ((G₀.deformation.zero.toStackOver G₀.deformation.total).X.toSchPseudofunctor ⟶
        W₁.X.toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory
      ((c.left.vcomp G₁.embed.left).vcomp G₁.bundle.proj)
      ((G₀.embed.left.vcomp u₀).vcomp G₁.bundle.proj))
    (hΘ_app : ∀ (y : (G₀.deformation.zero.toStackOver G₀.deformation.total).X.toSchPseudofunctor.CoGrothendieck)
      (h : (map G₁.bundle.proj).obj ((map u₀).obj ((map G₀.embed.left).obj y)) =
        (map ψ.left).obj ((map G₀.bundle.proj).obj ((map G₀.embed.left).obj y))),
      (coGrothendieckMapIso Θ).hom.app y ≫ eqToHom h =
        (coGrothendieckMapIso χ₁).hom.app ((map c.left).obj y) ≫
          (coGrothendieckMapIso κ).hom.app y ≫
          (map ψ.left).map ((coGrothendieckMapIso χ₀).inv.app y)) :
    let y₀ := schemePointObject cB₀
    G₁.bundle.universal.1 (op ((map (c.left.vcomp G₁.embed.left)).obj y₀)) =
      ((stackFiniteLocallyFree_pullback p₁ (stackFiniteLocallyFree_pullback j₁ N)).carrier.val.presheaf ⋙
          CategoryTheory.forget AddCommGrpCat).map
        ((coGrothendieckMapIso Θ).hom.app y₀).op
        (G₁.bundle.universal.1 (op ((map (G₀.embed.left.vcomp u₀)).obj y₀))) := by
  intro y₀
  obtain ⟨σ₁, θ₁, δ₁, cTerm₁, -, -, hδ₁, hcTerm₁, hG₁_eq⟩ :=
    chartClauseCompatible_exists_arrows χ₁ hcomm₁ B₁ jB₁ hjB₁ sG₁ dB₁ cB₁ hsg₁ chartComp₁
      m_G₁ hm_G₁ hcompat_G₁
  obtain ⟨σ₀, θ₀, δ₀, cTerm₀, -, -, hδ₀, hcTerm₀, hG₀_eq⟩ :=
    chartClauseCompatible_exists_arrows χ₀ hcomm₀ B₀ jB₀ hjB₀ sG₀ dB₀ cB₀ hsg₀ chartComp₀
      m_G₀ hm_G₀ hcompat_G₀
  obtain ⟨φ_D, m_D, hφ_D, hm_D_base, hm_D_eq⟩ :=
    exists_arrow_deformation_baseChange G₁.deformation G₀.deformation hZ p m hmpar μ B₀ B₁ gZ sqB
      dB₀ hdB₀_par dB₁ hdB₁_par σ₀ σ₁ cTerm₀ hcTerm₀ cTerm₁ hcTerm₁
  obtain ⟨φ_C, m_C, hφ_C_base, hφ_C_s, hm_C_base, hm_C_eq⟩ :=
    exists_arrow_normalCone_baseChange G₁.deformation.zero.isClosedImmersion η B₀ B₁ sqB
      sG₀ hsG₀ sG₁ hsG₁ φ_D hφ_D dB₀ dB₁ m_D hm_D_base cB₀ cB₁ θ₀ θ₁ δ₀ hδ₀ δ₁ hδ₁
  obtain ⟨h_u₀, hsec_y₀⟩ := hsec_u₀ ((map G₀.embed.left).obj y₀)
  let r_a : (map G₁.bundle.proj).obj ((map (c.left.vcomp G₁.embed.left)).obj y₀) ⟶ B₁.u :=
    (map G₁.bundle.proj).map ((map G₁.embed.left).map m_C) ≫ m_G₁
  let r_b : (map G₁.bundle.proj).obj ((map (c.left.vcomp G₁.embed.left)).obj y₀) ⟶ B₁.u :=
    (coGrothendieckMapIso Θ).hom.app y₀ ≫ eqToHom h_u₀ ≫ (map ψ.left).map m_G₀ ≫ gW
  have hr_eq : r_a = r_b := by
    apply eq_of_map_comp_chartArrow_eq B₁
    have hcomp_map : ∀ {A' B' C' : StackInGroupoids.{u}}
        (f1 : StackInGroupoids.Hom A' B') (f2 : StackInGroupoids.Hom B' C')
        {x₁ x₂ : Pseudofunctor.CoGrothendieck A'.toSchPseudofunctor} (k : x₁ ⟶ x₂),
        (map (f1.vcomp f2)).map k = (map f2).map ((map f1).map k) := by
      intro A' B' C' f1 f2 x₁ x₂ k
      have aux : ∀ {F G : Pseudofunctor.CoGrothendieck A'.toSchPseudofunctor ⥤
          Pseudofunctor.CoGrothendieck C'.toSchPseudofunctor}
          (h : F = G), HEq (F.map k) (G.map k) := fun h => by subst h; rfl
      exact eq_of_heq (aux (Pseudofunctor.CoGrothendieck.map_comp_eq f1 f2))
    have hLHS : (map w₁.left).map r_a ≫ B₁.arrow =
        (map w₁.left).map ((coGrothendieckMapIso χ₁).hom.app ((map c.left).obj y₀)) ≫
        (coGrothendieckMapIso hcomm₁).hom.app ((map c.left).obj y₀) ≫
        (map G₁.deformation.projection.left).map ((coGrothendieckMapIso η).hom.app y₀) ≫
        (coGrothendieckMapIso μ).hom.app
          ((map (G₀.deformation.zero.inclusionOver G₀.deformation.total).left).obj y₀) ≫
        (map p.left).map ((map G₀.deformation.projection.left).map δ₀ ≫ cTerm₀) ≫ gZ := by
      dsimp only [r_a]
      rw [Functor.map_comp, Category.assoc, hG₁_eq]
      have hχ_nat : (map G₁.bundle.proj).map ((map G₁.embed.left).map m_C) ≫
          (coGrothendieckMapIso χ₁).hom.app (schemePointObject cB₁) =
          (coGrothendieckMapIso χ₁).hom.app ((map c.left).obj y₀) ≫
            (map G₁.deformation.zeroProjection.left).map m_C := by
        rw [← hcomp_map G₁.embed.left G₁.bundle.proj m_C]
        exact (coGrothendieckMapIso χ₁).hom.naturality m_C
      rw [← Category.assoc ((map w₁.left).map ((map G₁.bundle.proj).map ((map G₁.embed.left).map m_C))),
        ← Functor.map_comp, hχ_nat, Functor.map_comp, Category.assoc]
      congr 1
      have hhcomm_nat : (map w₁.left).map ((map G₁.deformation.zeroProjection.left).map m_C) ≫
          (coGrothendieckMapIso hcomm₁).hom.app (schemePointObject cB₁) =
          (coGrothendieckMapIso hcomm₁).hom.app ((map c.left).obj y₀) ≫
            (map G₁.deformation.projection.left).map
              ((map (G₁.deformation.zero.inclusionOver G₁.deformation.total).left).map m_C) := by
        rw [← hcomp_map G₁.deformation.zeroProjection.left w₁.left m_C,
          ← hcomp_map (G₁.deformation.zero.inclusionOver G₁.deformation.total).left
            G₁.deformation.projection.left m_C]
        exact (coGrothendieckMapIso hcomm₁).hom.naturality m_C
      rw [← Category.assoc ((map w₁.left).map ((map G₁.deformation.zeroProjection.left).map m_C)),
        hhcomm_nat, Category.assoc]
      congr 1
      rw [← Category.assoc ((map G₁.deformation.projection.left).map
            ((map (G₁.deformation.zero.inclusionOver G₁.deformation.total).left).map m_C)),
        ← Functor.map_comp]
      erw [hm_C_eq]
      simp only [Functor.map_comp, Category.assoc]
      congr 1
      rw [hm_D_eq]
      have hμ_nat : (map G₁.deformation.projection.left).map ((map m.left).map δ₀) ≫
          (coGrothendieckMapIso μ).hom.app (schemePointObject dB₀) =
          (coGrothendieckMapIso μ).hom.app
            ((map (G₀.deformation.zero.inclusionOver G₀.deformation.total).left).obj y₀) ≫
            (map p.left).map ((map G₀.deformation.projection.left).map δ₀) := by
        rw [← hcomp_map m.left G₁.deformation.projection.left δ₀,
          ← hcomp_map G₀.deformation.projection.left p.left δ₀]
        exact (coGrothendieckMapIso μ).hom.naturality δ₀
      rw [← Category.assoc ((map G₁.deformation.projection.left).map ((map m.left).map δ₀)),
        hμ_nat, Category.assoc, ← Category.assoc ((map p.left).map _), ← Functor.map_comp]
    have hRHS : (map w₁.left).map r_b ≫ B₁.arrow =
        (map w₁.left).map ((coGrothendieckMapIso χ₁).hom.app ((map c.left).obj y₀)) ≫
        (coGrothendieckMapIso hcomm₁).hom.app ((map c.left).obj y₀) ≫
        (map G₁.deformation.projection.left).map ((coGrothendieckMapIso η).hom.app y₀) ≫
        (coGrothendieckMapIso μ).hom.app
          ((map (G₀.deformation.zero.inclusionOver G₀.deformation.total).left).obj y₀) ≫
        (map p.left).map ((map G₀.deformation.projection.left).map δ₀ ≫ cTerm₀) ≫ gZ := by
      dsimp only [r_b]
      rw [← Category.assoc ((coGrothendieckMapIso Θ).hom.app y₀), hΘ_app y₀ h_u₀]
      simp only [Functor.map_comp, Category.assoc]
      congr 1
      rw [hg_comm]
      have hsq_nat := squareCellComponent_naturality ψ.left w₁.left w₀.left p.left sq
        ((coGrothendieckMapIso χ₀).inv.app y₀ ≫ m_G₀)
      rw [Functor.map_comp, Functor.map_comp] at hsq_nat
      rw [← Category.assoc ((map w₁.left).map ((map ψ.left).map ((coGrothendieckMapIso χ₀).inv.app y₀))),
        ← Category.assoc ((map w₁.left).map ((map ψ.left).map ((coGrothendieckMapIso χ₀).inv.app y₀)) ≫ _),
        Category.assoc ((map w₁.left).map ((map ψ.left).map ((coGrothendieckMapIso χ₀).inv.app y₀)))
          ((map w₁.left).map ((map ψ.left).map m_G₀)),
        ← Category.assoc ((map w₁.left).map ((map ψ.left).map ((coGrothendieckMapIso χ₀).inv.app y₀))),
        hsq_nat, Category.assoc]
      rw [← Category.assoc ((map p.left).map _), ← Functor.map_comp,
        Functor.map_comp (map w₀.left), Category.assoc, hG₀_eq,
        ← Category.assoc ((map w₀.left).map ((coGrothendieckMapIso χ₀).inv.app y₀)),
        ← Functor.map_comp, (coGrothendieckMapIso χ₀).inv_hom_id_app y₀,
        CategoryTheory.Functor.map_id, Category.id_comp, Functor.map_comp, Category.assoc]
      rw [← Category.assoc ((map w₁.left).map ((coGrothendieckMapIso κ).hom.app y₀)),
        ← Category.assoc ((map w₁.left).map ((coGrothendieckMapIso κ).hom.app y₀) ≫ _),
        Category.assoc ((map w₁.left).map ((coGrothendieckMapIso κ).hom.app y₀)),
        hκ_eq y₀]
      simp only [Functor.map_comp, Category.assoc]
    exact hLHS.trans hRHS.symm
  -- Compare universal sections at y₀ via bundleChartSection_normalCone_base_change
  let E₁ := stackFiniteLocallyFree_pullback p₁ (stackFiniteLocallyFree_pullback j₁ N)
  let E₀ := stackFiniteLocallyFree_pullback p₀ (stackFiniteLocallyFree_pullback j₀ N)
  let FE₁ := E₁.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat
  let FN := N.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat
  let α_comp := iterPullbackMapIso p₁ j₁ p₀ j₀ ψ.left α
  have hG₁_sec : G₁.bundle.universal.1 (op ((map G₁.embed.left).obj (schemePointObject cB₁))) =
      bundleChartSection E₁ m_G₁
        ((Over.isoMk (Iso.refl (Over.mk B₁.immersion.normalConeToBase).left)
            ((Category.id_comp m_G₁.base).trans hm_G₁) :
          Over.mk B₁.immersion.normalConeToBase ≅ Over.mk m_G₁.base).inv ≫
        normalConeToTotalSpace B₁.immersion (E₁.pullback B₁.u) qB₁) := by
    refine (bundleChartMorphism_eq_iff G₁.bundle m_G₁ _).1 ?_
    exact (Iso.eq_inv_comp _).2 hmap_G₁
  have hLHS_sec : G₁.bundle.universal.1 (op ((map (c.left.vcomp G₁.embed.left)).obj y₀)) =
      bundleChartSection N ((map j₁).map ((map p₁).map r_a))
        ((Over.homMk φ_C (by
            change φ_C ≫ B₁.immersion.normalConeToBase = m_C.base ≫ m_G₁.base
            rw [hm_C_base, hm_G₁]; rfl) :
          Over.mk ((map j₁).map ((map p₁).map r_a)).base ⟶ Over.mk B₁.immersion.normalConeToBase) ≫
          normalConeToTotalSpace B₁.immersion (N.pullback ((map j₁).obj ((map p₁).obj B₁.u))) qB₁) := by
    have h1 := G₁.bundle.universal.2 ((map G₁.embed.left).map m_C).op
    change G₁.bundle.universal.1 (op ((map G₁.embed.left).obj ((map c.left).obj y₀))) = _
    rw [← h1, hG₁_sec]
    change FE₁.map ((map G₁.bundle.proj).map ((map G₁.embed.left).map m_C)).op
        (bundleChartSection E₁ m_G₁ _) = _
    rw [map_bundleChartSection E₁ ((map G₁.bundle.proj).map ((map G₁.embed.left).map m_C)) m_G₁ _,
      bundleChartSection_pullback_eq p₁ (stackFiniteLocallyFree_pullback j₁ N) r_a _,
      bundleChartSection_pullback_eq j₁ N ((map p₁).map r_a) _]
    congr 1
    rw [← Category.assoc]
    congr 1
    apply Over.OverMorphism.ext
    change m_C.base ≫ 𝟙 _ = φ_C
    rw [Category.comp_id, hm_C_base]
  have hG₀_sec : G₀.bundle.universal.1 (op ((map G₀.embed.left).obj y₀)) =
      bundleChartSection E₀ m_G₀
        ((Over.isoMk (Iso.refl (Over.mk B₀.immersion.normalConeToBase).left)
            ((Category.id_comp m_G₀.base).trans hm_G₀) :
          Over.mk B₀.immersion.normalConeToBase ≅ Over.mk m_G₀.base).inv ≫
        normalConeToTotalSpace B₀.immersion (E₀.pullback B₀.u) qB₀) := by
    refine (bundleChartMorphism_eq_iff G₀.bundle m_G₀ _).1 ?_
    exact (Iso.eq_inv_comp _).2 hmap_G₀
  let f_N : (map j₁).obj ((map p₁).obj ((map G₁.bundle.proj).obj ((map (c.left.vcomp G₁.embed.left)).obj y₀))) ⟶
      (map j₀).obj ((map p₀).obj B₀.u) :=
    (map j₁).map ((map p₁).map ((coGrothendieckMapIso Θ).hom.app y₀ ≫ eqToHom h_u₀)) ≫
      α_comp.hom.app ((map G₀.bundle.proj).obj ((map G₀.embed.left).obj y₀)) ≫
      (map j₀).map ((map p₀).map m_G₀)
  let g_N : (map j₀).obj ((map p₀).obj B₀.u) ⟶ (map j₁).obj ((map p₁).obj B₁.u) :=
    α_comp.inv.app B₀.u ≫ (map j₁).map ((map p₁).map gW)
  have heq_base : ∀ {S : StackInGroupoids.{u}}
      {x₁ x₂ : Pseudofunctor.CoGrothendieck S.toSchPseudofunctor}
      (h : x₁ = x₂) (hb : x₁.base = x₂.base), (eqToHom h).base = eqToHom hb := by
    intro S x₁ x₂ h hb; subst h; rfl
  have hΘu₀_base : ((coGrothendieckMapIso Θ).hom.app y₀ ≫ eqToHom h_u₀).base = 𝟙 y₀.base := by
    rw [Pseudofunctor.CoGrothendieck.categoryStruct_comp_base, coGrothendieckMapIso_hom_app,
      Pseudofunctor.CoGrothendieck.ι_map_base, heq_base h_u₀ rfl, eqToHom_refl]
    exact Category.id_comp _
  have hf_N_base : f_N.base = B₀.immersion.normalConeToBase := by
    have h2 : (α_comp.hom.app ((map G₀.bundle.proj).obj ((map G₀.embed.left).obj y₀))).base =
        𝟙 y₀.base :=
      iterPullbackMapIso_hom_app_base p₁ j₁ p₀ j₀ ψ.left α _
    change ((coGrothendieckMapIso Θ).hom.app y₀ ≫ eqToHom h_u₀).base ≫
      (α_comp.hom.app ((map G₀.bundle.proj).obj ((map G₀.embed.left).obj y₀))).base ≫
      m_G₀.base = B₀.immersion.normalConeToBase
    rw [hΘu₀_base, h2, hm_G₀]
    erw [Category.id_comp, Category.id_comp]
    rfl
  have hg_N_base : g_N.base = gW.base := by
    change (α_comp.inv.app B₀.u).base ≫ gW.base = gW.base
    rw [iterPullbackMapIso_inv_app_base p₁ j₁ p₀ j₀ ψ.left α B₀.u]
    exact Category.id_comp _
  have hfg_eq : f_N ≫ g_N = (map j₁).map ((map p₁).map r_a) := by
    rw [hr_eq]
    dsimp only [f_N, g_N, r_b]
    simp only [Category.assoc]
    have hnat : α_comp.hom.app ((map G₀.bundle.proj).obj ((map G₀.embed.left).obj y₀)) ≫
        (map j₀).map ((map p₀).map m_G₀) =
        (map j₁).map ((map p₁).map ((map ψ.left).map m_G₀)) ≫ α_comp.hom.app B₀.u :=
      (α_comp.hom.naturality m_G₀).symm
    rw [← Category.assoc (α_comp.hom.app _), hnat, Category.assoc,
      ← Category.assoc (α_comp.hom.app B₀.u), α_comp.hom_inv_id_app B₀.u]
    erw [Category.id_comp]
    simp only [Functor.map_comp, Category.assoc]
  have hRHS_sec : FE₁.map ((coGrothendieckMapIso Θ).hom.app y₀).op
        (G₁.bundle.universal.1 (op ((map (G₀.embed.left.vcomp u₀)).obj y₀))) =
      bundleChartSection N f_N
        ((Over.homMk (𝟙 (Over.mk B₀.immersion.normalConeToBase).left)
            ((Category.id_comp _).trans hf_N_base.symm) :
          Over.mk f_N.base ⟶ Over.mk B₀.immersion.normalConeToBase) ≫
          normalConeToTotalSpace B₀.immersion (N.pullback ((map j₀).obj ((map p₀).obj B₀.u))) qB₀) := by
    change FE₁.map ((coGrothendieckMapIso Θ).hom.app y₀).op
        (G₁.bundle.universal.1 (op ((map u₀).obj ((map G₀.embed.left).obj y₀)))) = _
    rw [hsec_y₀, hG₀_sec,
      bundleChartSection_pullback_eq p₀ (stackFiniteLocallyFree_pullback j₀ N) m_G₀ _,
      bundleChartSection_pullback_eq j₀ N ((map p₀).map m_G₀) _,
      stackFiniteLocallyFree_iterPullback_presheafIso_hom_app]
    let k1 : (map j₁).obj ((map p₁).obj ((map G₁.bundle.proj).obj ((map (c.left.vcomp G₁.embed.left)).obj y₀))) ⟶
        (map j₁).obj ((map p₁).obj ((map G₁.bundle.proj).obj ((map u₀).obj ((map G₀.embed.left).obj y₀)))) :=
      (map j₁).map ((map p₁).map ((coGrothendieckMapIso Θ).hom.app y₀))
    let k2 : (map j₁).obj ((map p₁).obj ((map G₁.bundle.proj).obj ((map u₀).obj ((map G₀.embed.left).obj y₀)))) ⟶
        (map j₁).obj ((map p₁).obj ((map ψ.left).obj ((map G₀.bundle.proj).obj ((map G₀.embed.left).obj y₀)))) :=
      (map j₁).map ((map p₁).map (eqToHom h_u₀))
    let k3 : (map j₁).obj ((map p₁).obj ((map ψ.left).obj ((map G₀.bundle.proj).obj ((map G₀.embed.left).obj y₀)))) ⟶
        (map j₀).obj ((map p₀).obj ((map G₀.bundle.proj).obj ((map G₀.embed.left).obj y₀))) :=
      α_comp.hom.app ((map G₀.bundle.proj).obj ((map G₀.embed.left).obj y₀))
    change FN.map k1.op (FN.map k2.op (FN.map k3.op
      (bundleChartSection N ((map j₀).map ((map p₀).map m_G₀)) _))) = _
    have hc1 : ∀ {x₁ x₂ x₃ : F₀.toSchPseudofunctor.CoGrothendieck} (a₁' : x₁ ⟶ x₂) (a₂' : x₂ ⟶ x₃)
        (t : FN.obj (op x₃)), FN.map a₁'.op (FN.map a₂'.op t) = FN.map (a₁' ≫ a₂').op t := by
      intro x₁ x₂ x₃ a₁' a₂' t; rw [op_comp, Functor.map_comp]; rfl
    have hk : k1 ≫ k2 ≫ k3 =
        (map j₁).map ((map p₁).map ((coGrothendieckMapIso Θ).hom.app y₀ ≫ eqToHom h_u₀)) ≫ k3 := by
      dsimp only [k1, k2]
      rw [← Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
    rw [hc1 k2 k3, hc1 k1 (k2 ≫ k3), hk]
    refine (map_bundleChartSection N
      ((map j₁).map ((map p₁).map ((coGrothendieckMapIso Θ).hom.app y₀ ≫ eqToHom h_u₀)) ≫ k3)
      ((map j₀).map ((map p₀).map m_G₀)) _).trans ?_
    have htr : ∀ (a' : (map j₁).obj ((map p₁).obj ((map G₁.bundle.proj).obj
            ((map (c.left.vcomp G₁.embed.left)).obj y₀))) ⟶ (map j₀).obj ((map p₀).obj B₀.u))
        (ha' : a' = f_N)
        (φ₁ : Over.mk a'.base ⟶ (MorphismProperty.Over.forget _ _ B₀.u.base).obj
          ((totalSpaceScheme B₀.u.base).obj (N.pullback ((map j₀).obj ((map p₀).obj B₀.u)))))
        (φ₂ : Over.mk f_N.base ⟶ (MorphismProperty.Over.forget _ _ B₀.u.base).obj
          ((totalSpaceScheme B₀.u.base).obj (N.pullback ((map j₀).obj ((map p₀).obj B₀.u))))),
        φ₁.left = φ₂.left → bundleChartSection N a' φ₁ = bundleChartSection N f_N φ₂ := by
      intro a' ha' φ₁ φ₂ hφ; subst ha'; congr 1; exact Over.OverMorphism.ext hφ
    refine htr _ (Category.assoc _ _ _) _ _ ?_
    have h2 : k3.base = 𝟙 y₀.base :=
      iterPullbackMapIso_hom_app_base p₁ j₁ p₀ j₀ ψ.left α _
    change (((coGrothendieckMapIso Θ).hom.app y₀ ≫ eqToHom h_u₀).base ≫ k3.base) ≫
      𝟙 y₀.base ≫ (normalConeToTotalSpace B₀.immersion
        (N.pullback ((map j₀).obj ((map p₀).obj B₀.u))) qB₀).left =
      𝟙 y₀.base ≫ (normalConeToTotalSpace B₀.immersion
        (N.pullback ((map j₀).obj ((map p₀).obj B₀.u))) qB₀).left
    rw [hΘu₀_base, h2]
    erw [Category.id_comp, Category.id_comp]
  have sqB' : IsPullback B₀.immersion g_N.base (show B₀.T ⟶ B₁.T from gZ.base) B₁.immersion :=
    hg_N_base.symm ▸ sqB
  rw [hLHS_sec, hRHS_sec, ← hqB_eq]
  have hsp : IsPullback sG₁ (B₁.immersion.normalConeToBase ≫ B₁.immersion)
      (Scheme.IdealSheafData.deformationSpace B₁.immersion.ker).hom
      (AffineSpace.homOfVector (𝟙 B₁.T) fun _ => 0) :=
    isCanonicalDeformationSpecialFibre_isPullback B₁.immersion sG₁ hsG₁
  have hbc := bundleChartSection_normalCone_base_change N f_N g_N sqB' qB₁ φ_D hφ_D sG₁ hsG₁ hsp
    sG₀ hsG₀ φ_C (by
      rw [hφ_C_base, Pseudofunctor.CoGrothendieck.categoryStruct_comp_base, hf_N_base, hg_N_base])
    (𝟙 _) (by rw [Category.id_comp, hf_N_base]) (by rw [Category.id_comp, hφ_C_s])
  have htrans : ∀ (k : (map j₁).obj ((map p₁).obj ((map G₁.bundle.proj).obj
        ((map (c.left.vcomp G₁.embed.left)).obj y₀))) ⟶ (map j₁).obj ((map p₁).obj B₁.u))
      (hk : k = f_N ≫ g_N)
      (hφ : φ_C ≫ B₁.immersion.normalConeToBase = k.base),
      bundleChartSection N k ((Over.homMk φ_C hφ : Over.mk k.base ⟶ Over.mk B₁.immersion.normalConeToBase) ≫
          normalConeToTotalSpace B₁.immersion (N.pullback ((map j₁).obj ((map p₁).obj B₁.u))) qB₁) =
      bundleChartSection N (f_N ≫ g_N) ((Over.homMk φ_C (hk ▸ hφ) :
          Over.mk (f_N ≫ g_N).base ⟶ Over.mk B₁.immersion.normalConeToBase) ≫
          normalConeToTotalSpace B₁.immersion (N.pullback ((map j₁).obj ((map p₁).obj B₁.u))) qB₁) := by
    intro k hk hφ; subst hk; rfl
  exact (htrans ((map j₁).map ((map p₁).map r_a)) hfg_eq.symm _).trans hbc

end HodgeAtoms.Stack
