module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus.defs
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus.torsor_equivariant_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus.of_slice_helpers
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_groupoid
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.hom
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.pullback_functor
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit_marked
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_postcomp_public.stackActionQuotientTotalMap.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_postcomp_public.coherentEquivariantMapsFunctorMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence
import HodgeAtoms.Nodes.«def».chow.equivariant_chern_operations_compatible.rank_bound

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms.Stack

universe u

/-- Reduction of `EquivariantRankLocus.rank_eq` to a local torsor lift: once `x` pulls back along
a morphism `φ : x' ⟶ x` with `φ.base u = t` such that `qmap(x')` is isomorphic over `𝟙 x'.base` to
`atlas_F(incl(z))` for some `z` in `L.locus` over `x'.base`, the rank of `qmap^* N` at `(x, t)` is
`s` by `L.mem_iff` and pullback invariance of `FiniteLocallyFreeSheaf.rank`. -/
private lemma stackFiniteLocallyFree_pullback_rank_of_iso
    {X₁ X₂ Y : StackInGroupoids.{u}}
    (f₁ : StackInGroupoids.Hom X₁ Y) (f₂ : StackInGroupoids.Hom X₂ Y)
    (N : StackFiniteLocallyFreeModule Y)
    {V : Scheme.{u}} {a : X₁.toSchPseudofunctor.obj ⟨op V⟩}
    {b : X₂.toSchPseudofunctor.obj ⟨op V⟩}
    (e : (f₁.app ⟨op V⟩).toFunctor.obj a ≅ (f₂.app ⟨op V⟩).toFunctor.obj b) (u : V) :
    ((stackFiniteLocallyFree_pullback f₁ N).pullback ⟨V, a⟩).rank u =
      ((stackFiniteLocallyFree_pullback f₂ N).pullback ⟨V, b⟩).rank u := by
  let φ : (⟨V, (f₁.app ⟨op V⟩).toFunctor.obj a⟩ :
      Pseudofunctor.CoGrothendieck Y.toSchPseudofunctor) ⟶
      ⟨V, (f₂.app ⟨op V⟩).toFunctor.obj b⟩ :=
    ⟨𝟙 V, e.hom ≫ ((Y.toSchPseudofunctor.mapId ⟨op V⟩).inv.toNatTrans.app _)⟩
  have h := stackFiniteLocallyFree_rank_hom N φ u
  have hid : φ.base u = u := by simp [φ]
  rw [hid] at h
  exact h

private theorem EquivariantRankLocus.rank_eq_of_torsor_lift {B : Scheme.{u}}
    {G : {G : Grp (Over B) // IsSplitTorusOver G}}
    [IsAffineHom G.val.X.hom] [Flat G.val.X.hom] [LocallyOfFinitePresentation G.val.X.hom]
    {F : EquivariantDMStack B G}
    {N : StackFiniteLocallyFreeModule (stackActionQuotient G.val F.stack F.action).X} {s : ℕ}
    (L : EquivariantRankLocus F N s)
    (x : Pseudofunctor.CoGrothendieck
      (stackActionQuotient G.val L.locus.stack L.locus.action).X.toSchPseudofunctor)
    (t : x.base)
    (hlift : ∃ (x' : Pseudofunctor.CoGrothendieck
        (stackActionQuotient G.val L.locus.stack L.locus.action).X.toSchPseudofunctor)
      (φ : x' ⟶ x) (u : x'.base)
      (z : L.locus.toStackOver.X.toSchPseudofunctor.obj ⟨op x'.base⟩),
      φ.base u = t ∧
      Nonempty
        (((stackActionQuotientMap G.val L.locus.stack F.stack L.locus.action F.action
          L.inclusion).left.app ⟨op x'.base⟩).toFunctor.obj x'.fiber ≅
        ((stackActionQuotientAtlasMap G.val F.stack F.action).left.app ⟨op x'.base⟩).toFunctor.obj
          (((coherentActionUnderlyingMap G.val L.locus.stack L.locus.action
            F.stack F.action L.inclusion).left.app ⟨op x'.base⟩).toFunctor.obj z))) :
    ((stackFiniteLocallyFree_pullback
      (stackActionQuotientMap G.val L.locus.stack F.stack L.locus.action F.action
        L.inclusion).left N).pullback x).rank t = s := by
  obtain ⟨x', φ, u, z, hφu, ⟨e⟩⟩ := hlift
  let qmap := (stackActionQuotientMap G.val L.locus.stack F.stack L.locus.action F.action
    L.inclusion).left
  let atlasF := (stackActionQuotientAtlasMap G.val F.stack F.action).left
  let incl := (coherentActionUnderlyingMap G.val L.locus.stack L.locus.action
    F.stack F.action L.inclusion).left
  have h0 : ((stackFiniteLocallyFree_pullback qmap N).pullback x').rank u =
      ((stackFiniteLocallyFree_pullback qmap N).pullback x).rank t := by
    rw [← hφu]
    exact stackFiniteLocallyFree_rank_hom (stackFiniteLocallyFree_pullback qmap N) φ u
  have h1 : ((stackFiniteLocallyFree_pullback qmap N).pullback x').rank u =
      ((stackFiniteLocallyFree_pullback atlasF N).pullback
        ⟨x'.base, (incl.app ⟨op x'.base⟩).toFunctor.obj z⟩).rank u :=
    stackFiniteLocallyFree_pullback_rank_of_iso qmap atlasF N e u
  exact h0.symm.trans (h1.trans
    ((L.mem_iff ⟨x'.base, (incl.app ⟨op x'.base⟩).toFunctor.obj z⟩).mp ⟨z, ⟨Iso.refl _⟩⟩ u))
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension in
private lemma sliceExtensionTotalComparison_map_base {S : Scheme.{u}}
    (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    {x y : (sliceExtension F).CoGrothendieck} (φ : x ⟶ y) :
    eqToHom x.fiber.2.symm ≫ ((sliceExtensionTotalComparison F).map φ).base.left ≫ eqToHom y.fiber.2 =
      φ.base := by
  have h1 : (totalProj F).IsHomLift (𝟙 x.base) φ.fiber.1 := φ.fiber.2
  let c := Eq.mp (congrArg (fun b => Pseudofunctor.CoGrothendieck.domainCartesianLift
      ((SliceExtension.base_eq y.fiber).symm ▸ y.fiber.1.fiber)
      (Over.homMk φ.base rfl : Over.mk (φ.base ≫ SliceExtension.g y.fiber) ⟶ Over.mk (SliceExtension.g y.fiber)) ⟶ Subtype.val b)
    (SliceExtension.mk_eta y.fiber))
    (Pseudofunctor.CoGrothendieck.cartesianLift
      ((SliceExtension.base_eq y.fiber).symm ▸ y.fiber.1.fiber)
      (Over.homMk φ.base rfl : Over.mk (φ.base ≫ SliceExtension.g y.fiber) ⟶ Over.mk (SliceExtension.g y.fiber)))
  have h2 : (totalProj F).IsHomLift φ.base c :=
    (SliceExtension.cart_isStronglyCartesian (F := F) φ.base y.fiber).1
  have hfac1 : 𝟙 x.base = eqToHom x.fiber.2.symm ≫ (totalProj F).map φ.fiber.1 ≫ eqToHom rfl :=
    IsHomLift.fac (totalProj F) (𝟙 x.base) φ.fiber.1
  have hfac2 : φ.base = eqToHom rfl ≫ (totalProj F).map c ≫ eqToHom y.fiber.2 :=
    IsHomLift.fac (totalProj F) φ.base c
  have h0 : eqToHom x.fiber.2.symm ≫ ((sliceExtensionTotalComparison F).map φ).base.left ≫ eqToHom y.fiber.2 =
      eqToHom x.fiber.2.symm ≫ ((totalProj F).map φ.fiber.1 ≫ (totalProj F).map c) ≫ eqToHom y.fiber.2 :=
    congrArg (fun m => eqToHom x.fiber.2.symm ≫ m ≫ eqToHom y.fiber.2) ((totalProj F).map_comp φ.fiber.1 c)
  rw [eqToHom_refl, Category.comp_id] at hfac1
  rw [eqToHom_refl, Category.id_comp] at hfac2
  calc eqToHom x.fiber.2.symm ≫ ((sliceExtensionTotalComparison F).map φ).base.left ≫ eqToHom y.fiber.2
      = eqToHom x.fiber.2.symm ≫ ((totalProj F).map φ.fiber.1 ≫ (totalProj F).map c) ≫ eqToHom y.fiber.2 := h0
    _ = (eqToHom x.fiber.2.symm ≫ (totalProj F).map φ.fiber.1) ≫ ((totalProj F).map c ≫ eqToHom y.fiber.2) := by
          simp only [Category.assoc]
    _ = 𝟙 x.base ≫ φ.base := congrArg₂ (· ≫ ·) hfac1.symm hfac2.symm
    _ = φ.base := Category.id_comp φ.base

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension in
private lemma rank_eq_torsor_section {B : Scheme.{u}}
    {G : {G : Grp (Over B) // IsSplitTorusOver G}}
    [IsAffineHom G.val.X.hom] [Flat G.val.X.hom] [LocallyOfFinitePresentation G.val.X.hom]
    (X : FppfSliceStack B) (A : CoherentGroupPresheafAction (yonedaGrp.obj G.val) X.val)
    (x : (sliceExtension (stackActionQuotientSlicePresentation G.val X A).1).CoGrothendieck)
    (t : x.base) :
    let P := stackActionQuotientSlicePresentation G.val X A
    ∃ (x' : (sliceExtension P.1).CoGrothendieck) (φ : x' ⟶ x) (u : x'.base),
      φ.base u = t ∧
      let y' := P.2.val.functor.obj ((sliceExtensionTotalComparison P.1).obj x')
      ∃ s₁ : y'.base.base ⟶ y'.base.fiber.E, s₁ ≫ y'.base.fiber.π = 𝟙 y'.base.base := by
  intro P
  let x_slice := (sliceExtensionTotalComparison P.1).obj x
  let y := P.2.val.functor.obj x_slice
  let q := y.base.fiber
  let U := y.base.base
  have hU : U = x_slice.base := CategoryTheory.Functor.congr_obj P.2.property x_slice
  have hUleft : U.left = x.base := (congrArg Comma.left hU).trans x.fiber.2
  obtain ⟨u, hu⟩ := q.isTorsor.isSurjective.surj ((eqToHom hUleft.symm) t)
  let πU : q.E ⟶ x_slice.base := q.π ≫ eqToHom hU
  let x'_slice : P.1.CoGrothendieck :=
    Pseudofunctor.CoGrothendieck.domainCartesianLift x_slice.fiber πU
  let φ_slice : x'_slice ⟶ x_slice :=
    Pseudofunctor.CoGrothendieck.cartesianLift x_slice.fiber πU
  let x' : (sliceExtension P.1).CoGrothendieck := ⟨q.E.left, ⟨x'_slice, rfl⟩⟩
  have := sliceExtensionTotalComparison_isEquivalence P.1
  let φ : x' ⟶ x :=
    (Functor.FullyFaithful.ofFullyFaithful (sliceExtensionTotalComparison P.1)).preimage
      (X := x') (Y := x) φ_slice
  have hφ_map : (sliceExtensionTotalComparison P.1).map φ = φ_slice :=
    (Functor.FullyFaithful.ofFullyFaithful (sliceExtensionTotalComparison P.1)).map_preimage
      (X := x') (Y := x) φ_slice
  have hφ_base : φ.base = q.π.left ≫ eqToHom hUleft := by
    have hfac := sliceExtensionTotalComparison_map_base P.1 φ
    rw [hφ_map] at hfac
    have h2 : ∀ {V₁ V₂ : Over B} (h : V₁ = V₂) (h' : V₂.left = x.base),
        (eqToHom h).left ≫ eqToHom h' = eqToHom ((congrArg Comma.left h).trans h') := by
      rintro V₁ _ rfl _; simp
    change eqToHom rfl ≫ (q.π.left ≫ (eqToHom hU).left) ≫ eqToHom x.fiber.2 = φ.base at hfac
    rw [eqToHom_refl, Category.id_comp, Category.assoc, h2 hU x.fiber.2] at hfac
    exact hfac.symm
  have hφu : φ.base u = t := by
    rw [hφ_base, Scheme.Hom.comp_apply, hu]
    have hinv : eqToHom hUleft.symm ≫ eqToHom hUleft = 𝟙 x.base := by simp
    exact (Scheme.Hom.comp_apply _ _ t).symm.trans (by rw [hinv]; simp)
  let y' := P.2.val.functor.obj x'_slice
  let φ_y : y' ⟶ y := P.2.val.functor.map φ_slice
  have hV : y'.base.base = q.E := CategoryTheory.Functor.congr_obj P.2.property x'_slice
  have hφ_proj : φ_y.base.base = eqToHom hV ≫ q.π := by
    have h := CategoryTheory.Functor.congr_hom P.2.property φ_slice
    change φ_y.base.base = eqToHom hV ≫ (q.π ≫ eqToHom hU) ≫ eqToHom hU.symm at h
    simpa [Category.assoc] using h
  let s_pull : y'.base.base ⟶ (QuotientStack.pullbackObj φ_y.base.base q).E :=
    Limits.pullback.lift (eqToHom hV) (𝟙 y'.base.base) (by rw [Category.id_comp, hφ_proj])
  have hGpd : IsGroupoid ((quotientSlice G.val.X (Over.mk (𝟙 B))).obj ⟨op y'.base.base⟩) :=
    inferInstanceAs (IsGroupoid (QuotientStackObj G.val.X (Over.mk (𝟙 B)) y'.base.base))
  let e_tors : y'.base.fiber ≅ QuotientStack.pullbackObj φ_y.base.base q :=
    @asIso _ _ _ _ φ_y.base.fiber (hGpd.all_isIso _)
  let s₁ : y'.base.base ⟶ y'.base.fiber.E := s_pull ≫ e_tors.inv.u
  have hs₁ : s₁ ≫ y'.base.fiber.π = 𝟙 y'.base.base := by
    rw [Category.assoc, e_tors.inv.overT]
    exact Limits.pullback.lift_snd _ _ _
  exact ⟨x', φ, u, hφu, s₁, hs₁⟩

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension in
private lemma sliceExtensionTotalComparison_map_mk {S : Scheme.{u}}
    {F₁ F₂ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (α : F₁ ⟶ F₂) (U : Over S) (z : F₁.obj ⟨op U⟩) :
    (Pseudofunctor.CoGrothendieck.map α).obj
      ((sliceExtensionTotalComparison F₁).obj ⟨U.left, SliceExtension.mk U.hom z⟩) =
    (sliceExtensionTotalComparison F₂).obj
      ⟨U.left, SliceExtension.mk U.hom ((α.app ⟨op U⟩).toFunctor.obj z)⟩ := by
  cases U
  rfl

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension in
private lemma rank_eq_of_section {B : Scheme.{u}}
    {G : {G : Grp (Over B) // IsSplitTorusOver G}}
    [IsAffineHom G.val.X.hom] [Flat G.val.X.hom] [LocallyOfFinitePresentation G.val.X.hom]
    {F : EquivariantDMStack B G}
    {N : StackFiniteLocallyFreeModule (stackActionQuotient G.val F.stack F.action).X} {s : ℕ}
    (L : EquivariantRankLocus F N s)
    (x' : (sliceExtension (stackActionQuotientSlicePresentation G.val L.locus.stack L.locus.action).1).CoGrothendieck)
    (u : x'.base)
    (s₁ : (let P_L := stackActionQuotientSlicePresentation G.val L.locus.stack L.locus.action
      let y' := P_L.2.val.functor.obj ((sliceExtensionTotalComparison P_L.1).obj x')
      y'.base.base ⟶ y'.base.fiber.E))
    (hs₁ : s₁ ≫
      ((stackActionQuotientSlicePresentation G.val L.locus.stack L.locus.action).2.val.functor.obj
        ((sliceExtensionTotalComparison
          (stackActionQuotientSlicePresentation G.val L.locus.stack L.locus.action).1).obj x')).base.fiber.π =
      𝟙 _) :
    ((stackFiniteLocallyFree_pullback
      (stackActionQuotientMap G.val L.locus.stack F.stack L.locus.action F.action
        L.inclusion).left N).pullback x').rank u = s := by
  let P_L := stackActionQuotientSlicePresentation G.val L.locus.stack L.locus.action
  let P_F := stackActionQuotientSlicePresentation G.val F.stack F.action
  let qmap := (stackActionQuotientMap G.val L.locus.stack F.stack L.locus.action F.action
    L.inclusion).left
  let atlasF := (stackActionQuotientAtlasMap G.val F.stack F.action).left
  let incl := (coherentActionUnderlyingMap G.val L.locus.stack L.locus.action
    F.stack F.action L.inclusion).left
  let x'_slice := (sliceExtensionTotalComparison P_L.1).obj x'
  let y' := P_L.2.val.functor.obj x'_slice
  let z_L : L.locus.stack.val.obj ⟨op y'.base.base⟩ :=
    coherentEquivariantMap_at G.val L.locus.action ((torsorTotalSpace G.val).obj y'.base)
      y'.base.base s₁ y'.fiber
  let J := (yonedaGrp.obj G.val).singleObjSection.toFunctor.toPseudofunctor
  let incl_slice : L.locus.stack.val ⟶ F.stack.val :=
    L.locus.action.restrict ▸ F.action.restrict ▸ J.whiskerLeft L.inclusion
  let z_F : F.stack.val.obj ⟨op y'.base.base⟩ :=
    (incl_slice.app ⟨op y'.base.base⟩).toFunctor.obj z_L
  let y₁ := (stackActionQuotientTotalMap G.val L.inclusion).obj y'
  let j_F := (stackActionQuotient_unit_marked_exists G.val F.stack F.action).choose
  have hj_F := (stackActionQuotient_unit_marked_exists G.val F.stack F.action).choose_spec.1
  obtain ⟨s₂, hs₂, ⟨he₂⟩⟩ := hj_F y'.base.base z_F
  let y₂ := P_F.2.val.functor.obj ⟨y'.base.base, (j_F.app ⟨op y'.base.base⟩).toFunctor.obj z_F⟩
  have hU₂ : y₂.base.base = y'.base.base := CategoryTheory.Functor.congr_obj P_F.2.property _
  have he₁ : coherentEquivariantMap_at G.val F.action ((torsorTotalSpace G.val).obj y₁.base)
      y₁.base.base s₁ y₁.fiber ≅ z_F :=
    eqToIso (coherentEquivariantMap_at_totalMap G.val L.inclusion y' y'.base.base s₁)
  obtain ⟨eTot⟩ := equivariantRankLocus_rankPred_act_isoTot F y'.base.base z_F
    y₁.base.base y₂.base.base y₁.base.fiber y₂.base.fiber y₁.fiber y₂.fiber
    rfl hU₂ s₁ hs₁ s₂ hs₂ he₁ he₂
  have hP_L := stackActionQuotient_isStack G.val L.locus.stack L.locus.action P_L.1 P_L.2.val P_L.2.property
  have hP_F := stackActionQuotient_isStack G.val F.stack F.action P_F.1 P_F.2.val P_F.2.property
  obtain ⟨eQmap, _⟩ := StackOver.ofSliceMap_comparison hP_L.1 hP_F.1 hP_L.2 hP_F.2
    (stackActionQuotientSliceMap G.val L.locus.stack F.stack L.locus.action F.action L.inclusion)
  obtain ⟨eAtlas, _⟩ := (StackOver.ofSlice_map_exists F.stack.property.1 hP_F.1 F.stack.property.2
    hP_F.2 j_F).choose_spec
  obtain ⟨eIncl, heIncl⟩ := coherentActionUnderlyingMap_comparison_exists G.val
    L.locus.stack L.locus.action F.stack F.action L.inclusion
  let fSlice := (P_L.2.val.functor ⋙ stackActionQuotientTotalMap G.val L.inclusion) ⋙ P_F.2.val.inverse
  let inverseOver : P_F.2.val.inverse ⋙ Pseudofunctor.CoGrothendieck.forget P_F.1 ≅
      stackActionQuotientProjection G.val F.action :=
    Functor.isoWhiskerLeft P_F.2.val.inverse (eqToIso P_F.2.property.symm) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight P_F.2.val.counitIso (stackActionQuotientProjection G.val F.action) ≪≫
      Functor.leftUnitor (stackActionQuotientProjection G.val F.action)
  let overM : fSlice ⋙ Pseudofunctor.CoGrothendieck.forget P_F.1 ≅
      Pseudofunctor.CoGrothendieck.forget P_L.1 :=
    Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (P_L.2.val.functor ⋙ stackActionQuotientTotalMap G.val L.inclusion) inverseOver ≪≫
      eqToIso ((Functor.assoc _ _ _).trans
        ((congrArg (P_L.2.val.functor ⋙ ·)
          (stackActionQuotientTotalMap_comp_projection G.val L.inclusion)).trans
          P_L.2.property))
  let esMap : Pseudofunctor.CoGrothendieck.map
      (stackActionQuotientSliceMap G.val L.locus.stack F.stack L.locus.action F.action L.inclusion) ≅
      fSlice :=
    Classical.choose (Classical.choose_spec (strongTrans_of_fibredFunctor hP_F.1 fSlice overM))
  let z_L_ext : L.locus.toStackOver.X.toSchPseudofunctor.obj ⟨op y'.base.base.left⟩ :=
    SliceExtension.mk y'.base.base.hom z_L
  let z_F_ext : F.toStackOver.X.toSchPseudofunctor.obj ⟨op y'.base.base.left⟩ :=
    SliceExtension.mk y'.base.base.hom z_F
  have := sliceExtensionTotalComparison_isEquivalence P_F.1
  let eSlice :=
    eQmap.app x' ≪≫
    esMap.app x'_slice ≪≫
    P_F.2.val.inverse.mapIso eTot ≪≫
    (P_F.2.val.unitIso.app ⟨y'.base.base, (j_F.app ⟨op y'.base.base⟩).toFunctor.obj z_F⟩).symm ≪≫
    (eAtlas.app ⟨y'.base.base.left, z_F_ext⟩).symm
  let eObj : (Pseudofunctor.CoGrothendieck.map qmap).obj x' ≅
      (Pseudofunctor.CoGrothendieck.map atlasF).obj ⟨y'.base.base.left, z_F_ext⟩ :=
    (Functor.FullyFaithful.ofFullyFaithful
      (sliceExtensionTotalComparison P_F.1)).preimageIso eSlice
  have h1 : ((stackFiniteLocallyFree_pullback qmap N).pullback x').rank u =
      ((stackFiniteLocallyFree_pullback atlasF N).pullback ⟨y'.base.base.left, z_F_ext⟩).rank
        (eObj.hom.base u) :=
    stackFiniteLocallyFree_rank_hom N
      (y' := (Pseudofunctor.CoGrothendieck.map qmap).obj x')
      (y := (Pseudofunctor.CoGrothendieck.map atlasF).obj ⟨y'.base.base.left, z_F_ext⟩)
      eObj.hom u
  have hmem : ∃ z : L.locus.toStackOver.X.toSchPseudofunctor.obj ⟨op y'.base.base.left⟩,
      Nonempty ((incl.app ⟨op y'.base.base.left⟩).toFunctor.obj z ≅ z_F_ext) :=
    ⟨z_L_ext, ofSlice_iso_fiber_of_total_eq L.locus.stack.property.1 F.stack.property.1
      L.locus.stack.property.2 F.stack.property.2 incl_slice
      (coherentActionUnderlyingMap G.val L.locus.stack L.locus.action F.stack F.action L.inclusion)
      eIncl heIncl z_L_ext y'.base.base.hom z_F
        (sliceExtensionTotalComparison_map_mk incl_slice y'.base.base z_L)⟩
  exact h1.trans ((L.mem_iff ⟨y'.base.base.left, z_F_ext⟩).mp hmem (eObj.hom.base u))

/-- The restriction of `N` to the quotient of its rank-`s` locus has rank `s`. -/
@[blueprint "equivariant_rank_locus_rank"]
theorem EquivariantRankLocus.rank_eq {B : Scheme.{u}}
    {G : {G : Grp (Over B) // IsSplitTorusOver G}}
    [IsAffineHom G.val.X.hom] [Flat G.val.X.hom] [LocallyOfFinitePresentation G.val.X.hom]
    {F : EquivariantDMStack B G}
    {N : StackFiniteLocallyFreeModule (stackActionQuotient G.val F.stack F.action).X} {s : ℕ}
    (L : EquivariantRankLocus F N s)
    (x : Pseudofunctor.CoGrothendieck
      (stackActionQuotient G.val L.locus.stack L.locus.action).X.toSchPseudofunctor)
    (t : x.base) :
    ((stackFiniteLocallyFree_pullback
      (stackActionQuotientMap G.val L.locus.stack F.stack L.locus.action F.action
        L.inclusion).left N).pullback x).rank t = s := by
  obtain ⟨x', φ, u, hφu, s₁, hs₁⟩ :=
    rank_eq_torsor_section (G := G) L.locus.stack L.locus.action x t
  have h0 : ((stackFiniteLocallyFree_pullback
      (stackActionQuotientMap G.val L.locus.stack F.stack L.locus.action F.action
        L.inclusion).left N).pullback x').rank u =
      ((stackFiniteLocallyFree_pullback
        (stackActionQuotientMap G.val L.locus.stack F.stack L.locus.action F.action
          L.inclusion).left N).pullback x).rank t := by
    rw [← hφu]
    exact stackFiniteLocallyFree_rank_hom
      (stackFiniteLocallyFree_pullback
        (stackActionQuotientMap G.val L.locus.stack F.stack L.locus.action F.action
          L.inclusion).left N)
      (y' := x') (y := x) φ u
  exact h0.symm.trans (rank_eq_of_section L x' u s₁ hs₁)


end HodgeAtoms.Stack
