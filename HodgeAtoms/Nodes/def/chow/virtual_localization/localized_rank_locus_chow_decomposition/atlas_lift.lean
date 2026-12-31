module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Field.Defs
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.AffineEquivariantDMStack
public import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_spec_iso
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus.defs
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap.api
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus.torsor_equivariant_iso
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus.of_slice_helpers
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_groupoid
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.hom
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.pullback_functor
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit_marked
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_postcomp_public.stackActionQuotientTotalMap.api
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_postcomp_public.coherentEquivariantMapsFunctorMap.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback
public import HodgeAtoms.Nodes.«def».chow.equivariant_chern_operations_compatible.rank_bound
import StacksFrontier.CategoryTheory.Bicategory.CoGrothendieckInverseImage

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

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
private lemma torsor_section {B : Scheme.{u}}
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
/-- Generic form of the local atlas lift: over any base scheme and split torus, every object of
the action quotient is locally near a point of its base isomorphic to an atlas image. -/
theorem exists_atlas_lift_generic {B : Scheme.{u}}
    {G : {G : Grp (Over B) // IsSplitTorusOver G}}
    [IsAffineHom G.val.X.hom] [Flat G.val.X.hom] [LocallyOfFinitePresentation G.val.X.hom]
    (F : EquivariantDMStack B G)
    (b : (stackActionQuotient G.val F.stack F.action).X.toSchPseudofunctor.CoGrothendieck)
    (t : b.base) :
    ∃ (W : Scheme.{u}) (z : F.toStackOver.X.toSchPseudofunctor.obj ⟨op W⟩)
      (ψ : (⟨W, ((stackActionQuotientAtlasMap G.val F.stack F.action).left.app ⟨op W⟩).toFunctor.obj
        z⟩ : (stackActionQuotient G.val F.stack F.action).X.toSchPseudofunctor.CoGrothendieck) ⟶ b)
      (w : W), ψ.base w = t := by
  classical
  let P := stackActionQuotientSlicePresentation G.val F.stack F.action
  let atlasF := (stackActionQuotientAtlasMap G.val F.stack F.action).left
  obtain ⟨x', φ, u, hφu, s₁, hs₁⟩ := torsor_section (G := G) F.stack F.action b t
  let x'_slice := (sliceExtensionTotalComparison P.1).obj x'
  let y' := P.2.val.functor.obj x'_slice
  let z₀ : F.stack.val.obj ⟨op y'.base.base⟩ :=
    coherentEquivariantMap_at G.val F.action ((torsorTotalSpace G.val).obj y'.base)
      y'.base.base s₁ y'.fiber
  let j_F := (stackActionQuotient_unit_marked_exists G.val F.stack F.action).choose
  have hj_F := (stackActionQuotient_unit_marked_exists G.val F.stack F.action).choose_spec.1
  obtain ⟨s₂, hs₂, ⟨he₂⟩⟩ := hj_F y'.base.base z₀
  let y₂ := P.2.val.functor.obj ⟨y'.base.base, (j_F.app ⟨op y'.base.base⟩).toFunctor.obj z₀⟩
  have hU₂ : y₂.base.base = y'.base.base := CategoryTheory.Functor.congr_obj P.2.property _
  obtain ⟨eTot⟩ := equivariantRankLocus_rankPred_act_isoTot F y'.base.base z₀
    y'.base.base y₂.base.base y'.base.fiber y₂.base.fiber y'.fiber y₂.fiber
    rfl hU₂ s₁ hs₁ s₂ hs₂ (Iso.refl _) he₂
  have hP := stackActionQuotient_isStack G.val F.stack F.action P.1 P.2.val P.2.property
  obtain ⟨eAtlas, _⟩ := (StackOver.ofSlice_map_exists F.stack.property.1 hP.1 F.stack.property.2
    hP.2 j_F).choose_spec
  let z₀_ext : F.toStackOver.X.toSchPseudofunctor.obj ⟨op y'.base.base.left⟩ :=
    SliceExtension.mk y'.base.base.hom z₀
  let eSlice : x'_slice ≅ (sliceExtensionTotalComparison P.1).obj
      ((Pseudofunctor.CoGrothendieck.map atlasF).obj
        ⟨y'.base.base.left, z₀_ext⟩) :=
    P.2.val.unitIso.app x'_slice ≪≫
    P.2.val.inverse.mapIso eTot ≪≫
    (P.2.val.unitIso.app ⟨y'.base.base, (j_F.app ⟨op y'.base.base⟩).toFunctor.obj z₀⟩).symm ≪≫
    (eAtlas.app ⟨y'.base.base.left, z₀_ext⟩).symm
  have hEq := sliceExtensionTotalComparison_isEquivalence P.1
  let eObj : x' ≅ (Pseudofunctor.CoGrothendieck.map atlasF).obj
      ⟨y'.base.base.left, z₀_ext⟩ :=
    (Functor.FullyFaithful.ofFullyFaithful (sliceExtensionTotalComparison P.1)).preimageIso eSlice
  let ψ : (⟨y'.base.base.left, (atlasF.app ⟨op y'.base.base.left⟩).toFunctor.obj
      z₀_ext⟩ : (stackActionQuotient G.val F.stack F.action).X.toSchPseudofunctor.CoGrothendieck) ⟶ b :=
    eObj.inv ≫ φ
  refine ⟨y'.base.base.left, z₀_ext, ψ, eObj.hom.base u, ?_⟩
  have hbase : eObj.inv.base (eObj.hom.base u) = u := by
    have h := congrArg (fun m : x' ⟶ x' => m.base u) eObj.hom_inv_id
    change eObj.inv.base (eObj.hom.base u) = u at h
    exact h
  show (eObj.inv ≫ φ).base (eObj.hom.base u) = t
  change φ.base (eObj.inv.base (eObj.hom.base u)) = t
  rw [hbase, hφu]

/-- Every object of the action quotient of an affine equivariant stack is locally, near each
point of its base, isomorphic to the atlas image of an object of the stack. -/
theorem exists_atlas_lift (F : AffineEquivariantDMStack k r)
    (b : (stackActionQuotient Tgrp F.stack F.action).X.toSchPseudofunctor.CoGrothendieck)
    (t : b.base) :
    ∃ (W : Scheme.{u}) (z : F.toStackOver.X.toSchPseudofunctor.obj ⟨op W⟩)
      (ψ : (⟨W, ((stackActionQuotientAtlasMap Tgrp F.stack F.action).left.app ⟨op W⟩).toFunctor.obj
        z⟩ : (stackActionQuotient Tgrp F.stack F.action).X.toSchPseudofunctor.CoGrothendieck) ⟶ b)
      (w : W), ψ.base w = t :=
  exists_atlas_lift_generic
    (G := ⟨Tgrp, ⟨ULift (Fin r), inferInstance,
      ⟨(splitTorusOverSpecIso k (ULift (Fin r))).symm⟩⟩⟩) F b t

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

private lemma strongTrans_transport_iso {B : Scheme.{u}}
    {F H : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (α : F ⟶ H) {V U : Over B} (h : V = U) (a : F.obj ⟨op V⟩) :
    Nonempty ((eqToHom (congrArg (fun W => H.obj ⟨op W⟩) h)).toFunctor.obj
        ((α.app ⟨op V⟩).toFunctor.obj a) ≅
      (α.app ⟨op U⟩).toFunctor.obj
        ((eqToHom (congrArg (fun W => F.obj ⟨op W⟩) h)).toFunctor.obj a)) := by
  subst h
  exact ⟨Iso.refl _⟩

private noncomputable def coGrothendieck_isoMk {C : Type*} [Category C]
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat} {x y : Pseudofunctor.CoGrothendieck F}
    (eB : x.base ≅ y.base)
    (eF : x.fiber ≅ (F.map eB.hom.op.toLoc).toFunctor.obj y.fiber) : x ≅ y :=
  let m : x ⟶ y := ⟨eB.hom, eF.hom⟩
  haveI : IsIso m :=
    Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.isIso_of_isIso_base_of_isIso_fiber
      m inferInstance inferInstance
  asIso m

private noncomputable def coGrothendieck_isoOfFibreIso
    {F : LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {W : Scheme.{u}} {x y : F.obj ⟨op W⟩} (e : x ≅ y) :
    (⟨W, x⟩ : Pseudofunctor.CoGrothendieck F) ≅ ⟨W, y⟩ :=
  coGrothendieck_isoMk (F := F) (x := ⟨W, x⟩) (y := ⟨W, y⟩) (Iso.refl W)
    (by
      let eId : y ≅ (F.map (𝟙 W).op.toLoc).toFunctor.obj y :=
        (Cat.Hom.toNatIso (F.mapId ⟨op W⟩).symm).app y
      exact e ≪≫ eId)

private lemma fibre_iso_of_total_iso_same_base
    {Z Y : StackInGroupoids.{u}} (q : StackInGroupoids.Hom Z Y)
    {W : Scheme.{u}} (u : Z.toSchPseudofunctor.obj ⟨op W⟩)
    (v : Y.toSchPseudofunctor.obj ⟨op W⟩)
    (θ : (⟨W, (q.app ⟨op W⟩).toFunctor.obj u⟩ : Y.toSchPseudofunctor.CoGrothendieck) ≅
      ⟨W, v⟩) :
    ∃ a : Z.toSchPseudofunctor.obj ⟨op W⟩,
      Nonempty ((q.app ⟨op W⟩).toFunctor.obj a ≅ v) := by
  classical
  let h : W ⟶ W := θ.inv.base
  let a : Z.toSchPseudofunctor.obj ⟨op W⟩ :=
    (Z.toSchPseudofunctor.map h.op.toLoc).toFunctor.obj u
  refine ⟨a, ?_⟩
  letI := Y.isGroupoid W
  let eInv : v ≅ (Y.toSchPseudofunctor.map h.op.toLoc).toFunctor.obj
      ((q.app ⟨op W⟩).toFunctor.obj u) :=
    asIso θ.inv.fiber
  let eNat : (q.app ⟨op W⟩).toFunctor.obj a ≅
      (Y.toSchPseudofunctor.map h.op.toLoc).toFunctor.obj
        ((q.app ⟨op W⟩).toFunctor.obj u) :=
    (Cat.Hom.toNatIso (q.naturality h.op.toLoc)).app u
  exact ⟨eNat ≪≫ eInv.symm⟩

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension in
/-- Generic form of the naturality of atlas maps: the atlas image of an equivariant map is
isomorphic on the action quotient to the image under the quotient map of an atlas image. -/
theorem exists_quotientMap_atlas_iso_generic {B : Scheme.{u}}
    {G : {G : Grp (Over B) // IsSplitTorusOver G}}
    [IsAffineHom G.val.X.hom] [Flat G.val.X.hom] [LocallyOfFinitePresentation G.val.X.hom]
    (Z Y : EquivariantDMStack B G) (f : Z.action.action ⟶ Y.action.action)
    (W : Scheme.{u}) (z : Z.toStackOver.X.toSchPseudofunctor.obj ⟨op W⟩) :
    ∃ a, Nonempty
      (((stackActionQuotientMap G.val Z.stack Y.stack Z.action Y.action f).left.app
          ⟨op W⟩).toFunctor.obj a ≅
        ((stackActionQuotientAtlasMap G.val Y.stack Y.action).left.app ⟨op W⟩).toFunctor.obj
          (((coherentActionUnderlyingMap G.val Z.stack Z.action Y.stack Y.action f).left.app
            ⟨op W⟩).toFunctor.obj z)) := by
  classical
  let PZ := stackActionQuotientSlicePresentation G.val Z.stack Z.action
  let PY := stackActionQuotientSlicePresentation G.val Y.stack Y.action
  let atlasZ := (stackActionQuotientAtlasMap G.val Z.stack Z.action).left
  let atlasY := (stackActionQuotientAtlasMap G.val Y.stack Y.action).left
  let q := (stackActionQuotientMap G.val Z.stack Y.stack Z.action Y.action f).left
  let sliceMap := stackActionQuotientSliceMap G.val Z.stack Y.stack Z.action Y.action f
  let J := (yonedaGrp.obj G.val).singleObjSection.toFunctor.toPseudofunctor
  let α_slice : Z.stack.val ⟶ Y.stack.val :=
    Z.action.restrict ▸ Y.action.restrict ▸ J.whiskerLeft f
  let gz : W ⟶ B := SliceExtension.g z
  let U : Over B := Over.mk gz
  let z₀ : Z.stack.val.obj ⟨op (Over.mk gz)⟩ :=
    (SliceExtension.base_eq z).symm ▸ z.1.fiber
  have hz : SliceExtension.mk U.hom z₀ = z := SliceExtension.mk_eta z
  let jZ := (stackActionQuotient_unit_marked_exists G.val Z.stack Z.action).choose
  have hjZ := (stackActionQuotient_unit_marked_exists G.val Z.stack Z.action).choose_spec.1
  let tZ : PZ.1.CoGrothendieck := ⟨U, (jZ.app ⟨op U⟩).toFunctor.obj z₀⟩
  let y_u := PZ.2.val.functor.obj tZ
  obtain ⟨sZ, hsZ, ⟨heZ⟩⟩ := hjZ U z₀
  have hZbase : y_u.base.base = U := CategoryTheory.Functor.congr_obj PZ.2.property tZ
  let x' : (sliceExtension PZ.1).CoGrothendieck :=
    (Pseudofunctor.CoGrothendieck.map atlasZ).obj ⟨W, z⟩
  let x'_slice := (sliceExtensionTotalComparison PZ.1).obj x'
  let y' := PZ.2.val.functor.obj x'_slice
  have hPZ := stackActionQuotient_isStack G.val Z.stack Z.action PZ.1 PZ.2.val PZ.2.property
  obtain ⟨eAtlasZ, _⟩ := (StackOver.ofSlice_map_exists Z.stack.property.1 hPZ.1
    Z.stack.property.2 hPZ.2 jZ).choose_spec
  have htotalZ : (sliceExtensionTotalComparison Z.stack.val).obj ⟨W, z⟩ = ⟨U, z₀⟩ := by
    rw [← hz]
    rfl
  have hRZ : (Pseudofunctor.CoGrothendieck.map jZ).obj
      ((sliceExtensionTotalComparison Z.stack.val).obj ⟨W, z⟩) = tZ := by
    rw [htotalZ]
    rfl
  let eSliceZ : x'_slice ≅ tZ :=
    (eAtlasZ.app ⟨W, z⟩).trans (eqToIso hRZ)
  let eYY : y' ≅ y_u := PZ.2.val.functor.mapIso eSliceZ
  let y1 := (stackActionQuotientTotalMap G.val f).obj y'
  let y1u := (stackActionQuotientTotalMap G.val f).obj y_u
  let ePush : y1 ≅ y1u := (stackActionQuotientTotalMap G.val f).mapIso eYY
  let valZ : Z.stack.val.obj ⟨op y_u.base.base⟩ :=
    coherentEquivariantMap_at G.val Z.action ((torsorTotalSpace G.val).obj y_u.base)
      y_u.base.base sZ y_u.fiber
  let gx : Y.stack.val.obj ⟨op U⟩ := (α_slice.app ⟨op U⟩).toFunctor.obj z₀
  let jY := (stackActionQuotient_unit_marked_exists G.val Y.stack Y.action).choose
  have hjY := (stackActionQuotient_unit_marked_exists G.val Y.stack Y.action).choose_spec.1
  let tY : PY.1.CoGrothendieck := ⟨U, (jY.app ⟨op U⟩).toFunctor.obj gx⟩
  let y2 := PY.2.val.functor.obj tY
  obtain ⟨sY, hsY, ⟨heY⟩⟩ := hjY U gx
  have hU2 : y2.base.base = U := CategoryTheory.Functor.congr_obj PY.2.property tY
  have hval : coherentEquivariantMap_at G.val Y.action
      ((torsorTotalSpace G.val).obj y1u.base) (y_u.base.base) sZ y1u.fiber =
      (α_slice.app ⟨op (y_u.base.base)⟩).toFunctor.obj valZ :=
    coherentEquivariantMap_at_totalMap G.val f y_u (y_u.base.base) sZ
  obtain ⟨eTrans⟩ := strongTrans_transport_iso α_slice hZbase valZ
  let eMapZ := (α_slice.app ⟨op U⟩).toFunctor.mapIso heZ
  let he1_val : (eqToHom (congrArg (fun V => Y.stack.val.obj ⟨op V⟩) hZbase)).toFunctor.obj
      ((α_slice.app ⟨op (y_u.base.base)⟩).toFunctor.obj valZ) ≅ gx :=
    eTrans ≪≫ eMapZ
  let he1 : (eqToHom (congrArg (fun V => Y.stack.val.obj ⟨op V⟩) hZbase)).toFunctor.obj
      (coherentEquivariantMap_at G.val Y.action
        ((torsorTotalSpace G.val).obj y1u.base) (y_u.base.base) sZ y1u.fiber) ≅ gx := by
    have hT : (eqToHom (congrArg (fun V => Y.stack.val.obj ⟨op V⟩) hZbase)).toFunctor.obj
        (coherentEquivariantMap_at G.val Y.action
          ((torsorTotalSpace G.val).obj y1u.base) (y_u.base.base) sZ y1u.fiber) =
        (eqToHom (congrArg (fun V => Y.stack.val.obj ⟨op V⟩) hZbase)).toFunctor.obj
          ((α_slice.app ⟨op (y_u.base.base)⟩).toFunctor.obj valZ) := by
      rw [hval]
    exact (eqToIso hT) ≪≫ he1_val
  obtain ⟨eTot_u⟩ := equivariantRankLocus_rankPred_act_isoTot Y U gx
    y1u.base.base y2.base.base y1u.base.fiber y2.base.fiber y1u.fiber y2.fiber
    hZbase hU2 sZ hsZ sY hsY he1 heY
  let eTot : y1 ≅ y2 := ePush ≪≫ eTot_u
  have hPY := stackActionQuotient_isStack G.val Y.stack Y.action PY.1 PY.2.val PY.2.property
  obtain ⟨eQmap, _⟩ := StackOver.ofSliceMap_comparison hPZ.1 hPY.1 hPZ.2 hPY.2 sliceMap
  let fFun := (PZ.2.val.functor ⋙ stackActionQuotientTotalMap G.val f) ⋙ PY.2.val.inverse
  let inverseOver : PY.2.val.inverse ⋙ Pseudofunctor.CoGrothendieck.forget PY.1 ≅
      stackActionQuotientProjection G.val Y.action :=
    Functor.isoWhiskerLeft PY.2.val.inverse (eqToIso PY.2.property.symm) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight PY.2.val.counitIso (stackActionQuotientProjection G.val Y.action) ≪≫
      Functor.leftUnitor (stackActionQuotientProjection G.val Y.action)
  let overM : fFun ⋙ Pseudofunctor.CoGrothendieck.forget PY.1 ≅
      Pseudofunctor.CoGrothendieck.forget PZ.1 :=
    Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (PZ.2.val.functor ⋙ stackActionQuotientTotalMap G.val f) inverseOver ≪≫
      eqToIso ((Functor.assoc _ _ _).trans
        ((congrArg (PZ.2.val.functor ⋙ ·)
          (stackActionQuotientTotalMap_comp_projection G.val f)).trans
          PZ.2.property))
  let esMap : Pseudofunctor.CoGrothendieck.map sliceMap ≅ fFun :=
    Classical.choose (Classical.choose_spec (strongTrans_of_fibredFunctor hPY.1 fFun overM))
  let gx_ext : Y.toStackOver.X.toSchPseudofunctor.obj ⟨op W⟩ :=
    SliceExtension.mk U.hom gx
  have htotalY : (sliceExtensionTotalComparison Y.stack.val).obj ⟨W, gx_ext⟩ = ⟨U, gx⟩ := by
    rfl
  have hRY : (Pseudofunctor.CoGrothendieck.map jY).obj
      ((sliceExtensionTotalComparison Y.stack.val).obj ⟨W, gx_ext⟩) = tY := by
    rw [htotalY]
    rfl
  obtain ⟨eAtlasY, _⟩ := (StackOver.ofSlice_map_exists Y.stack.property.1 hPY.1
    Y.stack.property.2 hPY.2 jY).choose_spec
  have eAtlasY' : tY ≅ (sliceExtensionTotalComparison PY.1).obj
      ((Pseudofunctor.CoGrothendieck.map atlasY).obj ⟨W, gx_ext⟩) :=
    ((eAtlasY.app ⟨W, gx_ext⟩).trans (eqToIso hRY)).symm
  let eSlice : (sliceExtensionTotalComparison PY.1).obj
        ((Pseudofunctor.CoGrothendieck.map q).obj x') ≅
      (sliceExtensionTotalComparison PY.1).obj
        ((Pseudofunctor.CoGrothendieck.map atlasY).obj ⟨W, gx_ext⟩) :=
    eQmap.app x' ≪≫
    esMap.app x'_slice ≪≫
    PY.2.val.inverse.mapIso eTot ≪≫
    (PY.2.val.unitIso.app tY).symm ≪≫
    eAtlasY'
  have hEq := sliceExtensionTotalComparison_isEquivalence PY.1
  let eObj : (Pseudofunctor.CoGrothendieck.map q).obj x' ≅
      (Pseudofunctor.CoGrothendieck.map atlasY).obj ⟨W, gx_ext⟩ :=
    (Functor.FullyFaithful.ofFullyFaithful (sliceExtensionTotalComparison PY.1)).preimageIso eSlice
  obtain ⟨eIncl, heIncl⟩ := coherentActionUnderlyingMap_comparison_exists G.val
    Z.stack Z.action Y.stack Y.action f
  have hObjEq : (Pseudofunctor.CoGrothendieck.map α_slice).obj
      ((sliceExtensionTotalComparison Z.stack.val).obj ⟨W, z⟩) =
      (sliceExtensionTotalComparison Y.stack.val).obj
        ⟨W, SliceExtension.mk U.hom gx⟩ := by
    have h := sliceExtensionTotalComparison_map_mk α_slice U z₀
    rw [hz] at h
    exact h
  have hFzExists : Nonempty
      (((coherentActionUnderlyingMap G.val Z.stack Z.action Y.stack Y.action f).left.app
        ⟨op W⟩).toFunctor.obj z ≅ SliceExtension.mk U.hom gx) :=
    ofSlice_iso_fiber_of_total_eq Z.stack.property.1 Y.stack.property.1
      Z.stack.property.2 Y.stack.property.2 α_slice
      (coherentActionUnderlyingMap G.val Z.stack Z.action Y.stack Y.action f)
      eIncl heIncl z U.hom gx hObjEq
  obtain ⟨eFz⟩ := hFzExists
  have hFzEq : ((coherentActionUnderlyingMap G.val Z.stack Z.action
      Y.stack Y.action f).left.app ⟨op W⟩).toFunctor.obj z ≅ gx_ext := eFz
  let eFzTotal : (⟨W, ((coherentActionUnderlyingMap G.val Z.stack Z.action
      Y.stack Y.action f).left.app ⟨op W⟩).toFunctor.obj z⟩ :
        Y.toStackOver.X.toSchPseudofunctor.CoGrothendieck) ≅ ⟨W, gx_ext⟩ :=
    coGrothendieck_isoOfFibreIso (F := Y.toStackOver.X.toSchPseudofunctor) hFzEq
  let eTargetTotal := (Pseudofunctor.CoGrothendieck.map atlasY).mapIso eFzTotal
  let θ := eObj ≪≫ eTargetTotal.symm
  let fz := ((coherentActionUnderlyingMap G.val Z.stack Z.action
    Y.stack Y.action f).left.app ⟨op W⟩).toFunctor.obj z
  have θ' : (⟨W, (q.app ⟨op W⟩).toFunctor.obj ((atlasZ.app ⟨op W⟩).toFunctor.obj z)⟩ :
        (stackActionQuotient G.val Y.stack Y.action).X.toSchPseudofunctor.CoGrothendieck) ≅
      ⟨W, (atlasY.app ⟨op W⟩).toFunctor.obj fz⟩ := θ
  obtain ⟨a, ⟨eFinal⟩⟩ := fibre_iso_of_total_iso_same_base q
    ((atlasZ.app ⟨op W⟩).toFunctor.obj z)
    ((atlasY.app ⟨op W⟩).toFunctor.obj fz) θ'
  exact ⟨a, ⟨eFinal⟩⟩

/-- The atlas image of an equivariant map of affine equivariant stacks is isomorphic on the
action quotient to the image under the quotient map of an atlas image. -/
theorem exists_quotientMap_atlas_iso (Z Y : AffineEquivariantDMStack k r)
    (f : Z.action.action ⟶ Y.action.action) (W : Scheme.{u})
    (z : Z.toStackOver.X.toSchPseudofunctor.obj ⟨op W⟩) :
    ∃ a, Nonempty (((equivariantQuotientMap Z Y f).app ⟨op W⟩).toFunctor.obj a ≅
      ((stackActionQuotientAtlasMap Tgrp Y.stack Y.action).left.app ⟨op W⟩).toFunctor.obj
        (((coherentActionUnderlyingMap Tgrp Z.stack Z.action Y.stack Y.action f).left.app
          ⟨op W⟩).toFunctor.obj z)) :=
  exists_quotientMap_atlas_iso_generic
    (G := ⟨Tgrp, ⟨ULift (Fin r), inferInstance,
      ⟨(splitTorusOverSpecIso k (ULift (Fin r))).symm⟩⟩⟩) Z Y f W z

end HodgeAtoms.Stack
