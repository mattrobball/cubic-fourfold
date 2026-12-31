module

public import HodgeAtoms.Nodes.«def».bundle_geometry_total_stack_geography
import HodgeAtoms.Nodes.«def».section_elements_precomp.api
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.isom_space
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack_hom_t
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack_hom_t.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom
import Mathlib.AlgebraicGeometry.AffineSpace
import StacksFrontier.CategoryTheory.TwoFibreProduct.AsPullback
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.StandardSmooth
import TauCeti.AlgebraicGeometry.Sites.Big.Module
import TauCeti.AlgebraicGeometry.VectorBundle.OpenCover
import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.AffineSpace
import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.FunctorOfPoints
import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.Group

/-!
# Scheme-slice representation of vector bundle total stacks

Provides a pure-`Prop` theorem (`bundle_spaceRep`) exhibiting the 2-fibre product of a
`BundleTotalGeography` projection along any scheme `t : schemeStack T ⟶ X` as represented
by TauCeti's scheme total space `(totalSpaceScheme T).obj (E.pullback x)`.
-/

open CategoryTheory Bicategory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open Pseudofunctor.CoGrothendieck
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

local notation "Γₛ[" E "]" =>
  PresheafOfModules.presheaf (SheafOfModules.val (StackFiniteLocallyFreeModule.carrier E))
    ⋙ CategoryTheory.forget AddCommGrpCat

/-- A section stack with its projection, universal section, and representing equivalence.
These data suffice to identify its pullbacks to schemes. -/
public structure BundleTotalGeographyFields (X : StackInGroupoids.{u})
    (E : StackFiniteLocallyFreeModule X) where
  total : StackInGroupoids.{u}
  proj : StackInGroupoids.Hom total X
  /-- A universal section over the total stack, natural for every arrow of its big site. -/
  universal : ((map proj).op ⋙ Γₛ[E]).sections
  /-- The universal section identifies objects and arrows over the base with those of the
  category of elements. The comparison projects to `CoGrothendieck.map proj` by construction. -/
  represents :
    let P := Γₛ[E]
    let projection := (map proj).op
    let comparison : _ ⥤ P.Elements :=
      { obj := fun y => ⟨universal.1 y⟩
        map := fun f => ⟨projection.map f, universal.2 f⟩ }
    comparison.IsEquivalence

local notation "representationOf(" bundle ")" =>
  BundleTotalGeographyFields.mk (BundleTotalGeography.total bundle)
    (BundleTotalGeography.proj bundle) (BundleTotalGeography.universal bundle)
    (Eq.mp (congrArg CategoryTheory.Functor.IsEquivalence
        (sectionElementsPrecomp_def _ _ (BundleTotalGeography.universal bundle)))
      (BundleTotalGeography.represents bundle))

private lemma discreteHom_eq {α : Type u} {a b : α} (f g : Discrete.Hom a b) : f = g := by
  cases f; cases g; rfl

private def fiberHom {F : SchPseudofunctor.{u}} {S : Scheme.{u}}
    {y₁ y₂ : F.obj ⟨op S⟩} (f : y₁ ⟶ y₂) : (⟨S, y₁⟩ : ∫ᶜ F) ⟶ ⟨S, y₂⟩ :=
  ⟨𝟙 S, f ≫ (F.mapId ⟨op S⟩).inv.toNatTrans.app y₂⟩

attribute [local simp] PrelaxFunctor.map₂_eqToHom in
private lemma fiberHom_comp {F : SchPseudofunctor.{u}} {S : Scheme.{u}}
    {y₁ y₂ y₃ : F.obj ⟨op S⟩} (f : y₁ ⟶ y₂) (g : y₂ ⟶ y₃) :
    fiberHom (F := F) f ≫ fiberHom (F := F) g = fiberHom (F := F) (f ≫ g) := by
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ (by simp [fiberHom]) ?_
  have hnat : (F.mapId ⟨op S⟩).inv.toNatTrans.app y₂ ≫
      (F.map (𝟙 S).op.toLoc).toFunctor.map g = g ≫ (F.mapId ⟨op S⟩).inv.toNatTrans.app y₃ :=
    (((F.mapId ⟨op S⟩).inv.toNatTrans).naturality g).symm
  have h0 : (F.mapId ⟨op S⟩).inv.toNatTrans.app y₂ ≫
      (F.map (𝟙 S).op.toLoc).toFunctor.map (g ≫ (F.mapId ⟨op S⟩).inv.toNatTrans.app y₃) =
      g ≫ (F.mapId ⟨op S⟩).inv.toNatTrans.app y₃ ≫
        (F.map (𝟙 S).op.toLoc).toFunctor.map ((F.mapId ⟨op S⟩).inv.toNatTrans.app y₃) := by
    erw [CategoryTheory.Functor.map_comp, ← Category.assoc, hnat, Category.assoc]
    rfl
  have hid := Pseudofunctor.CoGrothendieck.Hom.congr (Category.comp_id (𝟙 (⟨S, y₃⟩ : ∫ᶜ F)))
  have hid' : (F.mapId ⟨op S⟩).inv.toNatTrans.app y₃ ≫
      (F.map (𝟙 S).op.toLoc).toFunctor.map ((F.mapId ⟨op S⟩).inv.toNatTrans.app y₃) ≫
        (F.mapComp (𝟙 S).op.toLoc (𝟙 S).op.toLoc).inv.toNatTrans.app y₃ =
      (F.mapId ⟨op S⟩).inv.toNatTrans.app y₃ ≫
        eqToHom (by simp [Category.comp_id]) := by
    simpa [categoryStruct_comp_fiber, categoryStruct_id_fiber, Category.assoc] using hid
  simp only [categoryStruct_comp_fiber, fiberHom]
  calc (f ≫ (F.mapId ⟨op S⟩).inv.toNatTrans.app y₂) ≫
        (F.map (𝟙 S).op.toLoc).toFunctor.map (g ≫ (F.mapId ⟨op S⟩).inv.toNatTrans.app y₃) ≫
          (F.mapComp (𝟙 S).op.toLoc (𝟙 S).op.toLoc).inv.toNatTrans.app y₃
      = f ≫ ((F.mapId ⟨op S⟩).inv.toNatTrans.app y₂ ≫
          (F.map (𝟙 S).op.toLoc).toFunctor.map (g ≫ (F.mapId ⟨op S⟩).inv.toNatTrans.app y₃)) ≫
            (F.mapComp (𝟙 S).op.toLoc (𝟙 S).op.toLoc).inv.toNatTrans.app y₃ := by
          erw [Category.assoc, Category.assoc]
    _ = f ≫ g ≫ ((F.mapId ⟨op S⟩).inv.toNatTrans.app y₃ ≫
          (F.map (𝟙 S).op.toLoc).toFunctor.map ((F.mapId ⟨op S⟩).inv.toNatTrans.app y₃) ≫
            (F.mapComp (𝟙 S).op.toLoc (𝟙 S).op.toLoc).inv.toNatTrans.app y₃) := by
          rw [h0]
          erw [Category.assoc, Category.assoc]
    _ = ((f ≫ g) ≫ (F.mapId ⟨op S⟩).inv.toNatTrans.app y₃) ≫ eqToHom _ := by
          rw [hid']
          erw [Category.assoc, Category.assoc]

private lemma fiberHom_injective {F : SchPseudofunctor.{u}} {S : Scheme.{u}}
    {y₁ y₂ : F.obj ⟨op S⟩} {f g : y₁ ⟶ y₂}
    (h : fiberHom (F := F) f = fiberHom (F := F) g) : f = g := by
  have hf := Pseudofunctor.CoGrothendieck.Hom.congr h
  have hf' : f ≫ (F.mapId ⟨op S⟩).inv.toNatTrans.app y₂ =
      g ≫ (F.mapId ⟨op S⟩).inv.toNatTrans.app y₂ := by
    simpa [fiberHom] using hf
  have : IsIso ((F.mapId ⟨op S⟩).inv.toNatTrans.app y₂) :=
    ((Cat.Hom.toNatIso (F.mapId ⟨op S⟩)).symm.app y₂).isIso_hom
  exact (cancel_mono ((F.mapId ⟨op S⟩).inv.toNatTrans.app y₂)).mp hf'

private lemma map_fiberHom {F G : SchPseudofunctor.{u}} (α : F ⟶ G) {S : Scheme.{u}}
    {y₁ y₂ : F.obj ⟨op S⟩} (f : y₁ ⟶ y₂) :
    (Pseudofunctor.CoGrothendieck.map α).map (fiberHom (F := F) f) =
      fiberHom (F := G) ((α.app ⟨op S⟩).toFunctor.map f) := by
  have hid := Pseudofunctor.CoGrothendieck.Hom.congr
    ((Pseudofunctor.CoGrothendieck.map α).map_id (⟨S, y₂⟩ : ∫ᶜ F))
  have hid' : (α.app ⟨op S⟩).toFunctor.map ((F.mapId ⟨op S⟩).inv.toNatTrans.app y₂) ≫
      (α.naturality (𝟙 S).op.toLoc).hom.toNatTrans.app y₂ =
      (G.mapId ⟨op S⟩).inv.toNatTrans.app ((α.app ⟨op S⟩).toFunctor.obj y₂) := by
    change (α.app ⟨op S⟩).toFunctor.map ((F.mapId ⟨op S⟩).inv.toNatTrans.app y₂) ≫
        (α.naturality (𝟙 S).op.toLoc).hom.toNatTrans.app y₂ =
        (G.mapId ⟨op S⟩).inv.toNatTrans.app ((α.app ⟨op S⟩).toFunctor.obj y₂) ≫ eqToHom rfl at hid
    simpa using hid
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
  simp only [map_map_fiber, fiberHom]
  erw [CategoryTheory.Functor.map_comp, Category.assoc, hid', eqToHom_refl, Category.comp_id]

private def pullHom {F : SchPseudofunctor.{u}} {S' S : Scheme.{u}}
    (u : S' ⟶ S) (y : F.obj ⟨op S⟩) :
    (⟨S', (F.map u.op.toLoc).toFunctor.obj y⟩ : ∫ᶜ F) ⟶ ⟨S, y⟩ :=
  ⟨u, 𝟙 _⟩

private lemma hom_eq_fiberHom_comp_pullHom {F : SchPseudofunctor.{u}} {a b : ∫ᶜ F}
    (φ : a ⟶ b) :
    φ = fiberHom (F := F) φ.fiber ≫ pullHom (F := F) φ.base b.fiber := by
  symm
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ (by simp [fiberHom, pullHom]) ?_
  have hid := Pseudofunctor.CoGrothendieck.Hom.congr
    (Category.id_comp (pullHom (F := F) φ.base b.fiber))
  simp only [categoryStruct_comp_fiber, fiberHom, pullHom]
  simpa [pullHom, categoryStruct_comp_fiber, categoryStruct_id_fiber, Category.assoc] using
    congrArg (φ.fiber ≫ ·) hid

private lemma map_pullHom {F G : SchPseudofunctor.{u}} (α : F ⟶ G) {S' S : Scheme.{u}}
    (u : S' ⟶ S) (y : F.obj ⟨op S⟩) :
    (Pseudofunctor.CoGrothendieck.map α).map (pullHom (F := F) u y) =
      fiberHom (F := G) ((α.naturality u.op.toLoc).hom.toNatTrans.app y) ≫
        pullHom (F := G) u ((α.app ⟨op S⟩).toFunctor.obj y) := by
  have h := hom_eq_fiberHom_comp_pullHom ((Pseudofunctor.CoGrothendieck.map α).map (pullHom u y))
  have hfib : ((Pseudofunctor.CoGrothendieck.map α).map (pullHom u y)).fiber =
      (α.naturality u.op.toLoc).hom.toNatTrans.app y := by
    simp [pullHom, CategoryTheory.Functor.map_id]
    rfl
  exact h.trans (by rw [hfib]; rfl)

private lemma pullHom_comp_fiberHom {F : SchPseudofunctor.{u}} {S' S : Scheme.{u}}
    (u : S' ⟶ S) {y₁ y₂ : F.obj ⟨op S⟩} (k : y₁ ⟶ y₂) :
    pullHom (F := F) u y₁ ≫ fiberHom (F := F) k =
      fiberHom (F := F) ((F.map u.op.toLoc).toFunctor.map k) ≫ pullHom (F := F) u y₂ := by
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ (by simp [pullHom, fiberHom]) ?_
  have hidR := Pseudofunctor.CoGrothendieck.Hom.congr (Category.comp_id (pullHom (F := F) u y₂))
  have hidL := Pseudofunctor.CoGrothendieck.Hom.congr (Category.id_comp (pullHom (F := F) u y₂))
  have h1 : (pullHom (F := F) u y₁ ≫ fiberHom (F := F) k).fiber =
      (F.map u.op.toLoc).toFunctor.map k ≫
        ((pullHom (F := F) u y₂ ≫ 𝟙 (⟨S, y₂⟩ : ∫ᶜ F)).fiber) := by
    simp [categoryStruct_comp_fiber, categoryStruct_id_fiber, pullHom, fiberHom,
      CategoryTheory.Functor.map_comp, Category.assoc]
  have h2 : (fiberHom (F := F) ((F.map u.op.toLoc).toFunctor.map k) ≫ pullHom (F := F) u y₂).fiber =
      (F.map u.op.toLoc).toFunctor.map k ≫
        ((𝟙 (⟨S', (F.map u.op.toLoc).toFunctor.obj y₂⟩ : ∫ᶜ F) ≫ pullHom (F := F) u y₂).fiber) := by
    simp [categoryStruct_comp_fiber, categoryStruct_id_fiber, pullHom, fiberHom, Category.assoc]
  rw [h1, h2, hidR, hidL]
  simp only [pullHom, Category.id_comp]
  erw [Category.assoc, eqToHom_trans]
  rfl

private theorem unitHomEquivTop_totalSpaceHomEquiv_comp {B : Scheme.{u}}
    (F : FiniteLocallyFreeSheaf B) {T' T : Over B} (g : T' ⟶ T)
    (t : T ⟶ (MorphismProperty.Over.forget _ _ B).obj ((totalSpaceScheme B).obj F)) :
    AlgebraicGeometry.Scheme.Modules.unitHomEquivTop
        ((Scheme.Modules.pullback T'.hom).obj F.obj)
        (totalSpaceHomEquiv F T' (g ≫ t)) =
      Scheme.Modules.bigSectionsRestrict F.obj g
        (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop
          ((Scheme.Modules.pullback T.hom).obj F.obj)
          (totalSpaceHomEquiv F T t)) := by
  rw [totalSpaceHomEquiv_comp, Scheme.Modules.bigSectionsRestrict_apply]
  erw [Scheme.Modules.unitHomEquivTop_apply]
  change (((Scheme.Modules.pullbackComp g.left T.hom).hom.app F.obj ≫
      (Scheme.Modules.pullbackCongr (Over.w g)).hom.app F.obj).app ⊤)
    ((((Scheme.Modules.pullback g.left).map (totalSpaceHomEquiv F T t)).app ⊤)
      (((Scheme.Modules.pullbackObjUnitIso g.left).inv.app ⊤) (1 : Γ(T'.left, ⊤)))) = _
  congr 1
  have hn := Scheme.Hom.pullbackSections_naturality g.left (𝟙_ T.left.Modules) ⊤
    (totalSpaceHomEquiv F T t) (1 : Γ(T.left, ⊤))
  rw [← Scheme.Hom.pullbackObjUnitIso_inv_app_one g.left] at hn
  erw [Scheme.Modules.unitHomEquivTop_apply]
  exact hn

private noncomputable def bundleChart {X : StackInGroupoids.{u}}
    {E : StackFiniteLocallyFreeModule X}
    (bundle : BundleTotalGeographyFields X E)
    (x : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor)
    (y : Pseudofunctor.CoGrothendieck bundle.total.toSchPseudofunctor)
    (a : (Pseudofunctor.CoGrothendieck.map bundle.proj).obj y ⟶ x) :
    Over.mk a.base ⟶
      (MorphismProperty.Over.forget _ _ x.base).obj
        ((totalSpaceScheme x.base).obj (E.pullback x)) :=
  let s := ((E.pullbackIso x).hom.app (op (Over.mk a))).hom (bundle.universal.1 (op y))
  let M := (Scheme.Modules.pullback a.base).obj (E.pullback x).obj
  (totalSpaceHomEquiv (E.pullback x) (Over.mk a.base)).symm
    ((AlgebraicGeometry.Scheme.Modules.unitHomEquivTop M).symm s)

private lemma unitHomEquivTop_totalSpaceHomEquiv_bundleChart
    {X : StackInGroupoids.{u}}
    {E : StackFiniteLocallyFreeModule X}
    (bundle : BundleTotalGeographyFields X E)
    (x : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor)
    (y : Pseudofunctor.CoGrothendieck bundle.total.toSchPseudofunctor)
    (a : (Pseudofunctor.CoGrothendieck.map bundle.proj).obj y ⟶ x) :
    AlgebraicGeometry.Scheme.Modules.unitHomEquivTop
        ((Scheme.Modules.pullback a.base).obj (E.pullback x).obj)
        (totalSpaceHomEquiv (E.pullback x) (Over.mk a.base) (bundleChart bundle x y a)) =
      ((E.pullbackIso x).hom.app (op (Over.mk a))).hom (bundle.universal.1 (op y)) := by
  dsimp only [bundleChart]
  erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

private lemma bundleChart_natural {X : StackInGroupoids.{u}}
    {E : StackFiniteLocallyFreeModule X}
    (bundle : BundleTotalGeographyFields X E)
    (x : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor)
    {y₁ y₂ : Pseudofunctor.CoGrothendieck bundle.total.toSchPseudofunctor}
    (a₁ : (Pseudofunctor.CoGrothendieck.map bundle.proj).obj y₁ ⟶ x)
    (a₂ : (Pseudofunctor.CoGrothendieck.map bundle.proj).obj y₂ ⟶ x)
    (β : y₁ ⟶ y₂) (hβ : (Pseudofunctor.CoGrothendieck.map bundle.proj).map β ≫ a₂ = a₁) :
    Over.homMk β.base (by simpa [Over.mk_hom] using congrArg Hom.base hβ) ≫
        bundleChart bundle x y₂ a₂ = bundleChart bundle x y₁ a₁ := by
  let gOver : Over.mk a₁.base ⟶ Over.mk a₂.base :=
    Over.homMk β.base (by simpa [Over.mk_hom] using congrArg Hom.base hβ)
  apply (totalSpaceHomEquiv (E.pullback x) (Over.mk a₁.base)).injective
  apply (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop
    ((Scheme.Modules.pullback a₁.base).obj (E.pullback x).obj)).injective
  have hcomp := unitHomEquivTop_totalSpaceHomEquiv_comp (E.pullback x) gOver (bundleChart bundle x y₂ a₂)
  refine hcomp.trans ?_
  erw [unitHomEquivTop_totalSpaceHomEquiv_bundleChart, unitHomEquivTop_totalSpaceHomEquiv_bundleChart]
  let hOver : Over.mk a₁ ⟶ Over.mk a₂ := Over.homMk ((map bundle.proj).map β) hβ
  have hnat := (E.pullbackIso x).hom.naturality hOver.op
  have hnat_app := congrArg (fun φ => φ.hom (bundle.universal.1 (op y₂))) hnat
  have huniv : (PresheafOfModules.presheaf E.carrier.val ⋙
      CategoryTheory.forget AddCommGrpCat).map ((map bundle.proj).map β).op
        (bundle.universal.1 (op y₂)) = bundle.universal.1 (op y₁) :=
    bundle.universal.2 β.op
  exact hnat_app.symm.trans (congrArg ((E.pullbackIso x).hom.app (op (Over.mk a₁))).hom huniv)

private lemma bundleChart_sec_eq_of_eq {X : StackInGroupoids.{u}}
    {E : StackFiniteLocallyFreeModule X}
    (bundle : BundleTotalGeographyFields X E)
    (x : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor)
    {y₁ y₂ : Pseudofunctor.CoGrothendieck bundle.total.toSchPseudofunctor}
    (a₁ : (Pseudofunctor.CoGrothendieck.map bundle.proj).obj y₁ ⟶ x)
    (a₂ : (Pseudofunctor.CoGrothendieck.map bundle.proj).obj y₂ ⟶ x)
    (φ : (Pseudofunctor.CoGrothendieck.map bundle.proj).obj y₁ ⟶
      (Pseudofunctor.CoGrothendieck.map bundle.proj).obj y₂)
    (hφ : φ ≫ a₂ = a₁)
    (hchart : Over.homMk φ.base (by simpa [Over.mk_hom] using congrArg Hom.base hφ) ≫
        bundleChart bundle x y₂ a₂ = bundleChart bundle x y₁ a₁) :
    (PresheafOfModules.presheaf E.carrier.val ⋙
      CategoryTheory.forget AddCommGrpCat).map φ.op (bundle.universal.1 (op y₂)) =
      bundle.universal.1 (op y₁) := by
  let gOver : Over.mk a₁.base ⟶ Over.mk a₂.base :=
    Over.homMk φ.base (by simpa [Over.mk_hom] using congrArg Hom.base hφ)
  have hcomp := unitHomEquivTop_totalSpaceHomEquiv_comp (E.pullback x) gOver (bundleChart bundle x y₂ a₂)
  have h1 := hcomp.symm.trans (congrArg (fun τ =>
    AlgebraicGeometry.Scheme.Modules.unitHomEquivTop
      ((Scheme.Modules.pullback a₁.base).obj (E.pullback x).obj)
      (totalSpaceHomEquiv (E.pullback x) (Over.mk a₁.base) τ)) hchart)
  erw [unitHomEquivTop_totalSpaceHomEquiv_bundleChart, unitHomEquivTop_totalSpaceHomEquiv_bundleChart] at h1
  let hOver : Over.mk a₁ ⟶ Over.mk a₂ := Over.homMk φ hφ
  have hnat := congrArg (fun τ => τ.hom (bundle.universal.1 (op y₂)))
    ((E.pullbackIso x).hom.naturality hOver.op)
  have h2 : ((E.pullbackIso x).hom.app (op (Over.mk a₁))).hom
      ((PresheafOfModules.presheaf E.carrier.val ⋙
        CategoryTheory.forget AddCommGrpCat).map φ.op (bundle.universal.1 (op y₂))) =
      ((E.pullbackIso x).hom.app (op (Over.mk a₁))).hom (bundle.universal.1 (op y₁)) :=
    hnat.trans h1
  have hinv := congrArg ((E.pullbackIso x).inv.app (op (Over.mk a₁))).hom h2
  have hcancel : ∀ v, ((E.pullbackIso x).inv.app (op (Over.mk a₁))).hom
      (((E.pullbackIso x).hom.app (op (Over.mk a₁))).hom v) = v := fun v => by
    have happ : (E.pullbackIso x).hom.app (op (Over.mk a₁)) ≫
        (E.pullbackIso x).inv.app (op (Over.mk a₁)) = 𝟙 _ :=
      congrArg (fun τ => τ.app (op (Over.mk a₁))) (E.pullbackIso x).hom_inv_id
    exact congrArg (fun φ => φ.hom v) happ
  exact (hcancel _).symm.trans (hinv.trans (hcancel _))

private noncomputable def bundleTotalOver {X : StackInGroupoids.{u}}
    (E : StackFiniteLocallyFreeModule X)
    (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) X) : Over T :=
  (MorphismProperty.Over.forget _ _ T).obj
    ((totalSpaceScheme T).obj (E.pullback ⟨T, (t.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩⟩))

private def bundleAOf {X : StackInGroupoids.{u}}
    {E : StackFiniteLocallyFreeModule X}
    (bundle : BundleTotalGeographyFields X E)
    (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) X)
    (b : Scheme.{u}ᵒᵖ)
    (z : CategoricalPullback (bundle.proj.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor) :
    (Pseudofunctor.CoGrothendieck.map bundle.proj).obj ⟨b.unop, z.fst⟩ ⟶
      ⟨T, (t.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩⟩ :=
  fiberHom (F := X.toSchPseudofunctor) z.iso.hom ≫
    (Pseudofunctor.CoGrothendieck.map t).map (schemeStackHomT b.unop z.snd.down.as)

private theorem bundlePsi_map_eq {X : StackInGroupoids.{u}}
    {E : StackFiniteLocallyFreeModule X}
    (bundle : BundleTotalGeographyFields X E)
    (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) X)
    (b : Scheme.{u}ᵒᵖ)
    {z₁ z₂ : CategoricalPullback (bundle.proj.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor}
    (α : z₁ ⟶ z₂) :
    let x : ∫ᶜ X.toSchPseudofunctor := ⟨T, (t.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩⟩
    (bundleChart bundle x ⟨b.unop, z₁.fst⟩ (bundleAOf bundle T t b z₁)).left =
      (bundleChart bundle x ⟨b.unop, z₂.fst⟩ (bundleAOf bundle T t b z₂)).left := by
  intro x
  let β : (⟨b.unop, z₁.fst⟩ : ∫ᶜ bundle.total.toSchPseudofunctor) ⟶ ⟨b.unop, z₂.fst⟩ :=
    fiberHom (F := bundle.total.toSchPseudofunctor) α.fst
  have hβ : (map bundle.proj).map β ≫ bundleAOf bundle T t b z₂ =
      bundleAOf bundle T t b z₁ := by
    have h1 : (map bundle.proj).map β ≫ fiberHom (F := X.toSchPseudofunctor) z₂.iso.hom =
        fiberHom (F := X.toSchPseudofunctor) z₁.iso.hom ≫
          (map t).map (fiberHom (F := (schemeStack T).toSchPseudofunctor) α.snd) := by
      dsimp only [β]
      erw [map_fiberHom, map_fiberHom, fiberHom_comp, fiberHom_comp, α.w]
    have h2 : fiberHom (F := (schemeStack T).toSchPseudofunctor) α.snd ≫
        schemeStackHomT b.unop z₂.snd.down.as = schemeStackHomT b.unop z₁.snd.down.as := by
      have hsnd : z₁.snd.down.as = z₂.snd.down.as := Discrete.eq_of_hom α.snd
      refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ ?_ ?_
      · erw [categoryStruct_comp_base, schemeStackHomT_base, schemeStackHomT_base]
        change 𝟙 b.unop ≫ z₂.snd.down.as = z₁.snd.down.as
        rw [Category.id_comp, hsnd]
      · exact discreteHom_eq _ _
    dsimp only [bundleAOf]
    erw [← Category.assoc, h1, Category.assoc, ← CategoryTheory.Functor.map_comp, h2]
    rfl
  have hnat := congrArg Over.Hom.left
    (bundleChart_natural bundle x (bundleAOf bundle T t b z₁) (bundleAOf bundle T t b z₂) β hβ)
  exact hnat.symm.trans (Category.id_comp _)

private noncomputable def bundlePsi {X : StackInGroupoids.{u}}
    {E : StackFiniteLocallyFreeModule X}
    (bundle : BundleTotalGeographyFields X E)
    (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) X)
    (b : Scheme.{u}ᵒᵖ) :
    CategoricalPullback (bundle.proj.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor ⥤
      (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
        (yoneda.obj (bundleTotalOver E T t).left)).obj ⟨b⟩ :=
  let x : ∫ᶜ X.toSchPseudofunctor := ⟨T, (t.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩⟩
  { obj := fun z => ⟨⟨(bundleChart bundle x ⟨b.unop, z.fst⟩ (bundleAOf bundle T t b z)).left⟩⟩
    map := fun α => ⟨bundlePsi_map_eq bundle T t b α⟩
    map_id := fun _ => discreteHom_eq _ _
    map_comp := fun _ _ => discreteHom_eq _ _ }

private lemma bundlePsi_faithful {X : StackInGroupoids.{u}}
    {E : StackFiniteLocallyFreeModule X}
    (bundle : BundleTotalGeographyFields X E)
    (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) X)
    (b : Scheme.{u}ᵒᵖ) :
    (bundlePsi bundle T t b).Faithful := by
  let G := bundle.total.toSchPseudofunctor
  let P := PresheafOfModules.presheaf (SheafOfModules.val E.carrier) ⋙
    CategoryTheory.forget AddCommGrpCat
  let comparison : (∫ᶜ G)ᵒᵖ ⥤ P.Elements :=
    { obj := fun y => ⟨bundle.universal.1 y⟩
      map := fun f => ⟨(map bundle.proj).op.map f, bundle.universal.2 f⟩ }
  have hCompEq : comparison.IsEquivalence := bundle.represents
  refine ⟨fun {z₁ z₂} α₁ α₂ _ => ?_⟩
  apply CategoricalPullback.hom_ext
  · let β₁ : (⟨b.unop, z₁.fst⟩ : ∫ᶜ G) ⟶ ⟨b.unop, z₂.fst⟩ := fiberHom (F := G) α₁.fst
    let β₂ : (⟨b.unop, z₁.fst⟩ : ∫ᶜ G) ⟶ ⟨b.unop, z₂.fst⟩ := fiberHom (F := G) α₂.fst
    have hsnd : α₁.snd = α₂.snd := discreteHom_eq _ _
    have hproj : (bundle.proj.app ⟨b⟩).toFunctor.map α₁.fst =
        (bundle.proj.app ⟨b⟩).toFunctor.map α₂.fst := by
      apply (cancel_mono z₂.iso.hom).mp
      rw [α₁.w, α₂.w, hsnd]
    have hmap : (map bundle.proj).map β₁ = (map bundle.proj).map β₂ := by
      dsimp only [β₁, β₂]
      rw [map_fiberHom, map_fiberHom, hproj]
    have hcomp : comparison.map β₁.op = comparison.map β₂.op :=
      CategoryTheory.Functor.Elements.Hom.ext (congrArg Quiver.Hom.op hmap)
    exact fiberHom_injective (Quiver.Hom.op_inj (comparison.map_injective hcomp))
  · exact discreteHom_eq _ _

private lemma bundlePsi_full {X : StackInGroupoids.{u}}
    {E : StackFiniteLocallyFreeModule X}
    (bundle : BundleTotalGeographyFields X E)
    (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) X)
    (b : Scheme.{u}ᵒᵖ) :
    (bundlePsi bundle T t b).Full := by
  let x : ∫ᶜ X.toSchPseudofunctor := ⟨T, (t.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩⟩
  let YObj := (MorphismProperty.Over.forget _ _ x.base).obj ((totalSpaceScheme x.base).obj (E.pullback x))
  let π := YObj.hom
  let F := X.toSchPseudofunctor
  let G := bundle.total.toSchPseudofunctor
  let P := PresheafOfModules.presheaf (SheafOfModules.val E.carrier) ⋙
    CategoryTheory.forget AddCommGrpCat
  let comparison : (∫ᶜ G)ᵒᵖ ⥤ P.Elements :=
    { obj := fun y => ⟨bundle.universal.1 y⟩
      map := fun f => ⟨(map bundle.proj).op.map f, bundle.universal.2 f⟩ }
  have hCompEq : comparison.IsEquivalence := bundle.represents
  refine ⟨fun {z₁ z₂} γ => ?_⟩
  have hq : (bundleChart bundle x ⟨b.unop, z₁.fst⟩ (bundleAOf bundle T t b z₁)).left =
      (bundleChart bundle x ⟨b.unop, z₂.fst⟩ (bundleAOf bundle T t b z₂)).left :=
    Discrete.eq_of_hom γ
  have hf : z₁.snd.down.as = z₂.snd.down.as := by
    have h1 : (bundleChart bundle x ⟨b.unop, z₁.fst⟩ (bundleAOf bundle T t b z₁)).left ≫ π =
        (bundleAOf bundle T t b z₁).base := Over.w _
    have h2 : (bundleChart bundle x ⟨b.unop, z₂.fst⟩ (bundleAOf bundle T t b z₂)).left ≫ π =
        (bundleAOf bundle T t b z₂).base := Over.w _
    have hb1 : (bundleAOf bundle T t b z₁).base = z₁.snd.down.as := by
      dsimp only [bundleAOf]
      erw [categoryStruct_comp_base, map_map_base, schemeStackHomT_base]
      exact Category.id_comp _
    have hb2 : (bundleAOf bundle T t b z₂).base = z₂.snd.down.as := by
      dsimp only [bundleAOf]
      erw [categoryStruct_comp_base, map_map_base, schemeStackHomT_base]
      exact Category.id_comp _
    exact hb1.symm.trans (h1.symm.trans ((congrArg (· ≫ π) hq).trans (h2.trans hb2)))
  have hsnd : z₁.snd = z₂.snd := ULift.ext (Discrete.ext hf)
  let φ_fib : (bundle.proj.app ⟨b⟩).toFunctor.obj z₁.fst ⟶
      (bundle.proj.app ⟨b⟩).toFunctor.obj z₂.fst :=
    z₁.iso.hom ≫ (t.app ⟨b⟩).toFunctor.map (eqToHom hsnd) ≫ z₂.iso.inv
  let φ : (map bundle.proj).obj ⟨b.unop, z₁.fst⟩ ⟶ (map bundle.proj).obj ⟨b.unop, z₂.fst⟩ :=
    fiberHom (F := F) φ_fib
  have hφ_comm : φ ≫ bundleAOf bundle T t b z₂ = bundleAOf bundle T t b z₁ := by
    have h1 : φ ≫ fiberHom (F := F) z₂.iso.hom =
        fiberHom (F := F) z₁.iso.hom ≫
          (map t).map (fiberHom (F := (schemeStack T).toSchPseudofunctor) (eqToHom hsnd)) := by
      dsimp only [φ]
      erw [map_fiberHom, fiberHom_comp, fiberHom_comp]
      congr 1
      simp [φ_fib]
    have h2 : fiberHom (F := (schemeStack T).toSchPseudofunctor) (eqToHom hsnd) ≫
        schemeStackHomT b.unop z₂.snd.down.as = schemeStackHomT b.unop z₁.snd.down.as := by
      refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ ?_ ?_
      · erw [categoryStruct_comp_base, schemeStackHomT_base, schemeStackHomT_base]
        change 𝟙 b.unop ≫ z₂.snd.down.as = z₁.snd.down.as
        rw [Category.id_comp, hf]
      · exact discreteHom_eq _ _
    dsimp only [bundleAOf]
    erw [← Category.assoc, h1, Category.assoc, ← CategoryTheory.Functor.map_comp, h2]
    rfl
  have hOver_chart : Over.homMk φ.base (by simpa [Over.mk_hom] using congrArg Hom.base hφ_comm) ≫
      bundleChart bundle x ⟨b.unop, z₂.fst⟩ (bundleAOf bundle T t b z₂) =
      bundleChart bundle x ⟨b.unop, z₁.fst⟩ (bundleAOf bundle T t b z₁) := by
    apply Over.OverMorphism.ext
    change 𝟙 b.unop ≫ (bundleChart bundle x ⟨b.unop, z₂.fst⟩ (bundleAOf bundle T t b z₂)).left = _
    exact (Category.id_comp _).trans hq.symm
  have hsec_eq := bundleChart_sec_eq_of_eq bundle x (bundleAOf bundle T t b z₁)
    (bundleAOf bundle T t b z₂) φ hφ_comm hOver_chart
  let eHom : comparison.obj (op ⟨b.unop, z₂.fst⟩) ⟶ comparison.obj (op ⟨b.unop, z₁.fst⟩) :=
    ⟨φ.op, hsec_eq⟩
  let β : (⟨b.unop, z₁.fst⟩ : ∫ᶜ G) ⟶ ⟨b.unop, z₂.fst⟩ := (comparison.preimage eHom).unop
  have hβ_map : (map bundle.proj).map β = φ :=
    Quiver.Hom.op_inj (congrArg (·.1) (comparison.map_preimage eHom))
  have hβ_base : β.base = 𝟙 b.unop := congrArg Hom.base hβ_map
  let α_fst : z₁.fst ⟶ z₂.fst :=
    β.fiber ≫ eqToHom (by rw [hβ_base]; rfl) ≫ (G.mapId ⟨b⟩).hom.toNatTrans.app z₂.fst
  have hβ_eq : β = fiberHom (F := G) α_fst := by
    refine Pseudofunctor.CoGrothendieck.Hom.ext β (fiberHom (F := G) α_fst) hβ_base ?_
    dsimp only [α_fst, fiberHom]
    have hinv := Cat.Hom.hom_inv_id_toNatTrans_app (G.mapId ⟨b⟩) z₂.fst
    erw [Category.assoc, Category.assoc, Category.assoc,
      ← Category.assoc ((G.mapId ⟨b⟩).hom.toNatTrans.app z₂.fst),
      hinv, Category.id_comp, eqToHom_trans, eqToHom_refl, Category.comp_id]
  have hα_proj : (bundle.proj.app ⟨b⟩).toFunctor.map α_fst = φ_fib := by
    apply fiberHom_injective (F := F)
    rw [← map_fiberHom bundle.proj α_fst, ← hβ_eq]
    exact hβ_map
  refine ⟨⟨α_fst, eqToHom hsnd, ?_⟩, discreteHom_eq _ _⟩
  rw [hα_proj]
  simp [φ_fib]

private lemma bundlePsi_essSurj {X : StackInGroupoids.{u}}
    {E : StackFiniteLocallyFreeModule X}
    (bundle : BundleTotalGeographyFields X E)
    (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) X)
    (b : Scheme.{u}ᵒᵖ) :
    (bundlePsi bundle T t b).EssSurj := by
  let x : ∫ᶜ X.toSchPseudofunctor := ⟨T, (t.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩⟩
  let YObj := (MorphismProperty.Over.forget _ _ x.base).obj ((totalSpaceScheme x.base).obj (E.pullback x))
  let Y := YObj.left
  let π := YObj.hom
  let F := X.toSchPseudofunctor
  let G := bundle.total.toSchPseudofunctor
  let P := PresheafOfModules.presheaf (SheafOfModules.val E.carrier) ⋙
    CategoryTheory.forget AddCommGrpCat
  let comparison : (∫ᶜ G)ᵒᵖ ⥤ P.Elements :=
    { obj := fun y => ⟨bundle.universal.1 y⟩
      map := fun f => ⟨(map bundle.proj).op.map f, bundle.universal.2 f⟩ }
  have hCompEq : comparison.IsEquivalence := bundle.represents
  refine ⟨fun qObj => ?_⟩
  let q : b.unop ⟶ Y := qObj.down.as
  let f : b.unop ⟶ T := q ≫ π
  let a_f : (map t).obj ⟨b.unop, ⟨⟨f⟩⟩⟩ ⟶ x := (map t).map (schemeStackHomT b.unop f)
  let qOver : Over.mk a_f.base ⟶ YObj := Over.homMk q (by
    erw [map_map_base, schemeStackHomT_base]; rfl)
  let M_f := (Scheme.Modules.pullback a_f.base).obj (E.pullback x).obj
  let s_f : P.obj (op ((map t).obj ⟨b.unop, ⟨⟨f⟩⟩⟩)) :=
    ((E.pullbackIso x).inv.app (op (Over.mk a_f))).hom
      (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop M_f
        (totalSpaceHomEquiv (E.pullback x) (Over.mk a_f.base) qOver))
  let el : P.Elements := Functor.elementsMk P (op ((map t).obj ⟨b.unop, ⟨⟨f⟩⟩⟩)) s_f
  let y0 : ∫ᶜ G := (comparison.objPreimage el).unop
  let γ : comparison.obj (op y0) ≅ el := comparison.objObjPreimageIso el
  let δ : (map t).obj ⟨b.unop, ⟨⟨f⟩⟩⟩ ⟶ (map bundle.proj).obj y0 := γ.hom.1.unop
  let y_fib : G.obj ⟨b⟩ := (G.map δ.base.op.toLoc).toFunctor.obj y0.fiber
  let y1 : ∫ᶜ G := ⟨b.unop, y_fib⟩
  let β_pull : y1 ⟶ y0 := pullHom (F := G) δ.base y0.fiber
  let e_nat : (bundle.proj.app ⟨b⟩).toFunctor.obj y_fib ≅
      (F.map δ.base.op.toLoc).toFunctor.obj ((bundle.proj.app ⟨op y0.base⟩).toFunctor.obj y0.fiber) :=
    (Cat.Hom.toNatIso (bundle.proj.naturality δ.base.op.toLoc)).app y0.fiber
  have hδ_iso : IsIso δ.fiber := (X.isGroupoid b.unop).all_isIso δ.fiber
  let δ_fib_iso : (t.app ⟨b⟩).toFunctor.obj ⟨⟨f⟩⟩ ≅
      (F.map δ.base.op.toLoc).toFunctor.obj ((bundle.proj.app ⟨op y0.base⟩).toFunctor.obj y0.fiber) :=
    @asIso _ _ _ _ δ.fiber hδ_iso
  let z : CategoricalPullback (bundle.proj.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
    { fst := y_fib
      snd := ⟨⟨f⟩⟩
      iso := e_nat ≪≫ δ_fib_iso.symm }
  have hcomm_δ : (map bundle.proj).map β_pull = fiberHom (F := F) z.iso.hom ≫ δ := by
    rw [hom_eq_fiberHom_comp_pullHom δ]
    erw [← Category.assoc, map_pullHom, fiberHom_comp]
    congr 2
    have hcancel : (e_nat ≪≫ δ_fib_iso.symm).hom ≫ δ.fiber = e_nat.hom := by
      erw [Iso.trans_hom, Category.assoc]
      exact (congrArg (e_nat.hom ≫ ·) (@IsIso.inv_hom_id _ _ _ _ δ.fiber hδ_iso)).trans
        (Category.comp_id _)
    exact hcancel.symm
  have hsec_z : bundle.universal.1 (op y1) = P.map (fiberHom (F := F) z.iso.hom).op s_f := by
    have h1 : bundle.universal.1 (op y1) =
        P.map ((map bundle.proj).map β_pull).op (bundle.universal.1 (op y0)) :=
      (bundle.universal.2 β_pull.op).symm
    have h2 : P.map δ.op (bundle.universal.1 (op y0)) = s_f := γ.hom.2
    rw [h1, hcomm_δ]
    erw [op_comp, CategoryTheory.Functor.map_comp]
    exact congrArg (P.map (fiberHom (F := F) z.iso.hom).op) h2
  have hchart_eq : (bundleChart bundle x y1 (bundleAOf bundle T t b z)).left = q := by
    let hOver : Over.mk (bundleAOf bundle T t b z) ⟶ Over.mk a_f :=
      Over.homMk (fiberHom (F := F) z.iso.hom) rfl
    have hnat := congrArg (fun τ => τ.hom s_f) ((E.pullbackIso x).hom.naturality hOver.op)
    have h_iso_s : ((E.pullbackIso x).hom.app (op (Over.mk a_f))).hom s_f =
        AlgebraicGeometry.Scheme.Modules.unitHomEquivTop M_f
          (totalSpaceHomEquiv (E.pullback x) (Over.mk a_f.base) qOver) := by
      have happ : (E.pullbackIso x).inv.app (op (Over.mk a_f)) ≫
          (E.pullbackIso x).hom.app (op (Over.mk a_f)) = 𝟙 _ :=
        congrArg (fun τ => τ.app (op (Over.mk a_f))) (E.pullbackIso x).inv_hom_id
      exact congrArg (fun φ => φ.hom
        (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop M_f
          (totalSpaceHomEquiv (E.pullback x) (Over.mk a_f.base) qOver))) happ
    let gId : Over.mk (bundleAOf bundle T t b z).base ⟶ Over.mk a_f.base :=
      Over.homMk (𝟙 b.unop) (Category.id_comp a_f.base)
    have hchart_over : gId ≫ qOver = bundleChart bundle x y1 (bundleAOf bundle T t b z) := by
      apply (totalSpaceHomEquiv (E.pullback x) (Over.mk (bundleAOf bundle T t b z).base)).injective
      apply (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop
        ((Scheme.Modules.pullback (bundleAOf bundle T t b z).base).obj (E.pullback x).obj)).injective
      refine (unitHomEquivTop_totalSpaceHomEquiv_comp (E.pullback x) gId qOver).trans ?_
      refine (congrArg (Scheme.Modules.bigSectionsRestrict (E.pullback x).obj gId) h_iso_s.symm).trans ?_
      refine hnat.symm.trans ?_
      refine (congrArg ((E.pullbackIso x).hom.app (op (Over.mk (bundleAOf bundle T t b z)))).hom hsec_z.symm).trans ?_
      exact (unitHomEquivTop_totalSpaceHomEquiv_bundleChart bundle x y1 (bundleAOf bundle T t b z)).symm
    have hl := congrArg Over.Hom.left hchart_over
    exact hl.symm.trans (Category.id_comp q)
  exact ⟨z, ⟨⟨⟨hchart_eq⟩, ⟨hchart_eq.symm⟩, discreteHom_eq _ _, discreteHom_eq _ _⟩⟩⟩

private lemma bundlePsi_isEquivalence {X : StackInGroupoids.{u}}
    {E : StackFiniteLocallyFreeModule X}
    (bundle : BundleTotalGeographyFields X E)
    (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) X)
    (b : Scheme.{u}ᵒᵖ) :
    (bundlePsi bundle T t b).IsEquivalence := by
  have := bundlePsi_faithful bundle T t b
  have := bundlePsi_full bundle T t b
  have := bundlePsi_essSurj bundle T t b
  exact {}

private def natIsoOfPresheafEq {C : Type*} [Category C] {P : Scheme.{u}ᵒᵖ ⥤ Type u}
    {b' : Scheme.{u}ᵒᵖ}
    (F G : C ⥤ (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).obj ⟨b'⟩)
    (h : ∀ z, (F.obj z).down.as = (G.obj z).down.as) : F ≅ G :=
  NatIso.ofComponents
    (fun z =>
      { hom := ⟨h z⟩
        inv := ⟨(h z).symm⟩
        hom_inv_id := discreteHom_eq _ _
        inv_hom_id := discreteHom_eq _ _ })
    (fun _ => discreteHom_eq _ _)

private theorem bundlePsi_naturality_eq {X : StackInGroupoids.{u}}
    {E : StackFiniteLocallyFreeModule X}
    (bundle : BundleTotalGeographyFields X E)
    (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) X)
    {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b')
    (z : CategoricalPullback (bundle.proj.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor) :
    ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} bundle.proj t u ⋙
        bundlePsi bundle T t b').obj z).down.as =
      ((bundlePsi bundle T t b ⋙
        ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
          (yoneda.obj (bundleTotalOver E T t).left)).map u.toLoc).toFunctor).obj z).down.as := by
  let x : ∫ᶜ X.toSchPseudofunctor := ⟨T, (t.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩⟩
  let z' := (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} bundle.proj t u).obj z
  change (bundleChart bundle x ⟨b'.unop, z'.fst⟩ (bundleAOf bundle T t b' z')).left =
    u.unop ≫ (bundleChart bundle x ⟨b.unop, z.fst⟩ (bundleAOf bundle T t b z)).left
  let F := X.toSchPseudofunctor
  let G := bundle.total.toSchPseudofunctor
  let β : (⟨b'.unop, z'.fst⟩ : ∫ᶜ G) ⟶ ⟨b.unop, z.fst⟩ := pullHom (F := G) u.unop z.fst
  have hβ : (map bundle.proj).map β ≫ bundleAOf bundle T t b z =
      bundleAOf bundle T t b' z' := by
    have h1 : (map bundle.proj).map β ≫ fiberHom (F := F) z.iso.hom =
        fiberHom (F := F) z'.iso.hom ≫
          (map t).map (pullHom (F := (schemeStack T).toSchPseudofunctor) u.unop z.snd) := by
      have hz'_iso := twoFibreProduct_map_obj_iso_hom.{u, u + 1} bundle.proj t u z
      dsimp only [β]
      have hm1 := map_pullHom bundle.proj u.unop z.fst
      have hm2 := map_pullHom t u.unop z.snd
      erw [hm1, hm2, Category.assoc, pullHom_comp_fiberHom u.unop z.iso.hom,
        ← Category.assoc, fiberHom_comp, ← Category.assoc, fiberHom_comp]
      congr 2
      erw [hz'_iso, Category.assoc, Category.assoc, Cat.Hom.inv_hom_id_toNatTrans_app,
        Category.comp_id]
      rfl
    have h2 : pullHom (F := (schemeStack T).toSchPseudofunctor) u.unop z.snd ≫
        schemeStackHomT b.unop z.snd.down.as = schemeStackHomT b'.unop z'.snd.down.as := by
      refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ ?_ ?_
      · erw [categoryStruct_comp_base, schemeStackHomT_base, schemeStackHomT_base]
        change u.unop ≫ z.snd.down.as = z'.snd.down.as
        rfl
      · exact discreteHom_eq _ _
    dsimp only [bundleAOf]
    erw [← Category.assoc, h1, Category.assoc, ← CategoryTheory.Functor.map_comp, h2]
    rfl
  have hnat := congrArg Over.Hom.left
    (bundleChart_natural bundle x (bundleAOf bundle T t b' z') (bundleAOf bundle T t b z) β hβ)
  exact hnat.symm

private noncomputable def bundlePsi_naturality {X : StackInGroupoids.{u}}
    {E : StackFiniteLocallyFreeModule X}
    (bundle : BundleTotalGeographyFields X E)
    (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) X)
    {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b') :
    TauCeti.Stack.twoFiberProduct.map.{u + 1, u} bundle.proj t u ⋙ bundlePsi bundle T t b' ≅
      bundlePsi bundle T t b ⋙
        ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
          (yoneda.obj (bundleTotalOver E T t).left)).map u.toLoc).toFunctor :=
  natIsoOfPresheafEq _ _ (bundlePsi_naturality_eq bundle T t u)

/-- For any test scheme `t : schemeStack T ⟶ X`, the 2-fibre product of the projection of a
total stack given by representing fields along `t` is represented by TauCeti's scheme total
space, with `R.toBase` identified with the Yoneda morphism of its structure map. -/
public theorem bundle_spaceRep_of_fields {X : StackInGroupoids.{u}}
    {E : StackFiniteLocallyFreeModule X}
    (fields : BundleTotalGeographyFields X E)
    (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) X) :
    let x : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor :=
      ⟨T, (t.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩⟩
    let YObj := (MorphismProperty.Over.forget _ _ T).obj
      ((totalSpaceScheme T).obj (E.pullback x))
    ∃ (R : SpaceRep fields.proj t) (hSpace : R.space = yoneda.obj YObj.left),
      eqToHom hSpace.symm ≫ R.toBase = yoneda.map YObj.hom := by
  let x : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor :=
    ⟨T, (t.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩⟩
  let YObj := bundleTotalOver E T t
  have : ∀ b, (bundlePsi fields T t b).IsEquivalence := bundlePsi_isEquivalence fields T t
  let eΨ (b : Scheme.{u}ᵒᵖ) := (bundlePsi fields T t b).asEquivalence
  let R : SpaceRep fields.proj t :=
    { space := yoneda.obj YObj.left
      isAlgebraicSpace := Spaces.IsAlgebraicSpace.yoneda_obj YObj.left
      equiv := fun b => (eΨ b).inverse
      isEquivalence := fun b => (eΨ b).isEquivalence_inverse
      naturality := fun {b b'} u =>
        let a := ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj YObj.left)).map u.toLoc).toFunctor
        let c := TauCeti.Stack.twoFiberProduct.map.{u + 1, u} fields.proj t u
        calc a ⋙ (eΨ b').inverse
            ≅ (eΨ b).inverse ⋙ ((eΨ b).functor ⋙ a) ⋙ (eΨ b').inverse :=
              (Functor.leftUnitor _).symm ≪≫
                Functor.isoWhiskerRight (eΨ b).counitIso.symm _ ≪≫
                Functor.associator _ _ _ ≪≫
                Functor.isoWhiskerLeft _ (Functor.associator _ _ _).symm
          _ ≅ (eΨ b).inverse ⋙ (c ⋙ (eΨ b').functor) ⋙ (eΨ b').inverse :=
              Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight (bundlePsi_naturality fields T t u).symm _)
          _ ≅ (eΨ b).inverse ⋙ c :=
              Functor.isoWhiskerLeft _ (Functor.associator _ _ _ ≪≫
                Functor.isoWhiskerLeft _ (eΨ b').unitIso.symm ≪≫
                Functor.rightUnitor _) }
  refine ⟨R, rfl, ?_⟩
  ext b q
  let z := (eΨ b).inverse.obj ⟨⟨q⟩⟩
  have hqz : (bundleChart fields x ⟨b.unop, z.fst⟩ (bundleAOf fields T t b z)).left = q :=
    Discrete.eq_of_hom ((eΨ b).counitIso.hom.app ⟨⟨q⟩⟩)
  change z.snd.down.as = q ≫ YObj.hom
  have hw : (bundleChart fields x ⟨b.unop, z.fst⟩ (bundleAOf fields T t b z)).left ≫ YObj.hom =
      (bundleAOf fields T t b z).base := Over.w _
  have hbase : (bundleAOf fields T t b z).base = z.snd.down.as := by
    dsimp only [bundleAOf]
    erw [categoryStruct_comp_base, map_map_base, schemeStackHomT_base]
    exact Category.id_comp _
  exact hbase.symm.trans (hw.symm.trans (congrArg (· ≫ YObj.hom) hqz))

/-- For any test scheme `t : schemeStack T ⟶ X`, the 2-fibre product of a vector bundle
projection `bundle.proj : bundle.total ⟶ X` along `t` is represented by TauCeti's scheme
total space `YObj := (totalSpaceScheme T).obj (E.pullback x)`, with `R.toBase` identified
with `yoneda.map YObj.hom`. -/
public theorem bundle_spaceRep {X : StackInGroupoids.{u}} {hX : IsDeligneMumford X} {r : ℕ}
    {E : StackFiniteLocallyFreeModule X}
    (bundle : BundleTotalGeography X hX r E)
    (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) X) :
    let x : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor :=
      ⟨T, (t.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩⟩
    let YObj := (MorphismProperty.Over.forget _ _ T).obj
      ((totalSpaceScheme T).obj (E.pullback x))
    ∃ (R : SpaceRep bundle.proj t) (hSpace : R.space = yoneda.obj YObj.left),
      eqToHom hSpace.symm ≫ R.toBase = yoneda.map YObj.hom :=
  bundle_spaceRep_of_fields representationOf(bundle) T t

/-- For any test scheme `t : schemeStack T ⟶ X`, the witness `R` of `bundle_spaceRep` can be
chosen so that the first projection of its representing equivalence is computed on points by
the scheme total-space chart: for every point `z : b.unop ⟶ YObj.left`, the universal section at
the corresponding point of `bundle.total` is the section given by `z`. -/
public theorem bundle_spaceRep_chart {X : StackInGroupoids.{u}} {hX : IsDeligneMumford X}
    {r : ℕ} {E : StackFiniteLocallyFreeModule X}
    (bundle : BundleTotalGeography X hX r E)
    (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) X) :
    let x : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor :=
      ⟨T, (t.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩⟩
    let YObj := (MorphismProperty.Over.forget _ _ T).obj
      ((totalSpaceScheme T).obj (E.pullback x))
    ∃ (R : SpaceRep bundle.proj t) (hSpace : R.space = yoneda.obj YObj.left)
      (hBase : eqToHom hSpace.symm ≫ R.toBase = yoneda.map YObj.hom),
      ∀ (b : Scheme.{u}ᵒᵖ) (z : (yoneda.obj YObj.left).obj b),
        let zR : R.space.obj b := (eqToHom hSpace.symm).app b z
        let c : CategoricalPullback (bundle.proj.app ⟨b⟩).toFunctor
            (t.app ⟨b⟩).toFunctor :=
          (R.equiv b).obj (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨zR⟩⟩)
        let y : Pseudofunctor.CoGrothendieck bundle.total.toSchPseudofunctor :=
          ⟨b.unop, c.fst⟩
        let a : (Pseudofunctor.CoGrothendieck.map bundle.proj).obj y ⟶ x :=
          (show (Pseudofunctor.CoGrothendieck.map bundle.proj).obj y ⟶
            ⟨b.unop, (t.app ⟨b⟩).toFunctor.obj c.snd⟩ from
              ⟨𝟙 b.unop,
                c.iso.hom ≫
                  (X.toSchPseudofunctor.mapId ⟨op b.unop⟩).inv.toNatTrans.app
                    ((t.app ⟨b⟩).toFunctor.obj c.snd)⟩) ≫
          (Pseudofunctor.CoGrothendieck.map t).map (schemeStackHomT b.unop c.snd.down.as)
        ∃ φ : Over.mk a.base ⟶ YObj,
            φ.left = z ∧
            ((E.pullbackIso x).hom.app (op (Over.mk a))).hom (bundle.universal.1 (op y)) =
              AlgebraicGeometry.Scheme.Modules.unitHomEquivTop
                ((Scheme.Modules.pullback a.base).obj (E.pullback x).obj)
                (totalSpaceHomEquiv (E.pullback x) (Over.mk a.base) φ) := by
  let fields := representationOf(bundle)
  let x : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor :=
    ⟨T, (t.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩⟩
  let YObj := bundleTotalOver E T t
  have : ∀ b, (bundlePsi fields T t b).IsEquivalence := bundlePsi_isEquivalence fields T t
  let eΨ (b : Scheme.{u}ᵒᵖ) := (bundlePsi fields T t b).asEquivalence
  let R : SpaceRep bundle.proj t :=
    { space := yoneda.obj YObj.left
      isAlgebraicSpace := Spaces.IsAlgebraicSpace.yoneda_obj YObj.left
      equiv := fun b => (eΨ b).inverse
      isEquivalence := fun b => (eΨ b).isEquivalence_inverse
      naturality := fun {b b'} u =>
        let a := ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj YObj.left)).map u.toLoc).toFunctor
        let c := TauCeti.Stack.twoFiberProduct.map.{u + 1, u} bundle.proj t u
        calc a ⋙ (eΨ b').inverse
            ≅ (eΨ b).inverse ⋙ ((eΨ b).functor ⋙ a) ⋙ (eΨ b').inverse :=
              (Functor.leftUnitor _).symm ≪≫
                Functor.isoWhiskerRight (eΨ b).counitIso.symm _ ≪≫
                Functor.associator _ _ _ ≪≫
                Functor.isoWhiskerLeft _ (Functor.associator _ _ _).symm
          _ ≅ (eΨ b).inverse ⋙ (c ⋙ (eΨ b').functor) ⋙ (eΨ b').inverse :=
              Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight (bundlePsi_naturality fields T t u).symm _)
          _ ≅ (eΨ b).inverse ⋙ c :=
              Functor.isoWhiskerLeft _ (Functor.associator _ _ _ ≪≫
                Functor.isoWhiskerLeft _ (eΨ b').unitIso.symm ≪≫
                Functor.rightUnitor _) }
  have hSpaceProof : R.space = yoneda.obj YObj.left := rfl
  have hBaseProof : eqToHom hSpaceProof.symm ≫ R.toBase = yoneda.map YObj.hom := by
    ext b q
    let z := (eΨ b).inverse.obj ⟨⟨q⟩⟩
    have hqz : (bundleChart fields x ⟨b.unop, z.fst⟩ (bundleAOf fields T t b z)).left = q :=
      Discrete.eq_of_hom ((eΨ b).counitIso.hom.app ⟨⟨q⟩⟩)
    change z.snd.down.as = q ≫ YObj.hom
    have hw : (bundleChart fields x ⟨b.unop, z.fst⟩ (bundleAOf fields T t b z)).left ≫ YObj.hom =
        (bundleAOf fields T t b z).base := Over.w _
    have hbase : (bundleAOf fields T t b z).base = z.snd.down.as := by
      dsimp only [bundleAOf]
      erw [categoryStruct_comp_base, map_map_base, schemeStackHomT_base]
      exact Category.id_comp _
    exact hbase.symm.trans (hw.symm.trans (congrArg (· ≫ YObj.hom) hqz))
  refine ⟨R, hSpaceProof, hBaseProof, ?_⟩
  intro b z
  let zR : R.space.obj b := (eqToHom hSpaceProof.symm).app b z
  let c : CategoricalPullback (bundle.proj.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
    (R.equiv b).obj (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨zR⟩⟩)
  let y : Pseudofunctor.CoGrothendieck bundle.total.toSchPseudofunctor := ⟨b.unop, c.fst⟩
  let a := bundleAOf fields T t b c
  have hzR : zR = z := by
    dsimp only [zR, hSpaceProof]
    rfl
  have hchart : (bundleChart fields x y a).left = z := by
    have h0 : (bundleChart fields x y a).left = zR := by
      dsimp only [c, y, a, R]
      exact Discrete.eq_of_hom ((eΨ b).counitIso.hom.app
        (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨zR⟩⟩))
    exact h0.trans hzR
  have hw : (bundleChart fields x y a).left ≫ YObj.hom = a.base := Over.w _
  have hbase : a.base = c.snd.down.as := by
    dsimp only [a, bundleAOf]
    erw [categoryStruct_comp_base, map_map_base, schemeStackHomT_base]
    exact Category.id_comp _
  have hH : c.snd.down.as = z ≫ YObj.hom := by
    have hBase' : R.toBase = yoneda.map YObj.hom := by
      simpa [hSpaceProof] using hBaseProof
    have h := congrArg (fun τ : yoneda.obj YObj.left ⟶ yoneda.obj T => τ.app b z) hBase'
    have h' : R.toBase.app b z = z ≫ YObj.hom := by
      exact h
    have h'' : c.snd.down.as = R.toBase.app b z := by
      dsimp only [c, zR, y, a, R]
      rfl
    exact h''.trans h'
  let φ : Over.mk a.base ⟶ YObj := Over.homMk z (by
    change z ≫ YObj.hom = a.base
    exact hH.symm.trans hbase.symm)
  refine ⟨φ, rfl, ?_⟩
  have hφeq : bundleChart fields x y a = φ := by
    apply Over.OverMorphism.ext
    exact hchart
  rw [← hφeq]
  exact (unitHomEquivTop_totalSpaceHomEquiv_bundleChart fields x y a).symm

/-- The total space projection of a finite locally free sheaf of constant rank `r` on a scheme `T`
is smooth of relative dimension `r`. -/
public theorem totalSpaceScheme_smoothOfRelativeDimension {T : Scheme.{u}}
    (E : FiniteLocallyFreeSheaf T) {r : ℕ} (hr : ∀ t : T, E.rank t = r) :
    SmoothOfRelativeDimension r ((totalSpaceScheme T).obj E).hom := by
  obtain ⟨𝒰, h⟩ := (Scheme.Modules.isFiniteLocallyFree_iff_exists_openCover E.obj).mp E.property
  rw [IsZariskiLocalAtTarget.iff_of_openCover (P := @SmoothOfRelativeDimension.{u} r) 𝒰]
  intro i
  obtain ⟨I, hI, ⟨e⟩⟩ := h i
  by_cases hne : Nonempty (𝒰.X i)
  · obtain ⟨y⟩ := hne
    let f := 𝒰.f i
    let e' : (FiniteLocallyFreeSheaf.pullback f).obj E ≅ FiniteLocallyFreeSheaf.free (𝒰.X i) I :=
      ObjectProperty.isoMk _
        (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f E) ≪≫ e ≪≫
          eqToIso (FiniteLocallyFreeSheaf.free_obj (𝒰.X i) I).symm)
    have hcard : Nat.card I = r := by
      have h1 : (FiniteLocallyFreeSheaf.free (𝒰.X i) I).rank y = Nat.card I :=
        FiniteLocallyFreeSheaf.rank_free_apply I y
      have h2 : ((FiniteLocallyFreeSheaf.pullback f).obj E).rank y =
          (FiniteLocallyFreeSheaf.free (𝒰.X i) I).rank y :=
        congrArg (fun lc => lc y)
          (FiniteLocallyFreeSheaf.rank_eq_of_iso ((ObjectProperty.ι _).mapIso e'))
      have h3 : ((FiniteLocallyFreeSheaf.pullback f).obj E).rank y = E.rank (f y) :=
        FiniteLocallyFreeSheaf.rank_pullback_apply f E y
      exact h1.symm.trans (h2.symm.trans (h3.trans (hr (f y))))
    let iso : (baseChangeAffineSchemeOver f).obj ((totalSpaceScheme T).obj E) ≅
        affineSpaceOver (𝒰.X i) I :=
      ((totalSpaceSchemeBaseChangeIso f).app E).symm ≪≫
        (totalSpaceScheme (𝒰.X i)).mapIso e' ≪≫
        totalSpaceFreeIso (𝒰.X i) I
    have hAffSmooth : SmoothOfRelativeDimension r (affineSpaceOver (𝒰.X i) I).hom :=
      AffineSpace.smoothOfRelativeDimension_of_card_eq (𝒰.X i) hcard
    have hw : iso.hom.left ≫ (affineSpaceOver (𝒰.X i) I).hom =
        ((baseChangeAffineSchemeOver f).obj ((totalSpaceScheme T).obj E)).hom :=
      Over.w ((MorphismProperty.Over.forget _ _ (𝒰.X i)).map iso.hom)
    have hiso : IsIso iso.hom.left :=
      ((MorphismProperty.Over.forget _ _ (𝒰.X i) ⋙ Over.forget (𝒰.X i)).mapIso iso).isIso_hom
    change SmoothOfRelativeDimension r
      ((baseChangeAffineSchemeOver f).obj ((totalSpaceScheme T).obj E)).hom
    rw [← hw]
    exact (MorphismProperty.cancel_left_of_respectsIso (P := @SmoothOfRelativeDimension r)
      iso.hom.left (affineSpaceOver (𝒰.X i) I).hom).mpr hAffSmooth
  · refine ⟨fun x => ?_⟩
    exact (hne ⟨pullback.snd ((totalSpaceScheme T).obj E).hom (𝒰.f i) x⟩).elim

/-- The total space of a finite locally free sheaf on the spectrum of a field is
irreducible: a chart meeting the unique point trivialises the sheaf, and the total
space is then affine space over the field. -/
public theorem totalSpaceScheme_irreducibleSpace_spec_field {R : CommRingCat.{u}}
    (hR : IsField ↥R) (M : FiniteLocallyFreeSheaf.{u} (Spec R)) :
    IrreducibleSpace ((MorphismProperty.Over.forget _ _ (Spec R)).obj
      ((totalSpaceScheme (Spec R)).obj M)).left := by
  let S := Spec R
  haveI : IsDomain ↥R := hR.isDomain
  haveI : Unique S := ⟨⟨(⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum ↥R)⟩, fun s =>
    PrimeSpectrum.ext (by
      by_contra hne
      have hne' : s.asIdeal ≠ ⊥ := hne
      have hex : ∃ p : Ideal ↥R, p ≠ ⊥ ∧ p.IsPrime := ⟨s.asIdeal, hne', s.isPrime⟩
      exact (Ring.not_isField_iff_exists_prime.mpr hex) hR)⟩
  obtain ⟨𝒰, h⟩ := (Scheme.Modules.isFiniteLocallyFree_iff_exists_openCover M.obj).mp M.property
  let i := 𝒰.idx (default : S)
  let f : 𝒰.X i ⟶ S := 𝒰.f i
  obtain ⟨I, hI, ⟨e⟩⟩ := h i
  have hf_iso : IsIso f := isIso_of_isOpenImmersion_of_opensRange_eq_top f (by
    ext s
    constructor
    · intro _; trivial
    · intro _
      obtain ⟨y, hy⟩ := 𝒰.covers (default : S)
      exact ⟨y, hy.trans (Subsingleton.elim _ s)⟩)
  let e' : (FiniteLocallyFreeSheaf.pullback f).obj M ≅ FiniteLocallyFreeSheaf.free (𝒰.X i) I :=
    ObjectProperty.isoMk _
      (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f M) ≪≫ e ≪≫
        eqToIso (FiniteLocallyFreeSheaf.free_obj (𝒰.X i) I).symm)
  let isoBase : (baseChangeAffineSchemeOver f).obj ((totalSpaceScheme S).obj M) ≅
      affineSpaceOver (𝒰.X i) I :=
    ((totalSpaceSchemeBaseChangeIso f).app M).symm ≪≫
      (totalSpaceScheme (𝒰.X i)).mapIso e' ≪≫
      totalSpaceFreeIso (𝒰.X i) I
  have hpb_iso : IsIso (pullback.fst ((totalSpaceScheme S).obj M).hom f) :=
    (IsPullback.of_hasPullback ((totalSpaceScheme S).obj M).hom f).isIso_fst_of_isIso
  let e1 : ((MorphismProperty.Over.forget _ _ S).obj ((totalSpaceScheme S).obj M)).left ≅
      ((MorphismProperty.Over.forget _ _ (𝒰.X i)).obj
        ((baseChangeAffineSchemeOver f).obj ((totalSpaceScheme S).obj M))).left :=
    (asIso (pullback.fst ((totalSpaceScheme S).obj M).hom f)).symm
  let e2 : ((MorphismProperty.Over.forget _ _ (𝒰.X i)).obj
        ((baseChangeAffineSchemeOver f).obj ((totalSpaceScheme S).obj M))).left ≅
      𝔸(I; 𝒰.X i) :=
    (MorphismProperty.Over.forget _ _ (𝒰.X i) ⋙ Over.forget (𝒰.X i)).mapIso isoBase
  let e3 : 𝔸(I; 𝒰.X i) ≅ 𝔸(I; S) :=
    Iso.mk (AffineSpace.map I f) (AffineSpace.map I (inv f))
      (by rw [← AffineSpace.map_comp, IsIso.hom_inv_id, AffineSpace.map_id])
      (by rw [← AffineSpace.map_comp, IsIso.inv_hom_id, AffineSpace.map_id])
  let e4 : 𝔸(I; S) ≅ Spec (CommRingCat.of (MvPolynomial I ↥R)) :=
    AffineSpace.SpecIso I R
  let eAll := e1 ≪≫ e2 ≪≫ e3 ≪≫ e4
  have hIrrPoly : IrreducibleSpace (Spec (CommRingCat.of (MvPolynomial I ↥R))) := inferInstance
  exact (Scheme.Hom.homeomorph eAll.symm.hom).irreducibleSpace_iff.mp hIrrPoly

private noncomputable def projZeroIso {X : StackInGroupoids.{u}} {hX : IsDeligneMumford X} {r : ℕ}
    {E : StackFiniteLocallyFreeModule X} (bundle : BundleTotalGeography X hX r E)
    (b : Scheme.{u}ᵒᵖ) :
    (bundle.zero.app ⟨b⟩).toFunctor ⋙ (bundle.proj.app ⟨b⟩).toFunctor ≅ 𝟭 _ :=
  eqToIso (congrArg (fun (η : X.toSchPseudofunctor.StrongTrans X.toSchPseudofunctor) =>
    (η.app ⟨b⟩).toFunctor) bundle.proj_zero)

private lemma projZeroIso_map {X : StackInGroupoids.{u}} {hX : IsDeligneMumford X} {r : ℕ}
    {E : StackFiniteLocallyFreeModule X} (bundle : BundleTotalGeography X hX r E)
    (b : Scheme.{u}ᵒᵖ) {w₁ w₂ : X.toSchPseudofunctor.obj ⟨b⟩} (g : w₁ ⟶ w₂) :
    (projZeroIso bundle b).inv.app w₁ ≫
        (bundle.proj.app ⟨b⟩).toFunctor.map ((bundle.zero.app ⟨b⟩).toFunctor.map g) ≫
        (projZeroIso bundle b).hom.app w₂ = g := by
  have hnat := (projZeroIso bundle b).hom.naturality g
  change (projZeroIso bundle b).inv.app w₁ ≫
      (((bundle.zero.app ⟨b⟩).toFunctor ⋙ (bundle.proj.app ⟨b⟩).toFunctor).map g ≫
        (projZeroIso bundle b).hom.app w₂) = g
  rw [hnat]
  change (projZeroIso bundle b).inv.app w₁ ≫ ((projZeroIso bundle b).hom.app w₁ ≫ g) = g
  rw [← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]

private lemma bundleChart_zero_left {X : StackInGroupoids.{u}} {hX : IsDeligneMumford X} {r : ℕ}
    {E : StackFiniteLocallyFreeModule X}
    (bundle : BundleTotalGeography X hX r E)
    (x : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor)
    (w : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor)
    (a : (Pseudofunctor.CoGrothendieck.map bundle.proj).obj
      ((Pseudofunctor.CoGrothendieck.map bundle.zero).obj w) ⟶ x) :
    let YObj := (MorphismProperty.Over.forget _ _ x.base).obj
      ((totalSpaceScheme x.base).obj (E.pullback x))
    (bundleChart representationOf(bundle) x ((map bundle.zero).obj w) a).left =
      a.base ≫ (AddMonObj.zero (X := YObj)).left := by
  intro YObj
  have hEq : bundleChart representationOf(bundle) x ((map bundle.zero).obj w) a =
      CartesianMonoidalCategory.toUnit (Over.mk a.base) ≫ AddMonObj.zero (X := YObj) := by
    apply (totalSpaceHomEquiv (E.pullback x) (Over.mk a.base)).injective
    apply (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop
      ((Scheme.Modules.pullback a.base).obj (E.pullback x).obj)).injective
    refine (unitHomEquivTop_totalSpaceHomEquiv_bundleChart representationOf(bundle) x
      ((map bundle.zero).obj w) a).trans ?_
    have hz : bundle.universal.1 (op ((map bundle.zero).obj w)) =
        (0 : E.carrier.val.obj (op ((map bundle.proj).obj ((map bundle.zero).obj w)))) :=
      bundle.zero_universal w
    have h0 : ((E.pullbackIso x).hom.app (op (Over.mk a))).hom
        (bundle.universal.1 (op ((map bundle.zero).obj w))) = 0 := by
      erw [hz, map_zero]
    rw [h0, totalSpaceHomEquiv_toUnit_comp_zero]
    exact (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop_zero _).symm
  have hl := congrArg Over.Hom.left hEq
  exact hl

private noncomputable def bundleZeroScheme {X : StackInGroupoids.{u}} {hX : IsDeligneMumford X}
    {r : ℕ} {E : StackFiniteLocallyFreeModule X}
    (bundle : BundleTotalGeography X hX r E)
    (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) bundle.total) : Over T :=
  let y_t : ∫ᶜ bundle.total.toSchPseudofunctor := ⟨T, (t.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩⟩
  let x : ∫ᶜ X.toSchPseudofunctor := (map bundle.proj).obj y_t
  let YObj := (MorphismProperty.Over.forget _ _ x.base).obj ((totalSpaceScheme x.base).obj (E.pullback x))
  let s_t : T ⟶ YObj.left := (bundleChart representationOf(bundle) x y_t (𝟙 x)).left
  let z_0 : T ⟶ YObj.left := (AddMonObj.zero (X := YObj)).left
  Over.mk (Limits.pullback.snd z_0 s_t)

private lemma bundleZero_isClosedImmersion {X : StackInGroupoids.{u}} {hX : IsDeligneMumford X}
    {r : ℕ} {E : StackFiniteLocallyFreeModule X}
    (bundle : BundleTotalGeography X hX r E)
    (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) bundle.total) :
    AlgebraicGeometry.IsClosedImmersion (bundleZeroScheme bundle T t).hom := by
  let y_t : ∫ᶜ bundle.total.toSchPseudofunctor := ⟨T, (t.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩⟩
  let x : ∫ᶜ X.toSchPseudofunctor := (map bundle.proj).obj y_t
  let YObj := (MorphismProperty.Over.forget _ _ x.base).obj ((totalSpaceScheme x.base).obj (E.pullback x))
  have hAff : IsAffineHom YObj.hom := ((totalSpaceScheme x.base).obj (E.pullback x)).prop
  have hSep : IsSeparated YObj.hom := IsSeparated.of_isAffineHom YObj.hom
  let z_0 : x.base ⟶ YObj.left := (AddMonObj.zero (X := YObj)).left
  have hz0 : z_0 ≫ YObj.hom = 𝟙 x.base := Over.w (AddMonObj.zero (X := YObj))
  have hCI : AlgebraicGeometry.IsClosedImmersion z_0 :=
    z_0.isClosedImmersion_of_comp_eq_id hz0
  let s_t : x.base ⟶ YObj.left := (bundleChart representationOf(bundle) x y_t (𝟙 x)).left
  change AlgebraicGeometry.IsClosedImmersion (Limits.pullback.snd z_0 s_t)
  exact inferInstance

private lemma bundleZero_fst_eq_snd {X : StackInGroupoids.{u}} {hX : IsDeligneMumford X}
    {r : ℕ} {E : StackFiniteLocallyFreeModule X}
    (bundle : BundleTotalGeography X hX r E)
    (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) bundle.total) :
    let y_t : ∫ᶜ bundle.total.toSchPseudofunctor := ⟨T, (t.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩⟩
    let x : ∫ᶜ X.toSchPseudofunctor := (map bundle.proj).obj y_t
    let YObj := (MorphismProperty.Over.forget _ _ x.base).obj ((totalSpaceScheme x.base).obj (E.pullback x))
    let s_t : T ⟶ YObj.left := (bundleChart representationOf(bundle) x y_t (𝟙 x)).left
    let z_0 : T ⟶ YObj.left := (AddMonObj.zero (X := YObj)).left
    Limits.pullback.fst z_0 s_t = Limits.pullback.snd z_0 s_t := by
  intro y_t x YObj s_t z_0
  have hz0 : z_0 ≫ YObj.hom = 𝟙 x.base := Over.w (AddMonObj.zero (X := YObj))
  have hst : s_t ≫ YObj.hom = 𝟙 x.base := Over.w (bundleChart representationOf(bundle) x y_t (𝟙 x))
  have hcond := congrArg (· ≫ YObj.hom) (Limits.pullback.condition (f := z_0) (g := s_t))
  have hcond' : Limits.pullback.fst z_0 s_t ≫ 𝟙 x.base =
      Limits.pullback.snd z_0 s_t ≫ 𝟙 x.base := by
    simpa [Category.assoc, hz0, hst] using hcond
  exact (Category.comp_id _).symm.trans (hcond'.trans (Category.comp_id _))

private lemma bundleZero_sections_eq {X : StackInGroupoids.{u}} {hX : IsDeligneMumford X}
    {r : ℕ} {E : StackFiniteLocallyFreeModule X}
    (bundle : BundleTotalGeography X hX r E)
    (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) bundle.total)
    (b : Scheme.{u}ᵒᵖ)
    (z : CategoricalPullback (bundle.zero.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor) :
    let y_t : ∫ᶜ bundle.total.toSchPseudofunctor := ⟨T, (t.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩⟩
    let x : ∫ᶜ X.toSchPseudofunctor := (map bundle.proj).obj y_t
    let YObj := (MorphismProperty.Over.forget _ _ x.base).obj ((totalSpaceScheme x.base).obj (E.pullback x))
    let s_t : T ⟶ YObj.left := (bundleChart representationOf(bundle) x y_t (𝟙 x)).left
    let z_0 : T ⟶ YObj.left := (AddMonObj.zero (X := YObj)).left
    z.snd.down.as ≫ z_0 = z.snd.down.as ≫ s_t := by
  intro y_t x YObj s_t z_0
  let f : b.unop ⟶ T := z.snd.down.as
  let β_t : (⟨b.unop, (t.app ⟨b⟩).toFunctor.obj ⟨⟨f⟩⟩⟩ : ∫ᶜ bundle.total.toSchPseudofunctor) ⟶ y_t :=
    (map t).map (schemeStackHomT b.unop f)
  let a_t : (map bundle.proj).obj ⟨b.unop, (t.app ⟨b⟩).toFunctor.obj ⟨⟨f⟩⟩⟩ ⟶ x :=
    (map bundle.proj).map β_t
  have hβ_t : (map bundle.proj).map β_t ≫ 𝟙 x = a_t := Category.comp_id _
  have hnat_t := congrArg Over.Hom.left (bundleChart_natural representationOf(bundle) x a_t (𝟙 x) β_t hβ_t)
  have hchart_t : (bundleChart representationOf(bundle) x ⟨b.unop, (t.app ⟨b⟩).toFunctor.obj ⟨⟨f⟩⟩⟩ a_t).left =
      f ≫ s_t :=
    hnat_t.symm.trans (congrArg (· ≫ s_t) (by
      change ((map bundle.proj).map β_t).base = f
      exact (map_map_base _ _).trans ((map_map_base _ _).trans (schemeStackHomT_base _ _))))
  let β_iso : (⟨b.unop, (bundle.zero.app ⟨b⟩).toFunctor.obj z.fst⟩ :
      ∫ᶜ bundle.total.toSchPseudofunctor) ⟶ ⟨b.unop, (t.app ⟨b⟩).toFunctor.obj ⟨⟨f⟩⟩⟩ :=
    fiberHom (F := bundle.total.toSchPseudofunctor) z.iso.hom
  let a_0 : (map bundle.proj).obj ((map bundle.zero).obj ⟨b.unop, z.fst⟩) ⟶ x :=
    (map bundle.proj).map β_iso ≫ a_t
  have hnat_0 := congrArg Over.Hom.left
    (bundleChart_natural representationOf(bundle) x a_0 a_t β_iso rfl)
  have hchart_0 : (bundleChart representationOf(bundle) x ((map bundle.zero).obj ⟨b.unop, z.fst⟩) a_0).left =
      f ≫ s_t := hnat_0.symm.trans ((Category.id_comp _).trans hchart_t)
  have hzero := bundleChart_zero_left bundle x ⟨b.unop, z.fst⟩ a_0
  have ha0_base : a_0.base = f := by
    erw [categoryStruct_comp_base, map_map_base, map_map_base, map_map_base, schemeStackHomT_base]
    exact Category.id_comp f
  have hzero' : (bundleChart representationOf(bundle) x ((map bundle.zero).obj ⟨b.unop, z.fst⟩) a_0).left =
      f ≫ z_0 := hzero.trans (congrArg (· ≫ z_0) ha0_base)
  exact hzero'.symm.trans hchart_0

private noncomputable def bundleZeroPsi {X : StackInGroupoids.{u}} {hX : IsDeligneMumford X}
    {r : ℕ} {E : StackFiniteLocallyFreeModule X}
    (bundle : BundleTotalGeography X hX r E)
    (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) bundle.total)
    (b : Scheme.{u}ᵒᵖ) :
    CategoricalPullback (bundle.zero.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor ⥤
      (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
        (yoneda.obj (bundleZeroScheme bundle T t).left)).obj ⟨b⟩ :=
  { obj := fun z => ⟨⟨Limits.pullback.lift z.snd.down.as z.snd.down.as
      (bundleZero_sections_eq bundle T t b z)⟩⟩
    map := fun {z₁ z₂} α => ⟨by
      have hCI := bundleZero_isClosedImmersion bundle T t
      have : Mono (bundleZeroScheme bundle T t).hom := inferInstance
      apply (cancel_mono (bundleZeroScheme bundle T t).hom).mp
      change Limits.pullback.lift z₁.snd.down.as z₁.snd.down.as _ ≫ Limits.pullback.snd _ _ =
        Limits.pullback.lift z₂.snd.down.as z₂.snd.down.as _ ≫ Limits.pullback.snd _ _
      erw [Limits.pullback.lift_snd, Limits.pullback.lift_snd]
      exact Discrete.eq_of_hom α.snd⟩
    map_id := fun _ => discreteHom_eq _ _
    map_comp := fun _ _ => discreteHom_eq _ _ }

private lemma bundleZeroPsi_faithful {X : StackInGroupoids.{u}} {hX : IsDeligneMumford X}
    {r : ℕ} {E : StackFiniteLocallyFreeModule X}
    (bundle : BundleTotalGeography X hX r E)
    (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) bundle.total)
    (b : Scheme.{u}ᵒᵖ) :
    (bundleZeroPsi bundle T t b).Faithful := by
  refine ⟨fun {z₁ z₂} α₁ α₂ _ => ?_⟩
  apply CategoricalPullback.hom_ext
  · have hsnd : α₁.snd = α₂.snd := discreteHom_eq _ _
    have hzero : (bundle.zero.app ⟨b⟩).toFunctor.map α₁.fst =
        (bundle.zero.app ⟨b⟩).toFunctor.map α₂.fst := by
      apply (cancel_mono z₂.iso.hom).mp
      rw [α₁.w, α₂.w, hsnd]
    rw [← projZeroIso_map bundle b α₁.fst, ← projZeroIso_map bundle b α₂.fst, hzero]
  · exact discreteHom_eq _ _

private lemma bundleZeroPsi_full {X : StackInGroupoids.{u}} {hX : IsDeligneMumford X}
    {r : ℕ} {E : StackFiniteLocallyFreeModule X}
    (bundle : BundleTotalGeography X hX r E)
    (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) bundle.total)
    (b : Scheme.{u}ᵒᵖ) :
    (bundleZeroPsi bundle T t b).Full := by
  let F := X.toSchPseudofunctor
  let G := bundle.total.toSchPseudofunctor
  let P := PresheafOfModules.presheaf (SheafOfModules.val E.carrier) ⋙
    CategoryTheory.forget AddCommGrpCat
  let comparison : (∫ᶜ G)ᵒᵖ ⥤ P.Elements :=
    { obj := fun y => ⟨bundle.universal.1 y⟩
      map := fun f => ⟨(map bundle.proj).op.map f, bundle.universal.2 f⟩ }
  have hCompEq : comparison.IsEquivalence := by
    have h := bundle.represents
    rw [sectionElementsPrecomp_def] at h
    exact h
  refine ⟨fun {z₁ z₂} γ => ?_⟩
  have hq : ((bundleZeroPsi bundle T t b).obj z₁).down.as =
      ((bundleZeroPsi bundle T t b).obj z₂).down.as := Discrete.eq_of_hom γ
  have hf : z₁.snd.down.as = z₂.snd.down.as := by
    have h := congrArg (· ≫ (bundleZeroScheme bundle T t).hom) hq
    exact (Limits.pullback.lift_snd _ _ _).symm.trans (h.trans (Limits.pullback.lift_snd _ _ _))
  have hsnd : z₁.snd = z₂.snd := ULift.ext (Discrete.ext hf)
  let ψ : (bundle.zero.app ⟨b⟩).toFunctor.obj z₁.fst ⟶
      (bundle.zero.app ⟨b⟩).toFunctor.obj z₂.fst :=
    z₁.iso.hom ≫ (t.app ⟨b⟩).toFunctor.map (eqToHom hsnd) ≫ z₂.iso.inv
  let α_fst : z₁.fst ⟶ z₂.fst :=
    (projZeroIso bundle b).inv.app z₁.fst ≫
      (bundle.proj.app ⟨b⟩).toFunctor.map ψ ≫
      (projZeroIso bundle b).hom.app z₂.fst
  have hproj_eq : (bundle.proj.app ⟨b⟩).toFunctor.map ((bundle.zero.app ⟨b⟩).toFunctor.map α_fst) =
      (bundle.proj.app ⟨b⟩).toFunctor.map ψ := by
    have h1 := projZeroIso_map bundle b α_fst
    have h2 : (projZeroIso bundle b).inv.app z₁.fst ≫
        (bundle.proj.app ⟨b⟩).toFunctor.map ((bundle.zero.app ⟨b⟩).toFunctor.map α_fst) ≫
        (projZeroIso bundle b).hom.app z₂.fst =
      (projZeroIso bundle b).inv.app z₁.fst ≫
        (bundle.proj.app ⟨b⟩).toFunctor.map ψ ≫
        (projZeroIso bundle b).hom.app z₂.fst := h1
    exact (cancel_mono ((projZeroIso bundle b).hom.app z₂.fst)).mp
      ((cancel_epi ((projZeroIso bundle b).inv.app z₁.fst)).mp h2)
  let β₁ : (⟨b.unop, (bundle.zero.app ⟨b⟩).toFunctor.obj z₁.fst⟩ : ∫ᶜ G) ⟶
      ⟨b.unop, (bundle.zero.app ⟨b⟩).toFunctor.obj z₂.fst⟩ :=
    fiberHom (F := G) ((bundle.zero.app ⟨b⟩).toFunctor.map α_fst)
  let β₂ : (⟨b.unop, (bundle.zero.app ⟨b⟩).toFunctor.obj z₁.fst⟩ : ∫ᶜ G) ⟶
      ⟨b.unop, (bundle.zero.app ⟨b⟩).toFunctor.obj z₂.fst⟩ :=
    fiberHom (F := G) ψ
  have hmap : (map bundle.proj).map β₁ = (map bundle.proj).map β₂ := by
    dsimp only [β₁, β₂]
    rw [map_fiberHom, map_fiberHom, hproj_eq]
  have hcomp : comparison.map β₁.op = comparison.map β₂.op :=
    CategoryTheory.Functor.Elements.Hom.ext (congrArg Quiver.Hom.op hmap)
  have hα_zero : (bundle.zero.app ⟨b⟩).toFunctor.map α_fst = ψ :=
    fiberHom_injective (Quiver.Hom.op_inj (comparison.map_injective hcomp))
  refine ⟨⟨α_fst, eqToHom hsnd, ?_⟩, discreteHom_eq _ _⟩
  rw [hα_zero]
  simp [ψ]

private lemma bundleZeroPsi_essSurj {X : StackInGroupoids.{u}} {hX : IsDeligneMumford X}
    {r : ℕ} {E : StackFiniteLocallyFreeModule X}
    (bundle : BundleTotalGeography X hX r E)
    (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) bundle.total)
    (b : Scheme.{u}ᵒᵖ) :
    (bundleZeroPsi bundle T t b).EssSurj := by
  let y_t : ∫ᶜ bundle.total.toSchPseudofunctor := ⟨T, (t.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩⟩
  let x : ∫ᶜ X.toSchPseudofunctor := (map bundle.proj).obj y_t
  let YObj := (MorphismProperty.Over.forget _ _ x.base).obj ((totalSpaceScheme x.base).obj (E.pullback x))
  let s_t : T ⟶ YObj.left := (bundleChart representationOf(bundle) x y_t (𝟙 x)).left
  let z_0 : T ⟶ YObj.left := (AddMonObj.zero (X := YObj)).left
  let F := X.toSchPseudofunctor
  let G := bundle.total.toSchPseudofunctor
  let P := PresheafOfModules.presheaf (SheafOfModules.val E.carrier) ⋙
    CategoryTheory.forget AddCommGrpCat
  let comparison : (∫ᶜ G)ᵒᵖ ⥤ P.Elements :=
    { obj := fun y => ⟨bundle.universal.1 y⟩
      map := fun f => ⟨(map bundle.proj).op.map f, bundle.universal.2 f⟩ }
  have hCompEq : comparison.IsEquivalence := by
    have h := bundle.represents
    rw [sectionElementsPrecomp_def] at h
    exact h
  refine ⟨fun qObj => ?_⟩
  let q : b.unop ⟶ (bundleZeroScheme bundle T t).left := qObj.down.as
  let q' : b.unop ⟶ Limits.pullback z_0 s_t := q
  let f : b.unop ⟶ T := q' ≫ Limits.pullback.snd z_0 s_t
  have hf_eq : f ≫ z_0 = f ≫ s_t := by
    have hfst := bundleZero_fst_eq_snd bundle T t
    calc f ≫ z_0 = q' ≫ Limits.pullback.fst z_0 s_t ≫ z_0 := by
          dsimp only [f]
          rw [← hfst, Category.assoc]
      _ = q' ≫ Limits.pullback.snd z_0 s_t ≫ s_t := by rw [Limits.pullback.condition]
      _ = f ≫ s_t := by dsimp only [f]; rw [Category.assoc]
  let w : F.obj ⟨b⟩ := (bundle.proj.app ⟨b⟩).toFunctor.obj ((t.app ⟨b⟩).toFunctor.obj ⟨⟨f⟩⟩)
  let y_0 : ∫ᶜ G := (map bundle.zero).obj ⟨b.unop, w⟩
  let y_1 : ∫ᶜ G := ⟨b.unop, (t.app ⟨b⟩).toFunctor.obj ⟨⟨f⟩⟩⟩
  let β_t : y_1 ⟶ y_t := (map t).map (schemeStackHomT b.unop f)
  let a_1 : (map bundle.proj).obj y_1 ⟶ x := (map bundle.proj).map β_t
  let φ_fib : (bundle.proj.app ⟨b⟩).toFunctor.obj y_0.fiber ⟶
      (bundle.proj.app ⟨b⟩).toFunctor.obj y_1.fiber :=
    (projZeroIso bundle b).hom.app w
  let φ : (map bundle.proj).obj y_0 ⟶ (map bundle.proj).obj y_1 := fiberHom (F := F) φ_fib
  let a_0 : (map bundle.proj).obj y_0 ⟶ x := φ ≫ a_1
  have hchart_1 : (bundleChart representationOf(bundle) x y_1 a_1).left = f ≫ s_t := by
    have h := congrArg Over.Hom.left (bundleChart_natural representationOf(bundle) x a_1 (𝟙 x) β_t (Category.comp_id _))
    exact h.symm.trans (congrArg (· ≫ s_t) (by
      change ((map bundle.proj).map β_t).base = f
      exact (map_map_base _ _).trans ((map_map_base _ _).trans (schemeStackHomT_base _ _))))
  have hchart_0 : (bundleChart representationOf(bundle) x y_0 a_0).left = f ≫ z_0 := by
    have h := bundleChart_zero_left bundle x ⟨b.unop, w⟩ a_0
    have ha0_base : a_0.base = f := by
      erw [categoryStruct_comp_base, map_map_base, map_map_base, schemeStackHomT_base]
      exact Category.id_comp f
    exact h.trans (congrArg (· ≫ z_0) ha0_base)
  have hOver_chart : Over.homMk φ.base (by change φ.base ≫ a_1.base = a_0.base; rfl) ≫
      bundleChart representationOf(bundle) x y_1 a_1 = bundleChart representationOf(bundle) x y_0 a_0 := by
    apply Over.OverMorphism.ext
    change 𝟙 b.unop ≫ (bundleChart representationOf(bundle) x y_1 a_1).left = (bundleChart representationOf(bundle) x y_0 a_0).left
    exact (Category.id_comp _).trans (hchart_1.trans (hf_eq.symm.trans hchart_0.symm))
  have hsec_eq := bundleChart_sec_eq_of_eq representationOf(bundle) x a_0 a_1 φ rfl hOver_chart
  let eHom : comparison.obj (op y_1) ⟶ comparison.obj (op y_0) := ⟨φ.op, hsec_eq⟩
  let β : y_0 ⟶ y_1 := (comparison.preimage eHom).unop
  have hβ_map : (map bundle.proj).map β = φ :=
    Quiver.Hom.op_inj (congrArg (·.1) (comparison.map_preimage eHom))
  have hβ_base : β.base = 𝟙 b.unop := congrArg Hom.base hβ_map
  let α : (bundle.zero.app ⟨b⟩).toFunctor.obj w ⟶ (t.app ⟨b⟩).toFunctor.obj ⟨⟨f⟩⟩ :=
    β.fiber ≫ eqToHom (by rw [hβ_base]; rfl) ≫ (G.mapId ⟨b⟩).hom.toNatTrans.app y_1.fiber
  have hα_iso : IsIso α := (bundle.total.isGroupoid b.unop).all_isIso α
  let z : CategoricalPullback (bundle.zero.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
    { fst := w
      snd := ⟨⟨f⟩⟩
      iso := @asIso _ _ _ _ α hα_iso }
  have hq_eq : ((bundleZeroPsi bundle T t b).obj z).down.as = q := by
    have hCI := bundleZero_isClosedImmersion bundle T t
    have : Mono (bundleZeroScheme bundle T t).hom := inferInstance
    apply (cancel_mono (bundleZeroScheme bundle T t).hom).mp
    change Limits.pullback.lift f f _ ≫ Limits.pullback.snd _ _ = f
    exact Limits.pullback.lift_snd _ _ _
  exact ⟨z, ⟨⟨⟨hq_eq⟩, ⟨hq_eq.symm⟩, discreteHom_eq _ _, discreteHom_eq _ _⟩⟩⟩

private lemma bundleZeroPsi_isEquivalence {X : StackInGroupoids.{u}} {hX : IsDeligneMumford X}
    {r : ℕ} {E : StackFiniteLocallyFreeModule X}
    (bundle : BundleTotalGeography X hX r E)
    (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) bundle.total)
    (b : Scheme.{u}ᵒᵖ) :
    (bundleZeroPsi bundle T t b).IsEquivalence := by
  have := bundleZeroPsi_faithful bundle T t b
  have := bundleZeroPsi_full bundle T t b
  have := bundleZeroPsi_essSurj bundle T t b
  exact {}

private theorem bundleZeroPsi_naturality_eq {X : StackInGroupoids.{u}} {hX : IsDeligneMumford X}
    {r : ℕ} {E : StackFiniteLocallyFreeModule X}
    (bundle : BundleTotalGeography X hX r E)
    (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) bundle.total)
    {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b')
    (z : CategoricalPullback (bundle.zero.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor) :
    ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} bundle.zero t u ⋙
        bundleZeroPsi bundle T t b').obj z).down.as =
      ((bundleZeroPsi bundle T t b ⋙
        ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
          (yoneda.obj (bundleZeroScheme bundle T t).left)).map u.toLoc).toFunctor).obj z).down.as := by
  have hCI := bundleZero_isClosedImmersion bundle T t
  have : Mono (bundleZeroScheme bundle T t).hom := inferInstance
  apply (cancel_mono (bundleZeroScheme bundle T t).hom).mp
  change Limits.pullback.lift (u.unop ≫ z.snd.down.as) (u.unop ≫ z.snd.down.as) _ ≫
      Limits.pullback.snd _ _ =
    (u.unop ≫ Limits.pullback.lift z.snd.down.as z.snd.down.as _) ≫ Limits.pullback.snd _ _
  erw [Limits.pullback.lift_snd, Category.assoc, Limits.pullback.lift_snd]

private noncomputable def bundleZeroPsi_naturality {X : StackInGroupoids.{u}}
    {hX : IsDeligneMumford X} {r : ℕ} {E : StackFiniteLocallyFreeModule X}
    (bundle : BundleTotalGeography X hX r E)
    (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) bundle.total)
    {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b') :
    TauCeti.Stack.twoFiberProduct.map.{u + 1, u} bundle.zero t u ⋙
        bundleZeroPsi bundle T t b' ≅
      bundleZeroPsi bundle T t b ⋙
        ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
          (yoneda.obj (bundleZeroScheme bundle T t).left)).map u.toLoc).toFunctor :=
  natIsoOfPresheafEq _ _ (bundleZeroPsi_naturality_eq bundle T t u)

/-- For any test scheme `t : schemeStack T ⟶ bundle.total`, the 2-fibre product of the zero
section `bundle.zero : X ⟶ bundle.total` along `t` is represented by a closed subscheme
`Z ⟶ T` (the equalizer of `t` and the scheme zero section in the affine total space over `T`). -/
public theorem bundle_zero_spaceRep {X : StackInGroupoids.{u}} {hX : IsDeligneMumford X} {r : ℕ}
    {E : StackFiniteLocallyFreeModule X}
    (bundle : BundleTotalGeography X hX r E)
    (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) bundle.total) :
    ∃ (Z : Scheme.{u}) (j : Z ⟶ T) (_ : AlgebraicGeometry.IsClosedImmersion j)
      (R : SpaceRep bundle.zero t) (hSpace : R.space = yoneda.obj Z),
      eqToHom hSpace.symm ≫ R.toBase = yoneda.map j := by
  let ZObj := bundleZeroScheme bundle T t
  have : ∀ b, (bundleZeroPsi bundle T t b).IsEquivalence := bundleZeroPsi_isEquivalence bundle T t
  let eΨ (b : Scheme.{u}ᵒᵖ) := (bundleZeroPsi bundle T t b).asEquivalence
  let R : SpaceRep bundle.zero t :=
    { space := yoneda.obj ZObj.left
      isAlgebraicSpace := Spaces.IsAlgebraicSpace.yoneda_obj ZObj.left
      equiv := fun b => (eΨ b).inverse
      isEquivalence := fun b => (eΨ b).isEquivalence_inverse
      naturality := fun {b b'} u =>
        let a := ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj ZObj.left)).map u.toLoc).toFunctor
        let c := TauCeti.Stack.twoFiberProduct.map.{u + 1, u} bundle.zero t u
        calc a ⋙ (eΨ b').inverse
            ≅ (eΨ b).inverse ⋙ ((eΨ b).functor ⋙ a) ⋙ (eΨ b').inverse :=
              (Functor.leftUnitor _).symm ≪≫
                Functor.isoWhiskerRight (eΨ b).counitIso.symm _ ≪≫
                Functor.associator _ _ _ ≪≫
                Functor.isoWhiskerLeft _ (Functor.associator _ _ _).symm
          _ ≅ (eΨ b).inverse ⋙ (c ⋙ (eΨ b').functor) ⋙ (eΨ b').inverse :=
              Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight (bundleZeroPsi_naturality bundle T t u).symm _)
          _ ≅ (eΨ b).inverse ⋙ c :=
              Functor.isoWhiskerLeft _ (Functor.associator _ _ _ ≪≫
                Functor.isoWhiskerLeft _ (eΨ b').unitIso.symm ≪≫
                Functor.rightUnitor _) }
  refine ⟨ZObj.left, ZObj.hom, bundleZero_isClosedImmersion bundle T t, R, rfl, ?_⟩
  ext b q
  let z := (eΨ b).inverse.obj ⟨⟨q⟩⟩
  have hqz : ((bundleZeroPsi bundle T t b).obj z).down.as = q :=
    Discrete.eq_of_hom ((eΨ b).counitIso.hom.app ⟨⟨q⟩⟩)
  change z.snd.down.as = q ≫ ZObj.hom
  have h := congrArg (· ≫ ZObj.hom) hqz
  exact (Limits.pullback.lift_snd _ _ _).symm.trans h

private lemma proj_comp_naturality_hom_app {X Y Z : SchPseudofunctor.{u}}
    (f : X ⟶ Y) (p : Y ⟶ Z) {c c' : Scheme.{u}ᵒᵖ} (v : c ⟶ c') (x : X.obj ⟨c⟩) :
    ((f ≫ p).naturality v.toLoc).hom.toNatTrans.app x =
      (p.app ⟨c'⟩).toFunctor.map ((f.naturality v.toLoc).hom.toNatTrans.app x) ≫
        (p.naturality v.toLoc).hom.toNatTrans.app ((f.app ⟨c⟩).toFunctor.obj x) := by
  have h := Pseudofunctor.StrongTrans.comp_naturality_hom_app f p v.toLoc x
  exact h

private lemma proj_comp_naturality_inv_app {X Y Z : SchPseudofunctor.{u}}
    (f : X ⟶ Y) (p : Y ⟶ Z) {c c' : Scheme.{u}ᵒᵖ} (v : c ⟶ c') (x : X.obj ⟨c⟩) :
    (p.naturality v.toLoc).hom.toNatTrans.app ((f.app ⟨c⟩).toFunctor.obj x) ≫
        ((f ≫ p).naturality v.toLoc).inv.toNatTrans.app x =
      (p.app ⟨c'⟩).toFunctor.map ((f.naturality v.toLoc).inv.toNatTrans.app x) := by
  let eFP := (Cat.Hom.toNatIso ((f ≫ p).naturality v.toLoc)).app x
  let eF := (Cat.Hom.toNatIso (f.naturality v.toLoc)).app x
  have hhom : eFP.hom = (p.app ⟨c'⟩).toFunctor.map eF.hom ≫
      (p.naturality v.toLoc).hom.toNatTrans.app ((f.app ⟨c⟩).toFunctor.obj x) :=
    proj_comp_naturality_hom_app f p v x
  have h1 : (p.app ⟨c'⟩).toFunctor.map eF.hom ≫
      ((p.naturality v.toLoc).hom.toNatTrans.app ((f.app ⟨c⟩).toFunctor.obj x) ≫ eFP.inv) =
      𝟙 _ :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ eFP.inv) hhom.symm).trans eFP.hom_inv_id)
  have h2 : (p.app ⟨c'⟩).toFunctor.map eF.inv ≫
      ((p.app ⟨c'⟩).toFunctor.map eF.hom ≫
        ((p.naturality v.toLoc).hom.toNatTrans.app ((f.app ⟨c⟩).toFunctor.obj x) ≫ eFP.inv)) =
      (p.app ⟨c'⟩).toFunctor.map eF.inv :=
    (congrArg ((p.app ⟨c'⟩).toFunctor.map eF.inv ≫ ·) h1).trans (Category.comp_id _)
  have h3 : (p.app ⟨c'⟩).toFunctor.map eF.inv ≫ (p.app ⟨c'⟩).toFunctor.map eF.hom = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, eF.inv_hom_id, CategoryTheory.Functor.map_id]
  have h4 := (Category.assoc _ _ _).trans h2
  rw [h3, Category.id_comp] at h4
  exact h4

private lemma map_vcomp_map {X Y Z : SchPseudofunctor.{u}}
    (f : X.StrongTrans Y) (p : Y.StrongTrans Z) {a b : ∫ᶜ X} (φ : a ⟶ b) :
    (map p).map ((map f).map φ) = (map (f.vcomp p)).map φ := by
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
  change (p.app ⟨op a.base⟩).toFunctor.map
      ((f.app ⟨op a.base⟩).toFunctor.map φ.fiber ≫
        (f.naturality φ.base.op.toLoc).hom.toNatTrans.app b.fiber) ≫
      (p.naturality φ.base.op.toLoc).hom.toNatTrans.app ((f.app ⟨op b.base⟩).toFunctor.obj b.fiber) =
    (((f.vcomp p).app ⟨op a.base⟩).toFunctor.map φ.fiber ≫
      ((f.vcomp p).naturality φ.base.op.toLoc).hom.toNatTrans.app b.fiber) ≫ eqToHom rfl
  rw [CategoryTheory.Functor.map_comp, Category.assoc, eqToHom_refl, Category.comp_id]
  exact congrArg (_ ≫ ·) (proj_comp_naturality_hom_app f p φ.base.op b.fiber).symm

private noncomputable def projPB {X : StackInGroupoids.{u}} {hX : IsDeligneMumford X} {r : ℕ}
    {E : StackFiniteLocallyFreeModule X}
    (bundle : BundleTotalGeography X hX r E) {T : Scheme.{u}}
    (a b : StackInGroupoids.Hom (schemeStack T) bundle.total) (c : Scheme.{u}ᵒᵖ) :
    CategoricalPullback (a.app ⟨c⟩).toFunctor (b.app ⟨c⟩).toFunctor ⥤
      CategoricalPullback ((a.vcomp bundle.proj).app ⟨c⟩).toFunctor
        ((b.vcomp bundle.proj).app ⟨c⟩).toFunctor :=
  Stacks.CategoryTheory.Limits.CategoricalPullback.mapBase (a.app ⟨c⟩).toFunctor (b.app ⟨c⟩).toFunctor
    (bundle.proj.app ⟨c⟩).toFunctor

private noncomputable def projPB_map_iso {X : StackInGroupoids.{u}} {hX : IsDeligneMumford X} {r : ℕ}
    {E : StackFiniteLocallyFreeModule X}
    (bundle : BundleTotalGeography X hX r E) {T : Scheme.{u}}
    (a b : StackInGroupoids.Hom (schemeStack T) bundle.total)
    {c c' : Scheme.{u}ᵒᵖ} (v : c ⟶ c')
    (z : CategoricalPullback (a.app ⟨c⟩).toFunctor (b.app ⟨c⟩).toFunctor) :
    (projPB bundle a b c').obj ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a b v).obj z) ≅
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (a.vcomp bundle.proj) (b.vcomp bundle.proj) v).obj
        ((projPB bundle a b c).obj z) :=
  CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
    change ((a.vcomp bundle.proj).app ⟨c'⟩).toFunctor.map (𝟙 _) ≫
        (((a.vcomp bundle.proj).naturality v.toLoc).hom.toNatTrans.app z.fst ≫
          (X.toSchPseudofunctor.map v.toLoc).toFunctor.map
            ((bundle.proj.app ⟨c⟩).toFunctor.map z.iso.hom) ≫
          ((b.vcomp bundle.proj).naturality v.toLoc).inv.toNatTrans.app z.snd) =
      (bundle.proj.app ⟨c'⟩).toFunctor.map
        ((a.naturality v.toLoc).hom.toNatTrans.app z.fst ≫
          (bundle.total.toSchPseudofunctor.map v.toLoc).toFunctor.map z.iso.hom ≫
          (b.naturality v.toLoc).inv.toNatTrans.app z.snd) ≫
        ((b.vcomp bundle.proj).app ⟨c'⟩).toFunctor.map (𝟙 _)
    erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
      Category.id_comp, Category.comp_id]
    have hna := proj_comp_naturality_hom_app a bundle.proj v z.fst
    have hnb := proj_comp_naturality_inv_app b bundle.proj v z.snd
    have hnat_proj : (bundle.proj.naturality v.toLoc).hom.toNatTrans.app
          ((a.app ⟨c⟩).toFunctor.obj z.fst) ≫
        (X.toSchPseudofunctor.map v.toLoc).toFunctor.map
          ((bundle.proj.app ⟨c⟩).toFunctor.map z.iso.hom) =
        (bundle.proj.app ⟨c'⟩).toFunctor.map
          ((bundle.total.toSchPseudofunctor.map v.toLoc).toFunctor.map z.iso.hom) ≫
        (bundle.proj.naturality v.toLoc).hom.toNatTrans.app ((b.app ⟨c⟩).toFunctor.obj z.snd) :=
      ((bundle.proj.naturality v.toLoc).hom.toNatTrans.naturality z.iso.hom).symm
    have hstep1 :=
      (congrArg (· ≫ (X.toSchPseudofunctor.map v.toLoc).toFunctor.map
        ((bundle.proj.app ⟨c⟩).toFunctor.map z.iso.hom) ≫
        ((b.vcomp bundle.proj).naturality v.toLoc).inv.toNatTrans.app z.snd) hna).trans
        (Category.assoc _ _ _)
    have hstep2 :=
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ ((b.vcomp bundle.proj).naturality v.toLoc).inv.toNatTrans.app z.snd)
          hnat_proj).trans (Category.assoc _ _ _))).trans
        (congrArg (_ ≫ ·) hnb)
    have hstep3 := hstep1.trans (congrArg (_ ≫ ·) hstep2)
    refine hstep3.trans ?_
    exact (congrArg (_ ≫ ·) (CategoryTheory.Functor.map_comp _ _ _).symm).trans
      (CategoryTheory.Functor.map_comp _ _ _).symm)

/-- For any two `T`-points `a, b : schemeStack T ⟶ bundle.total` of a vector bundle total stack,
the induced morphism `R.isomSpace ⟶ R'.isomSpace` to the isomorphism space of their projections
`a.vcomp bundle.proj, b.vcomp bundle.proj` in `X` is a closed immersion of algebraic spaces over `T`. -/
public theorem bundle_isomSpace_closedImmersion {X : StackInGroupoids.{u}} {hX : IsDeligneMumford X}
    {r : ℕ} {E : StackFiniteLocallyFreeModule X}
    (bundle : BundleTotalGeography X hX r E) {T : Scheme.{u}}
    (a b : StackInGroupoids.Hom (schemeStack T) bundle.total)
    (R : SpaceRep a b)
    (R' : SpaceRep (a.vcomp bundle.proj) (b.vcomp bundle.proj)) :
    ∃ i : R.isomSpace ⟶ R'.isomSpace,
      MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion i ∧
        i ≫ R'.isomToBase = R.isomToBase := by
  let F := X.toSchPseudofunctor
  let G := bundle.total.toSchPseudofunctor
  let P := PresheafOfModules.presheaf (SheafOfModules.val E.carrier) ⋙
    CategoryTheory.forget AddCommGrpCat
  let comparison : (∫ᶜ G)ᵒᵖ ⥤ P.Elements :=
    { obj := fun y => ⟨bundle.universal.1 y⟩
      map := fun f => ⟨(map bundle.proj).op.map f, bundle.universal.2 f⟩ }
  have hCompEq : comparison.IsEquivalence := by
    have h := bundle.represents
    rw [sectionElementsPrecomp_def] at h
    exact h
  let a' : StackInGroupoids.Hom (schemeStack T) X := a.vcomp bundle.proj
  let b' : StackInGroupoids.Hom (schemeStack T) X := b.vcomp bundle.proj
  let eR (c : Scheme.{u}ᵒᵖ) :=
    have := R.isEquivalence c
    (R.equiv c).asEquivalence
  let eR' (c : Scheme.{u}ᵒᵖ) :=
    have := R'.isEquivalence c
    (R'.equiv c).asEquivalence
  -- Build the induced map `mSpace : R.space ⟶ R'.space`.
  let mSpace : R.space ⟶ R'.space :=
    { app := fun c => TypeCat.ofHom fun u =>
        ((eR' c).inverse.obj ((projPB bundle a b c).obj ((R.equiv c).obj ⟨⟨u⟩⟩))).down.as
      naturality := fun {c c'} v => by
        ext u
        let z := (R.equiv c).obj ⟨⟨u⟩⟩
        let w : (Pseudofunctor.ofPresheaf.{u + 1} R'.space).obj ⟨c⟩ :=
          (eR' c).inverse.obj ((projPB bundle a b c).obj z)
        have h1 : (R'.equiv c').obj ⟨⟨R'.space.map v w.down.as⟩⟩ ≅
            (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a' b' v).obj ((R'.equiv c).obj w) :=
          (R'.naturality v).app w
        have h2 : (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a' b' v).obj ((R'.equiv c).obj w) ≅
            (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a' b' v).obj ((projPB bundle a b c).obj z) :=
          (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a' b' v).mapIso
            ((eR' c).counitIso.app ((projPB bundle a b c).obj z))
        have h3 : (projPB bundle a b c').obj
              ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a b v).obj z) ≅
            (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a' b' v).obj ((projPB bundle a b c).obj z) :=
          projPB_map_iso bundle a b v z
        have h4 : (projPB bundle a b c').obj ((R.equiv c').obj ⟨⟨R.space.map v u⟩⟩) ≅
            (projPB bundle a b c').obj
              ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a b v).obj z) :=
          (projPB bundle a b c').mapIso ((R.naturality v).app ⟨⟨u⟩⟩)
        have h5 : (R'.equiv c').obj
              ((eR' c').inverse.obj ((projPB bundle a b c').obj ((R.equiv c').obj ⟨⟨R.space.map v u⟩⟩))) ≅
            (projPB bundle a b c').obj ((R.equiv c').obj ⟨⟨R.space.map v u⟩⟩) :=
          (eR' c').counitIso.app _
        have hiso : (R'.equiv c').obj ⟨⟨R'.space.map v w.down.as⟩⟩ ≅
            (R'.equiv c').obj
              ((eR' c').inverse.obj ((projPB bundle a b c').obj ((R.equiv c').obj ⟨⟨R.space.map v u⟩⟩))) :=
          h1 ≪≫ h2 ≪≫ h3.symm ≪≫ h4.symm ≪≫ h5.symm
        have hpre := (eR' c').fullyFaithfulFunctor.preimageIso hiso
        exact (Discrete.eq_of_hom hpre.hom).symm }
  have hm_src : mSpace ≫ R'.toSource = R.toSource := by
    ext c u
    have hco := (eR' c).counitIso.app ((projPB bundle a b c).obj ((R.equiv c).obj ⟨⟨u⟩⟩))
    exact Discrete.eq_of_hom hco.hom.fst
  have hm_base : mSpace ≫ R'.toBase = R.toBase := by
    ext c u
    have hco := (eR' c).counitIso.app ((projPB bundle a b c).obj ((R.equiv c).obj ⟨⟨u⟩⟩))
    exact Discrete.eq_of_hom hco.hom.snd
  -- Induce `i : R.isomSpace ⟶ R'.isomSpace` on equalizers.
  let i : R.isomSpace ⟶ R'.isomSpace :=
    equalizer.lift (equalizer.ι R.toSource R.toBase ≫ mSpace) (by
      erw [Category.assoc, Category.assoc, hm_src, hm_base]
      exact equalizer.condition R.toSource R.toBase)
  have hi_ι : i ≫ equalizer.ι R'.toSource R'.toBase =
      equalizer.ι R.toSource R.toBase ≫ mSpace :=
    equalizer.lift_ι _ _
  have hi_base : i ≫ R'.isomToBase = R.isomToBase := by
    change i ≫ equalizer.ι R'.toSource R'.toBase ≫ R'.toBase =
      equalizer.ι R.toSource R.toBase ≫ R.toBase
    erw [← Category.assoc, hi_ι, Category.assoc, hm_base]
    rfl
  -- Pointwise injectivity of `mSpace` (hence of `i`) from faithfulness of `comparison`.
  have hm_inj : ∀ (c : Scheme.{u}ᵒᵖ) {u₁ u₂ : R.space.obj c},
      mSpace.app c u₁ = mSpace.app c u₂ → u₁ = u₂ := by
    intro c u₁ u₂ heq
    let z₁ := (R.equiv c).obj ⟨⟨u₁⟩⟩
    let z₂ := (R.equiv c).obj ⟨⟨u₂⟩⟩
    have h1 := (eR' c).counitIso.app ((projPB bundle a b c).obj z₁)
    have h2 := (eR' c).counitIso.app ((projPB bundle a b c).obj z₂)
    have hmid : (R'.equiv c).obj ⟨⟨mSpace.app c u₁⟩⟩ ≅ (R'.equiv c).obj ⟨⟨mSpace.app c u₂⟩⟩ :=
      eqToIso (congrArg (fun q => (R'.equiv c).obj ⟨⟨q⟩⟩) heq)
    let iso' : (projPB bundle a b c).obj z₁ ≅ (projPB bundle a b c).obj z₂ :=
      h1.symm ≪≫ hmid ≪≫ h2
    have hfst : z₁.fst = z₂.fst := ULift.ext (Discrete.ext (Discrete.eq_of_hom iso'.hom.fst))
    have hsnd : z₁.snd = z₂.snd := ULift.ext (Discrete.ext (Discrete.eq_of_hom iso'.hom.snd))
    let β₁ : (⟨c.unop, (a.app ⟨c⟩).toFunctor.obj z₁.fst⟩ : ∫ᶜ G) ⟶
        ⟨c.unop, (b.app ⟨c⟩).toFunctor.obj z₂.snd⟩ :=
      fiberHom (F := G) ((a.app ⟨c⟩).toFunctor.map (eqToHom hfst) ≫ z₂.iso.hom)
    let β₂ : (⟨c.unop, (a.app ⟨c⟩).toFunctor.obj z₁.fst⟩ : ∫ᶜ G) ⟶
        ⟨c.unop, (b.app ⟨c⟩).toFunctor.obj z₂.snd⟩ :=
      fiberHom (F := G) (z₁.iso.hom ≫ (b.app ⟨c⟩).toFunctor.map (eqToHom hsnd))
    have hproj_eq : (bundle.proj.app ⟨c⟩).toFunctor.map
          ((a.app ⟨c⟩).toFunctor.map (eqToHom hfst) ≫ z₂.iso.hom) =
        (bundle.proj.app ⟨c⟩).toFunctor.map
          (z₁.iso.hom ≫ (b.app ⟨c⟩).toFunctor.map (eqToHom hsnd)) := by
      have hw := iso'.hom.w
      have hfst_eq : iso'.hom.fst = eqToHom hfst := discreteHom_eq _ _
      have hsnd_eq : iso'.hom.snd = eqToHom hsnd := discreteHom_eq _ _
      rw [hfst_eq, hsnd_eq] at hw
      rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
      exact hw
    have hmap : (map bundle.proj).map β₁ = (map bundle.proj).map β₂ := by
      dsimp only [β₁, β₂]
      rw [map_fiberHom, map_fiberHom, hproj_eq]
    have hcomp : comparison.map β₁.op = comparison.map β₂.op :=
      CategoryTheory.Functor.Elements.Hom.ext (congrArg Quiver.Hom.op hmap)
    have hfib := fiberHom_injective (Quiver.Hom.op_inj (comparison.map_injective hcomp))
    let k : z₁ ⟶ z₂ := ⟨eqToHom hfst, eqToHom hsnd, hfib⟩
    exact Discrete.eq_of_hom ((eR c).fullyFaithfulFunctor.preimage k)
  have hi_mono : Mono i := by
    rw [NatTrans.mono_iff_mono_app]
    intro c
    rw [mono_iff_injective]
    intro x₁ x₂ hx
    have hι : (equalizer.ι R.toSource R.toBase).app c x₁ =
        (equalizer.ι R.toSource R.toBase).app c x₂ := by
      apply hm_inj c
      have h1 := congrArg (fun τ => τ.app c x₁) hi_ι
      have h2 := congrArg (fun τ => τ.app c x₂) hi_ι
      have h3 := congrArg ((equalizer.ι R'.toSource R'.toBase).app c) hx
      exact h1.symm.trans (h3.trans h2)
    have hmono_ι : Function.Injective ((equalizer.ι R.toSource R.toBase).app c) := by
      rw [← mono_iff_injective]
      exact (NatTrans.mono_iff_mono_app _).mp inferInstance c
    exact hmono_ι hι
  refine ⟨i, ?_, hi_base⟩
  -- Prove `MorphismProperty.presheaf @IsClosedImmersion i` via `MorphismProperty.relative.of_exists`.
  apply MorphismProperty.relative.of_exists
  intro S g
  let g_sp : yoneda.obj S ⟶ R'.space := g ≫ equalizer.ι R'.toSource R'.toBase
  let u0 : R'.space.obj (op S) := g_sp.app (op S) (𝟙 S)
  let z0 := (R'.equiv (op S)).obj ⟨⟨u0⟩⟩
  have hz0_eq : z0.fst = z0.snd := by
    have hcond := congrArg (fun τ => τ.app (op S) (𝟙 S))
      (congrArg (g ≫ ·) (equalizer.condition R'.toSource R'.toBase))
    have hsrc : (g_sp ≫ R'.toSource).app (op S) (𝟙 S) = z0.fst.down.as := rfl
    have hbase : (g_sp ≫ R'.toBase).app (op S) (𝟙 S) = z0.snd.down.as := rfl
    exact ULift.ext (Discrete.ext (hsrc.symm.trans (hcond.trans hbase)))
  let f : S ⟶ T := z0.snd.down.as
  let y_a : ∫ᶜ G := ⟨S, (a.app ⟨op S⟩).toFunctor.obj ⟨⟨f⟩⟩⟩
  let y_b : ∫ᶜ G := ⟨S, (b.app ⟨op S⟩).toFunctor.obj ⟨⟨f⟩⟩⟩
  let x_S : ∫ᶜ F := (map bundle.proj).obj y_a
  let α : (a'.app ⟨op S⟩).toFunctor.obj ⟨⟨f⟩⟩ ≅ (b'.app ⟨op S⟩).toFunctor.obj ⟨⟨f⟩⟩ :=
    ((a'.app ⟨op S⟩).toFunctor.mapIso (eqToIso hz0_eq.symm)) ≪≫ z0.iso
  let YObj := (MorphismProperty.Over.forget _ _ x_S.base).obj
    ((totalSpaceScheme x_S.base).obj (E.pullback x_S))
  let s_a : x_S.base ⟶ YObj.left := (bundleChart representationOf(bundle) x_S y_a (𝟙 x_S)).left
  let s_b : x_S.base ⟶ YObj.left :=
    (bundleChart representationOf(bundle) x_S y_b (fiberHom (F := F) α.inv)).left
  have hAff : IsAffineHom YObj.hom := ((totalSpaceScheme x_S.base).obj (E.pullback x_S)).prop
  have hSep : IsSeparated YObj.hom := IsSeparated.of_isAffineHom YObj.hom
  have hsa_sec : s_a ≫ YObj.hom = 𝟙 x_S.base := Over.w (bundleChart representationOf(bundle) x_S y_a (𝟙 x_S))
  have hsb_sec : s_b ≫ YObj.hom = 𝟙 x_S.base :=
    Over.w (bundleChart representationOf(bundle) x_S y_b (fiberHom (F := F) α.inv))
  have hsa_CI : AlgebraicGeometry.IsClosedImmersion s_a :=
    s_a.isClosedImmersion_of_comp_eq_id hsa_sec
  let Z : Scheme.{u} := Limits.pullback s_a s_b
  let j : Z ⟶ x_S.base := Limits.pullback.snd s_a s_b
  have hj_CI : AlgebraicGeometry.IsClosedImmersion j := inferInstance
  have hj_mono : Mono j := inferInstance
  have hpb_fst_eq_snd : Limits.pullback.fst s_a s_b = Limits.pullback.snd s_a s_b := by
    have hcond := congrArg (· ≫ YObj.hom) (Limits.pullback.condition (f := s_a) (g := s_b))
    have hcond' : Limits.pullback.fst s_a s_b ≫ 𝟙 x_S.base =
        Limits.pullback.snd s_a s_b ≫ 𝟙 x_S.base := by
      simpa [Category.assoc, hsa_sec, hsb_sec] using hcond
    exact (Category.comp_id _).symm.trans (hcond'.trans (Category.comp_id _))
  -- Key chart comparison for any `v : W ⟶ S`!
  have hkey : ∀ (W : Scheme.{u}) (v : W ⟶ S),
      let y_aW : ∫ᶜ G := ⟨W, (a.app ⟨op W⟩).toFunctor.obj ⟨⟨v ≫ f⟩⟩⟩
      let y_bW : ∫ᶜ G := ⟨W, (b.app ⟨op W⟩).toFunctor.obj ⟨⟨v ≫ f⟩⟩⟩
      let z_v := (R'.equiv (op W)).obj ⟨⟨R'.space.map v.op u0⟩⟩
      let hvfst : z_v.fst = ⟨⟨v ≫ f⟩⟩ := ULift.ext (Discrete.ext (by
        have hnat := Discrete.eq_of_hom ((R'.naturality v.op).hom.app ⟨⟨u0⟩⟩).fst
        have h1 : z0.fst.down.as = f := congrArg (fun t => t.down.as) hz0_eq
        exact hnat.trans (congrArg (v ≫ ·) h1)))
      let hvsnd : z_v.snd = ⟨⟨v ≫ f⟩⟩ := ULift.ext (Discrete.ext (by
        exact Discrete.eq_of_hom ((R'.naturality v.op).hom.app ⟨⟨u0⟩⟩).snd))
      let α_v : (a'.app ⟨op W⟩).toFunctor.obj ⟨⟨v ≫ f⟩⟩ ≅
          (b'.app ⟨op W⟩).toFunctor.obj ⟨⟨v ≫ f⟩⟩ :=
        (a'.app ⟨op W⟩).toFunctor.mapIso (eqToIso hvfst.symm) ≪≫
          z_v.iso ≪≫ (b'.app ⟨op W⟩).toFunctor.mapIso (eqToIso hvsnd)
      (∃ r_v : R.isomSpace.obj (op W), i.app (op W) r_v = g.app (op W) v) ↔
        v ≫ s_a = v ≫ s_b := by
    intro W v y_aW y_bW z_v hvfst hvsnd α_v
    -- Pullback morphisms `β_a : y_aW ⟶ y_a` and `β_b : y_bW ⟶ y_b`.
    let pullT : (⟨W, ⟨⟨v ≫ f⟩⟩⟩ : ∫ᶜ (schemeStack T).toSchPseudofunctor) ⟶ ⟨S, ⟨⟨f⟩⟩⟩ :=
      pullHom (F := (schemeStack T).toSchPseudofunctor) v ⟨⟨f⟩⟩
    let β_a : y_aW ⟶ y_a := (map a).map pullT
    let β_b : y_bW ⟶ y_b := (map b).map pullT
    let a_W : (map bundle.proj).obj y_aW ⟶ x_S := (map bundle.proj).map β_a
    let b_W : (map bundle.proj).obj y_bW ⟶ x_S :=
      (map bundle.proj).map β_b ≫ fiberHom (F := F) α.inv
    -- Commutativity `fiberHom α_v.hom ≫ b_W = a_W`.
    have hα_comm : fiberHom (F := F) α_v.hom ≫ b_W = a_W := by
      -- First compare `α_v` with the 2-fibre-product pullback of `α`.
      have hnat_iso := (R'.naturality v.op).app ⟨⟨u0⟩⟩
      have hzv_w := hnat_iso.hom.w
      have hfst_eq : hnat_iso.hom.fst = eqToHom (hvfst.trans (by
          apply ULift.ext; apply Discrete.ext; exact congrArg (v ≫ ·) (congrArg (·.down.as) hz0_eq).symm)) :=
        discreteHom_eq _ _
      have hsnd_eq : hnat_iso.hom.snd = eqToHom hvsnd := discreteHom_eq _ _
      have hα_v_eq : α_v.hom =
          (a'.naturality v.op.toLoc).hom.toNatTrans.app ⟨⟨f⟩⟩ ≫
            (F.map v.op.toLoc).toFunctor.map α.hom ≫
            (b'.naturality v.op.toLoc).inv.toNatTrans.app ⟨⟨f⟩⟩ := by
        have htw : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a' b' v.op).obj z0).iso.hom =
            (a'.naturality v.op.toLoc).hom.toNatTrans.app z0.fst ≫
              (F.map v.op.toLoc).toFunctor.map z0.iso.hom ≫
              (b'.naturality v.op.toLoc).inv.toNatTrans.app z0.snd :=
          twoFibreProduct_map_obj_iso_hom.{u, u + 1} a' b' v.op z0
        -- Naturality of `a'.naturality v.op.toLoc` on `eqToHom hz0_eq.symm`:
        have hna := ((a'.naturality v.op.toLoc).hom.toNatTrans).naturality (eqToHom hz0_eq.symm)
        -- Combine with `hzv_w`:
        dsimp only [α_v, α, Iso.trans_hom, CategoryTheory.Functor.mapIso_hom]
        have hstep1 : (a'.naturality v.op.toLoc).hom.toNatTrans.app ⟨⟨f⟩⟩ ≫
            (F.map v.op.toLoc).toFunctor.map
              ((a'.app ⟨op S⟩).toFunctor.map (eqToHom hz0_eq.symm) ≫ z0.iso.hom) ≫
            (b'.naturality v.op.toLoc).inv.toNatTrans.app ⟨⟨f⟩⟩ =
            (a'.app ⟨op W⟩).toFunctor.map
              (((schemeStack T).toSchPseudofunctor.map v.op.toLoc).toFunctor.map (eqToHom hz0_eq.symm)) ≫
            (a'.naturality v.op.toLoc).hom.toNatTrans.app z0.fst ≫
            (F.map v.op.toLoc).toFunctor.map z0.iso.hom ≫
            (b'.naturality v.op.toLoc).inv.toNatTrans.app z0.snd := by
          erw [CategoryTheory.Functor.map_comp, ← Category.assoc ((a'.naturality v.op.toLoc).hom.toNatTrans.app ⟨⟨f⟩⟩)]
          have hna' : (a'.naturality v.op.toLoc).hom.toNatTrans.app ⟨⟨f⟩⟩ ≫
              (F.map v.op.toLoc).toFunctor.map ((a'.app ⟨op S⟩).toFunctor.map (eqToHom hz0_eq.symm)) =
              (a'.app ⟨op W⟩).toFunctor.map
                (((schemeStack T).toSchPseudofunctor.map v.op.toLoc).toFunctor.map (eqToHom hz0_eq.symm)) ≫
              (a'.naturality v.op.toLoc).hom.toNatTrans.app z0.fst := hna.symm
          erw [← Category.assoc ((a'.naturality v.op.toLoc).hom.toNatTrans.app ⟨⟨f⟩⟩),
            hna', Category.assoc, Category.assoc]
          rfl
        have hcomp_eq : (a'.app ⟨op W⟩).toFunctor.map (eqToHom hvfst.symm) ≫
              z_v.iso.hom ≫ (b'.app ⟨op W⟩).toFunctor.map (eqToHom hvsnd) =
            (a'.app ⟨op W⟩).toFunctor.map
                ((schemeStack T).toSchPseudofunctor.map v.op.toLoc |>.toFunctor.map (eqToHom hz0_eq.symm)) ≫
              ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a' b' v.op).obj z0).iso.hom := by
          have h1 : (a'.app ⟨op W⟩).toFunctor.map hnat_iso.hom.fst ≫
                ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a' b' v.op).obj z0).iso.hom =
              z_v.iso.hom ≫ (b'.app ⟨op W⟩).toFunctor.map hnat_iso.hom.snd := hzv_w
          rw [hsnd_eq] at h1
          erw [← h1, ← Category.assoc, ← CategoryTheory.Functor.map_comp]
          congr 2
          exact discreteHom_eq _ _
        exact hcomp_eq.trans ((congrArg (_ ≫ ·) htw).trans hstep1.symm)
      -- Now lift `hα_v_eq` to `∫ᶜ F` via `map_pullHom` and `pullHom_comp_fiberHom`!
      have hma : a_W = (map a').map pullT := map_vcomp_map a bundle.proj pullT
      have hmb : (map bundle.proj).map β_b = (map b').map pullT := map_vcomp_map b bundle.proj pullT
      have hpa := map_pullHom a' v ⟨⟨f⟩⟩
      have hpb := map_pullHom b' v ⟨⟨f⟩⟩
      have hmid :
          fiberHom (F := F) α_v.hom ≫
            (fiberHom (F := F) ((b'.naturality v.op.toLoc).hom.toNatTrans.app ⟨⟨f⟩⟩) ≫
              pullHom (F := F) v ((b'.app ⟨op S⟩).toFunctor.obj ⟨⟨f⟩⟩)) =
          fiberHom (F := F) (α_v.hom ≫ (b'.naturality v.op.toLoc).hom.toNatTrans.app ⟨⟨f⟩⟩) ≫
            pullHom (F := F) v ((b'.app ⟨op S⟩).toFunctor.obj ⟨⟨f⟩⟩) :=
        (Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ _) (fiberHom_comp α_v.hom ((b'.naturality v.op.toLoc).hom.toNatTrans.app ⟨⟨f⟩⟩)))
      dsimp only [b_W]
      erw [hma, hmb, hpa, hpb, ← Category.assoc, hmid, Category.assoc,
        pullHom_comp_fiberHom v α.inv, ← Category.assoc, fiberHom_comp]
      congr 2
      have hcancel :
          ((F.map v.op.toLoc).toFunctor.map α.hom ≫
              (b'.naturality v.op.toLoc).inv.toNatTrans.app ⟨⟨f⟩⟩) ≫
            (b'.naturality v.op.toLoc).hom.toNatTrans.app ⟨⟨f⟩⟩ ≫
              (F.map v.op.toLoc).toFunctor.map α.inv = 𝟙 _ := by
        have hcd : (b'.naturality v.op.toLoc).inv.toNatTrans.app ⟨⟨f⟩⟩ ≫
            (b'.naturality v.op.toLoc).hom.toNatTrans.app ⟨⟨f⟩⟩ = 𝟙 _ :=
          Cat.Hom.inv_hom_id_toNatTrans_app (b'.naturality v.op.toLoc) ⟨⟨f⟩⟩
        have hcde : (b'.naturality v.op.toLoc).inv.toNatTrans.app ⟨⟨f⟩⟩ ≫
            ((b'.naturality v.op.toLoc).hom.toNatTrans.app ⟨⟨f⟩⟩ ≫
              (F.map v.op.toLoc).toFunctor.map α.inv) =
            (F.map v.op.toLoc).toFunctor.map α.inv :=
          (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hcd).trans (Category.id_comp _))
        exact (Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) hcde).trans
            ((CategoryTheory.Functor.map_comp _ _ _).symm.trans
              ((congrArg ((F.map v.op.toLoc).toFunctor.map) α.hom_inv_id).trans
                (CategoryTheory.Functor.map_id _ _))))
      exact (congrArg (fun k =>
          (k ≫ (b'.naturality v.op.toLoc).hom.toNatTrans.app ⟨⟨f⟩⟩) ≫
            (F.map v.op.toLoc).toFunctor.map α.inv) hα_v_eq).trans
        ((Category.assoc _ _ _).trans
          ((Category.assoc _ _ _).trans
            ((congrArg (_ ≫ ·) hcancel).trans (Category.comp_id _))))
    have hchart_a : (bundleChart representationOf(bundle) x_S y_aW a_W).left = v ≫ s_a := by
      have h := congrArg Over.Hom.left (bundleChart_natural representationOf(bundle) x_S a_W (𝟙 x_S) β_a (Category.comp_id _))
      exact h.symm
    have hchart_b : (bundleChart representationOf(bundle) x_S y_bW b_W).left = v ≫ s_b := by
      have h := congrArg Over.Hom.left
        (bundleChart_natural representationOf(bundle) x_S (y₁ := y_bW) (y₂ := y_b) b_W
          (fiberHom (F := F) α.inv) β_b rfl)
      exact h.symm
    constructor
    · rintro ⟨r_v, hr_v⟩
      let u_v : R.space.obj (op W) := (equalizer.ι R.toSource R.toBase).app (op W) r_v
      let z_r := (R.equiv (op W)).obj ⟨⟨u_v⟩⟩
      have hm_eq : mSpace.app (op W) u_v = R'.space.map v.op u0 := by
        have h1 := congrArg (fun τ => τ.app (op W) r_v) hi_ι
        have h2 := congrArg ((equalizer.ι R'.toSource R'.toBase).app (op W)) hr_v
        have h3 : g_sp.app (op W) v = R'.space.map v.op u0 := by
          have hn := congrArg (fun φ => φ (𝟙 S)) (g_sp.naturality v.op)
          exact (congrArg (g_sp.app (op W)) (Category.comp_id v)).symm.trans hn
        exact h1.symm.trans (h2.trans h3)
      have hco := (eR' (op W)).counitIso.app ((projPB bundle a b (op W)).obj z_r)
      have hmid : (R'.equiv (op W)).obj ⟨⟨mSpace.app (op W) u_v⟩⟩ ≅ z_v :=
        eqToIso (congrArg (fun q => (R'.equiv (op W)).obj ⟨⟨q⟩⟩) hm_eq)
      let iso' : (projPB bundle a b (op W)).obj z_r ≅ z_v := hco.symm ≪≫ hmid
      have hrfst : z_r.fst = ⟨⟨v ≫ f⟩⟩ :=
        (ULift.ext (Discrete.ext (Discrete.eq_of_hom iso'.hom.fst))).trans hvfst
      have hrsnd : z_r.snd = ⟨⟨v ≫ f⟩⟩ :=
        (ULift.ext (Discrete.ext (Discrete.eq_of_hom iso'.hom.snd))).trans hvsnd
      let ψ : (a.app ⟨op W⟩).toFunctor.obj ⟨⟨v ≫ f⟩⟩ ⟶
          (b.app ⟨op W⟩).toFunctor.obj ⟨⟨v ≫ f⟩⟩ :=
        (a.app ⟨op W⟩).toFunctor.map (eqToHom hrfst.symm) ≫ z_r.iso.hom ≫
          (b.app ⟨op W⟩).toFunctor.map (eqToHom hrsnd)
      have hψ_proj : (bundle.proj.app ⟨op W⟩).toFunctor.map ψ = α_v.hom := by
        have hw := iso'.hom.w
        have hs1 : iso'.hom.snd ≫ eqToHom hvsnd = eqToHom hrsnd := discreteHom_eq _ _
        have hf1 : eqToHom hrfst ≫ eqToHom hvfst.symm = iso'.hom.fst := discreteHom_eq _ _
        dsimp only [ψ, α_v, Iso.trans_hom, CategoryTheory.Functor.mapIso_hom]
        rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
        have h1 : (a'.app ⟨op W⟩).toFunctor.map (eqToHom hrfst) ≫
              (a'.app ⟨op W⟩).toFunctor.map (eqToHom hvfst.symm) ≫
                z_v.iso.hom ≫ (b'.app ⟨op W⟩).toFunctor.map (eqToHom hvsnd) =
            (bundle.proj.app ⟨op W⟩).toFunctor.map z_r.iso.hom ≫
              (b'.app ⟨op W⟩).toFunctor.map (eqToHom hrsnd) := by
          erw [← Category.assoc, ← CategoryTheory.Functor.map_comp, hf1,
            ← Category.assoc, hw, Category.assoc, ← CategoryTheory.Functor.map_comp, hs1]
          rfl
        have h2 := congrArg ((a'.app ⟨op W⟩).toFunctor.map (eqToHom hrfst.symm) ≫ ·) h1
        erw [← Category.assoc, ← CategoryTheory.Functor.map_comp, eqToHom_trans,
          eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp] at h2
        exact h2.symm
      let β_ψ : y_aW ⟶ y_bW := fiberHom (F := G) ψ
      have hβ_comm : (map bundle.proj).map β_ψ ≫ b_W = a_W := by
        dsimp only [β_ψ]
        rw [map_fiberHom, hψ_proj]
        exact hα_comm
      have hnat_ψ := congrArg Over.Hom.left (bundleChart_natural representationOf(bundle) x_S a_W b_W β_ψ hβ_comm)
      have h1 : (bundleChart representationOf(bundle) x_S y_aW a_W).left = (bundleChart representationOf(bundle) x_S y_bW b_W).left :=
        hnat_ψ.symm.trans (Category.id_comp _)
      exact hchart_a.symm.trans (h1.trans hchart_b)
    · intro hv_eq
      let φ : (map bundle.proj).obj y_aW ⟶ (map bundle.proj).obj y_bW :=
        fiberHom (F := F) α_v.hom
      have hOver_chart : Over.homMk φ.base (by change φ.base ≫ b_W.base = a_W.base; exact Category.id_comp _) ≫
          bundleChart representationOf(bundle) x_S y_bW b_W = bundleChart representationOf(bundle) x_S y_aW a_W := by
        apply Over.OverMorphism.ext
        change 𝟙 W ≫ (bundleChart representationOf(bundle) x_S y_bW b_W).left = (bundleChart representationOf(bundle) x_S y_aW a_W).left
        exact (Category.id_comp _).trans (hchart_b.trans (hv_eq.symm.trans hchart_a.symm))
      have hsec_eq := bundleChart_sec_eq_of_eq representationOf(bundle) x_S a_W b_W φ hα_comm hOver_chart
      let eHom : comparison.obj (op y_bW) ⟶ comparison.obj (op y_aW) := ⟨φ.op, hsec_eq⟩
      let β : y_aW ⟶ y_bW := (comparison.preimage eHom).unop
      have hβ_map : (map bundle.proj).map β = φ :=
        Quiver.Hom.op_inj (congrArg (·.1) (comparison.map_preimage eHom))
      have hβ_base : β.base = 𝟙 W := congrArg Hom.base hβ_map
      let ψ : (a.app ⟨op W⟩).toFunctor.obj ⟨⟨v ≫ f⟩⟩ ⟶
          (b.app ⟨op W⟩).toFunctor.obj ⟨⟨v ≫ f⟩⟩ :=
        β.fiber ≫ eqToHom (by rw [hβ_base]; rfl) ≫ (G.mapId ⟨op W⟩).hom.toNatTrans.app y_bW.fiber
      have hβ_eq : β = fiberHom (F := G) ψ := by
        refine Pseudofunctor.CoGrothendieck.Hom.ext β (fiberHom (F := G) ψ) hβ_base ?_
        dsimp only [ψ, fiberHom]
        have hinv := Cat.Hom.hom_inv_id_toNatTrans_app (G.mapId ⟨op W⟩) y_bW.fiber
        erw [Category.assoc, Category.assoc, Category.assoc,
          ← Category.assoc ((G.mapId ⟨op W⟩).hom.toNatTrans.app y_bW.fiber),
          hinv, Category.id_comp, eqToHom_trans, eqToHom_refl, Category.comp_id]
      have hψ_proj : (bundle.proj.app ⟨op W⟩).toFunctor.map ψ = α_v.hom := by
        apply fiberHom_injective (F := F)
        rw [← map_fiberHom bundle.proj ψ, ← hβ_eq]
        exact hβ_map
      have hψ_iso : IsIso ψ := (bundle.total.isGroupoid W).all_isIso ψ
      let z_r : CategoricalPullback (a.app ⟨op W⟩).toFunctor (b.app ⟨op W⟩).toFunctor :=
        ⟨⟨⟨v ≫ f⟩⟩, ⟨⟨v ≫ f⟩⟩, @asIso _ _ _ _ ψ hψ_iso⟩
      let u_v : R.space.obj (op W) := ((eR (op W)).inverse.obj z_r).down.as
      have hu_src : R.toSource.app (op W) u_v = v ≫ f :=
        Discrete.eq_of_hom ((eR (op W)).counitIso.app z_r).hom.fst
      have hu_base : R.toBase.app (op W) u_v = v ≫ f :=
        Discrete.eq_of_hom ((eR (op W)).counitIso.app z_r).hom.snd
      -- `u_v` lifts to `R.isomSpace.obj (op W)` via `yoneda`.
      let u_hom : yoneda.obj W ⟶ R.space := yonedaEquiv.symm u_v
      let r_hom : yoneda.obj W ⟶ R.isomSpace :=
        equalizer.lift u_hom (by
          apply yonedaEquiv.injective
          simp only [yonedaEquiv_comp, u_hom, Equiv.apply_symm_apply]
          exact hu_src.trans hu_base.symm)
      refine ⟨r_hom.app (op W) (𝟙 W), ?_⟩
      -- Show `i.app (op W) (r_hom.app (op W) (𝟙 W)) = g.app (op W) v` via `equalizer.ι`.
      have hmono_ι' : Function.Injective ((equalizer.ι R'.toSource R'.toBase).app (op W)) := by
        rw [← mono_iff_injective]
        exact (NatTrans.mono_iff_mono_app _).mp inferInstance (op W)
      apply hmono_ι'
      have h1 : (equalizer.ι R'.toSource R'.toBase).app (op W) (i.app (op W) (r_hom.app (op W) (𝟙 W))) =
          mSpace.app (op W) u_v := by
        have ha1 := congrArg (fun τ => τ.app (op W) (r_hom.app (op W) (𝟙 W))) hi_ι
        have hr_ι : r_hom ≫ equalizer.ι R.toSource R.toBase = u_hom := equalizer.lift_ι u_hom _
        have ha2 := congrArg (fun τ => τ.app (op W) (𝟙 W)) hr_ι
        have ha3 : u_hom.app (op W) (𝟙 W) = u_v := Equiv.apply_symm_apply yonedaEquiv u_v
        exact ha1.trans (congrArg (mSpace.app (op W)) (ha2.trans ha3))
      have h2 : (equalizer.ι R'.toSource R'.toBase).app (op W) (g.app (op W) v) =
          R'.space.map v.op u0 := by
        have hn := congrArg (fun φ => φ (𝟙 S)) (g_sp.naturality v.op)
        exact (congrArg (g_sp.app (op W)) (Category.comp_id v)).symm.trans hn
      rw [h1, h2]
      -- Show `mSpace.app (op W) u_v = R'.space.map v.op u0` via `eR' (op W)`.
      have hco1 := (eR' (op W)).counitIso.app ((projPB bundle a b (op W)).obj ((R.equiv (op W)).obj ⟨⟨u_v⟩⟩))
      have hco2 := (projPB bundle a b (op W)).mapIso ((eR (op W)).counitIso.app z_r)
      have hiso3 : (projPB bundle a b (op W)).obj z_r ≅ z_v :=
        CategoricalPullback.mkIso (eqToIso hvfst.symm) (eqToIso hvsnd.symm) (by
          change (a'.app ⟨op W⟩).toFunctor.map (eqToHom hvfst.symm) ≫ z_v.iso.hom =
            (bundle.proj.app ⟨op W⟩).toFunctor.map ψ ≫ (b'.app ⟨op W⟩).toFunctor.map (eqToHom hvsnd.symm)
          rw [hψ_proj]
          dsimp only [α_v, Iso.trans_hom, CategoryTheory.Functor.mapIso_hom]
          have hc : (b'.app ⟨op W⟩).toFunctor.map (eqToHom hvsnd) ≫
              (b'.app ⟨op W⟩).toFunctor.map (eqToHom hvsnd.symm) = 𝟙 _ :=
            (CategoryTheory.Functor.map_comp _ _ _).symm.trans
              ((congrArg ((b'.app ⟨op W⟩).toFunctor.map) (discreteHom_eq _ _)).trans
                (CategoryTheory.Functor.map_id _ _))
          erw [Category.assoc, Category.assoc, hc, Category.comp_id]
          rfl)
      have hpre := (eR' (op W)).fullyFaithfulFunctor.preimageIso (hco1 ≪≫ hco2 ≪≫ hiso3)
      exact Discrete.eq_of_hom hpre.hom
  -- Now assemble `fst : yoneda.obj Z ⟶ R.isomSpace` and `IsPullback fst (yoneda.map j) i g`!
  have hj_eq : j ≫ s_a = j ≫ s_b := by
    calc j ≫ s_a = Limits.pullback.fst s_a s_b ≫ s_a := congrArg (· ≫ s_a) hpb_fst_eq_snd.symm
      _ = Limits.pullback.snd s_a s_b ≫ s_b := Limits.pullback.condition
  obtain ⟨r_Z, hr_Z⟩ := (hkey Z j).mpr hj_eq
  let fst : yoneda.obj Z ⟶ R.isomSpace := yonedaEquiv.symm r_Z
  have hcomm : fst ≫ i = yoneda.map j ≫ g := by
    apply yonedaEquiv.injective
    simp only [yonedaEquiv_comp, fst, Equiv.apply_symm_apply]
    have hgj : yonedaEquiv (yoneda.map j ≫ g) = g.app (op Z) j := by
      exact congrArg (g.app (op Z)) (Category.id_comp (show Z ⟶ S from j))
    exact hr_Z.trans hgj.symm
  refine ⟨Z, fst, j, ?_, hj_CI⟩
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk hcomm (fun s => ?_) (fun s => ?_) (fun s => ?_) (fun s m hm₁ hm₂ => ?_))
  · refine
      { app := fun W => TypeCat.ofHom fun x =>
          Limits.pullback.lift (s.snd.app W x) (s.snd.app W x)
            ((hkey W.unop (s.snd.app W x)).mp ⟨s.fst.app W x,
              congrArg (fun τ => τ.app W x) s.condition⟩)
        naturality := fun {W₁ W₂} u => by
          ext x
          apply (cancel_mono j).mp
          change Limits.pullback.lift _ _ _ ≫ j = (u.unop ≫ Limits.pullback.lift _ _ _) ≫ j
          erw [Limits.pullback.lift_snd, Category.assoc, Limits.pullback.lift_snd]
          exact congrArg (fun φ => φ x) (s.snd.naturality u) }
  · apply (cancel_mono i).mp
    have hfac : ∀ (W : Scheme.{u}ᵒᵖ) (x : s.pt.obj W),
        Limits.pullback.lift (s.snd.app W x) (s.snd.app W x)
          ((hkey W.unop (s.snd.app W x)).mp ⟨s.fst.app W x,
            congrArg (fun τ => τ.app W x) s.condition⟩) ≫ j = s.snd.app W x :=
      fun W x => Limits.pullback.lift_snd _ _ _
    have hright : (show s.pt ⟶ yoneda.obj Z from
        { app := fun W => TypeCat.ofHom fun x =>
            Limits.pullback.lift (s.snd.app W x) (s.snd.app W x)
              ((hkey W.unop (s.snd.app W x)).mp ⟨s.fst.app W x,
                congrArg (fun τ => τ.app W x) s.condition⟩)
          naturality := fun {W₁ W₂} u => by
            ext x
            apply (cancel_mono j).mp
            change Limits.pullback.lift _ _ _ ≫ j = (u.unop ≫ Limits.pullback.lift _ _ _) ≫ j
            erw [Limits.pullback.lift_snd, Category.assoc, Limits.pullback.lift_snd]
            exact congrArg (fun φ => φ x) (s.snd.naturality u) }) ≫ yoneda.map j = s.snd := by
      ext W x
      exact hfac W x
    erw [Category.assoc, hcomm, ← Category.assoc, hright, s.condition]
  · ext W x
    exact Limits.pullback.lift_snd _ _ _
  · ext W x
    apply (cancel_mono j).mp
    have h1 := congrArg (fun τ => τ.app W x) hm₂
    change (m.app W x) ≫ j = Limits.pullback.lift (s.snd.app W x) (s.snd.app W x) _ ≫ j
    erw [Limits.pullback.lift_snd]
    exact h1

end HodgeAtoms.Stack
