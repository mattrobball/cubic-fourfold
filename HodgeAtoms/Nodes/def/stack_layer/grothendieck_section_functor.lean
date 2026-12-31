module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import Mathlib.CategoryTheory.Bicategory.Functor.Cat
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_cancel
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_vertical_fill
import HodgeAtoms.Nodes.«def».stack_layer.grpdIso
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_mapTwo_app

/-! # From the contravariant to the covariant Grothendieck construction

For `P` on `B` with groupoid values and `L : Cᵒᵖ ⥤ B`, points of the restriction of `P` along `L`
map to `∫ P`; an arrow is sent to the inverse of its fibre part. -/

public noncomputable section

open CategoryTheory Opposite
open scoped Bicategory

universe w z v u v' u'

namespace HodgeAtoms.Stack

variable {B : Type u} [Category.{v} B] (P : LocallyDiscrete B ⥤ᵖ Cat.{w, z})
  [∀ b, IsGroupoid (P.obj b)] {C : Type u'} [Category.{v'} C] (L : Cᵒᵖ ⥤ B)

/-- The inverse of an arrow in a groupoid. -/
private def grpdInv (M : Type*) [Category* M] [IsGroupoid M] {x y : M} (f : x ⟶ y) : y ⟶ x := inv f

omit [∀ b, IsGroupoid (P.obj b)] in
private theorem comp_mapComp_app {a b c : Cᵒᵖ} (f : a ⟶ b) (g : b ⟶ c)
    (x : P.obj ⟨L.obj a⟩) (h : (P.map (L.map (f ≫ g)).toLoc).toFunctor.obj x =
      (P.map (L.map f ≫ L.map g).toLoc).toFunctor.obj x) :
    ((L.toPseudofunctor.comp P).mapComp f.toLoc g.toLoc).hom.toNatTrans.app x =
      eqToHom h ≫ (P.mapComp (L.map f).toLoc (L.map g).toLoc).hom.toNatTrans.app x :=
  congrArg (· ≫ (P.mapComp (L.map f).toLoc (L.map g).toLoc).hom.toNatTrans.app x)
    (grothendieckPrecomp_mapTwo_app_eq_eqToHom P (L.toPseudofunctor.mapComp f.toLoc g.toLoc).hom x)

omit [∀ b, IsGroupoid (P.obj b)] in
private theorem comp_mapId_app (a : Cᵒᵖ)
    (x : P.obj ⟨L.obj a⟩) (h : (P.map (L.map (𝟙 a)).toLoc).toFunctor.obj x =
      (P.map (𝟙 (L.obj a)).toLoc).toFunctor.obj x) :
    ((L.toPseudofunctor.comp P).mapId ⟨a⟩).hom.toNatTrans.app x =
      eqToHom h ≫ (P.mapId ⟨L.obj a⟩).hom.toNatTrans.app x :=
  congrArg (· ≫ (P.mapId ⟨L.obj a⟩).hom.toNatTrans.app x)
    (grothendieckPrecomp_mapTwo_app_eq_eqToHom P (L.toPseudofunctor.mapId ⟨a⟩).hom x)

private theorem grpdInv_eq {M : Type*} [Category* M] [IsGroupoid M] {x y : M} (f : x ⟶ y)
    (k : y ⟶ x) (h : f ≫ k = 𝟙 x) : grpdInv M f = k :=
  IsIso.inv_eq_of_hom_inv_id h

private theorem grpdInv_comp_map {M N : Type*} [Category* M] [IsGroupoid M] [Category* N]
    [IsGroupoid N] (F : N ⥤ M) {x z : M} {y v : N} (f : x ⟶ F.obj y) (g : y ⟶ v)
    (c : z ⟶ F.obj v) (d : F.obj v ⟶ z) (h : d ≫ c = 𝟙 _) :
    grpdInv M (f ≫ F.map g ≫ d) = c ≫ F.map (grpdInv N g) ≫ grpdInv M f := by
  apply grpdInv_eq
  simp only [Category.assoc, reassoc_of% h]
  rw [← F.map_comp_assoc]
  simp [grpdInv]

private theorem grpdInv_id (z : (L.toPseudofunctor.comp P).CoGrothendieck)
    (h : (P.map (L.map (𝟙 (op z.base))).toLoc).toFunctor.obj z.fiber =
      (P.map (𝟙 (L.obj (op z.base))).toLoc).toFunctor.obj z.fiber) :
    grpdInv (P.obj ⟨L.obj (op z.base)⟩) (Pseudofunctor.CoGrothendieck.Hom.fiber (𝟙 z)) =
      eqToHom h ≫ (P.mapId ⟨L.obj (op z.base)⟩).hom.toNatTrans.app z.fiber :=
  (grpdInv_eq (M := P.obj ⟨L.obj (op z.base)⟩) _
    (((L.toPseudofunctor.comp P).mapId ⟨op z.base⟩).hom.toNatTrans.app z.fiber)
    (congrArg (fun t => t.toNatTrans.app z.fiber)
      ((L.toPseudofunctor.comp P).mapId ⟨op z.base⟩).inv_hom_id)).trans
    (comp_mapId_app P L _ _ h)

private theorem grpdInv_comp {x y z : (L.toPseudofunctor.comp P).CoGrothendieck}
    (f : x ⟶ y) (g : y ⟶ z)
    (h : (P.map (L.map (g.base.op ≫ f.base.op)).toLoc).toFunctor.obj z.fiber =
      (P.map (L.map g.base.op ≫ L.map f.base.op).toLoc).toFunctor.obj z.fiber) :
    grpdInv (P.obj ⟨L.obj (op x.base)⟩) (Pseudofunctor.CoGrothendieck.Hom.fiber (f ≫ g)) =
      eqToHom h ≫ (P.mapComp (L.map g.base.op).toLoc (L.map f.base.op).toLoc).hom.toNatTrans.app
        z.fiber ≫ (P.map (L.map f.base.op).toLoc).toFunctor.map
          (grpdInv (P.obj ⟨L.obj (op y.base)⟩) g.fiber) ≫
        grpdInv (P.obj ⟨L.obj (op x.base)⟩) f.fiber :=
  (grpdInv_comp_map (M := P.obj ⟨L.obj (op x.base)⟩) (N := P.obj ⟨L.obj (op y.base)⟩)
    (P.map (L.map f.base.op).toLoc).toFunctor f.fiber g.fiber
    (((L.toPseudofunctor.comp P).mapComp g.base.op.toLoc f.base.op.toLoc).hom.toNatTrans.app z.fiber)
    (((L.toPseudofunctor.comp P).mapComp g.base.op.toLoc f.base.op.toLoc).inv.toNatTrans.app z.fiber)
    (congrArg (fun t => t.toNatTrans.app z.fiber)
      ((L.toPseudofunctor.comp P).mapComp g.base.op.toLoc f.base.op.toLoc).inv_hom_id)).trans
    ((congrArg (· ≫ (P.map (L.map f.base.op).toLoc).toFunctor.map
          (grpdInv (P.obj ⟨L.obj (op y.base)⟩) g.fiber) ≫
        grpdInv (P.obj ⟨L.obj (op x.base)⟩) f.fiber)
      (comp_mapComp_app P L g.base.op f.base.op z.fiber h)).trans (Category.assoc _ _ _))

/-- Points of the restriction of `P` along `L`, as points of `∫ P`; contravariant on arrows. -/
@[blueprint "grothendieck_section_functor"]
def grothSectionFunctor :
    (L.toPseudofunctor.comp P).CoGrothendieckᵒᵖ ⥤ Pseudofunctor.Grothendieck P where
  obj z := ⟨L.obj (op z.unop.base), z.unop.fiber⟩
  map {z z'} φ := ⟨L.map φ.unop.base.op,
    grpdInv (P.obj ⟨L.obj (op z'.unop.base)⟩) φ.unop.fiber⟩
  map_id z := by
    refine Pseudofunctor.Grothendieck.Hom.ext _ _ (L.map_id _) ?_
    refine (congrArg (eqToHom _ ≫ ·) (grpdInv_id P L z.unop (by rw [L.map_id]))).trans ?_
    exact (eqToHom_trans_assoc _ _ _).trans (Category.id_comp _)
  map_comp φ ψ := by
    refine Pseudofunctor.Grothendieck.Hom.ext _ _ (L.map_comp φ.unop.base.op ψ.unop.base.op) ?_
    refine (congrArg (eqToHom _ ≫ ·) (grpdInv_comp P L ψ.unop φ.unop (by rw [L.map_comp]))).trans ?_
    exact (eqToHom_trans_assoc _ _ _).trans (Category.id_comp _)

/-- A vertical arrow of `∫ P` is an isomorphism. -/
@[blueprint "grothendieck_vertical_is_iso"]
theorem groth_isIso_of_vertical {a b : Pseudofunctor.Grothendieck P} (f : a ⟶ b)
    (h : a.base = b.base) (hf : f.base = eqToHom h) : IsIso f := by
  obtain ⟨v, ⟨hv, hfv⟩, -⟩ := groth_existsUnique_vertical f (𝟙 a) h.symm
    (by rw [hf]; exact eqToHom_trans _ _)
  refine ⟨v, hfv, groth_cancel f _ _ ?_ ?_⟩
  · exact (congrArg₂ (· ≫ ·) hv hf).trans (eqToHom_trans _ _)
  · rw [← Category.assoc, hfv, Category.id_comp, Category.comp_id]

/-- An isomorphism in a fibre is a vertical isomorphism of `∫ P`. -/
private theorem groth_exists_iso_of_fiberIso (a : Pseudofunctor.Grothendieck P) {b : B} (h : a.base = b)
    (x : P.obj ⟨b⟩)
    (e : (eqToHom (congrArg (fun t => P.obj ⟨t⟩) h)).toFunctor.obj a.fiber ≅ x) :
    ∃ ι : a ≅ (⟨b, x⟩ : Pseudofunctor.Grothendieck P), ι.hom.base = eqToHom h := by
  subst h
  let f : a ⟶ (⟨a.base, x⟩ : Pseudofunctor.Grothendieck P) :=
    ⟨𝟙 _, (P.mapId ⟨a.base⟩).hom.toNatTrans.app a.fiber ≫ e.hom⟩
  have := groth_isIso_of_vertical P f rfl rfl
  exact ⟨asIso f, rfl⟩

/-- A vertical isomorphism of `∫ P` is an isomorphism in a fibre. -/
private theorem groth_fiberIso_of_iso (a : Pseudofunctor.Grothendieck P) {b : B} (h : a.base = b)
    (x : P.obj ⟨b⟩) (ι : a ≅ (⟨b, x⟩ : Pseudofunctor.Grothendieck P))
    (hι : ι.hom.base = eqToHom h) :
    Nonempty ((eqToHom (congrArg (fun t => P.obj ⟨t⟩) h)).toFunctor.obj a.fiber ≅ x) := by
  subst h
  rcases ι with ⟨⟨b, f⟩, _, _, _⟩
  dsimp only [eqToHom_refl] at hι
  subst hι
  exact ⟨(Cat.Hom.toNatIso (P.mapId ⟨a.base⟩)).symm.app a.fiber ≪≫
    grpdIso (P.obj ⟨a.base⟩) f⟩

/-- The base part of the section functor. -/
theorem grothSectionFunctor_forget :
    grothSectionFunctor P L ⋙ Pseudofunctor.Grothendieck.forget P =
      (Pseudofunctor.CoGrothendieck.forget (L.toPseudofunctor.comp P)).op ⋙ L := by rfl

/-- A point of `∫ P` is vertically isomorphic to the image of `x` under the section functor exactly
when its fibre part is isomorphic to `x`. -/
@[blueprint "grothendieck_section_functor_fibre_isomorphism"]
theorem nonempty_fiberIso_iff_grothSectionFunctor (a : Pseudofunctor.Grothendieck P) (U : C)
    (x : (L.toPseudofunctor.comp P).obj ⟨op U⟩) (h : a.base = L.obj (op U))
    (h' : P.obj ⟨a.base⟩ = (L.toPseudofunctor.comp P).obj ⟨op U⟩) :
    Nonempty ((eqToHom h').toFunctor.obj a.fiber ≅ x) ↔
      ∃ i : a ≅ (grothSectionFunctor P L).obj (op ⟨U, x⟩), i.hom.base =
        eqToHom (h.trans (Functor.congr_obj (grothSectionFunctor_forget P L) (op ⟨U, x⟩)).symm) :=
  ⟨fun ⟨e⟩ => groth_exists_iso_of_fiberIso P a h x e,
    fun ⟨i, hi⟩ => groth_fiberIso_of_iso P a h x i hi⟩

private theorem grpdInv_grpdInv {M : Type*} [Category* M] [IsGroupoid M] {x y : M} (f : x ⟶ y) :
    grpdInv M (grpdInv M f) = f := IsIso.inv_inv

/-- An arrow of `∫ P` between values of the section functor, over the image of an arrow of `C`,
is the image of exactly one arrow over that arrow. -/
theorem grothSectionFunctor_existsUnique_map {z z' : (L.toPseudofunctor.comp P).CoGrothendieck}
    (g : z.base ⟶ z'.base)
    (k : (grothSectionFunctor P L).obj (op z') ⟶ (grothSectionFunctor P L).obj (op z))
    (hk : k.base ≫ eqToHom (Functor.congr_obj (grothSectionFunctor_forget P L) (op z)) =
      eqToHom (Functor.congr_obj (grothSectionFunctor_forget P L) (op z')) ≫ L.map g.op) :
    ∃! h : z ⟶ z', h.base = g ∧ (grothSectionFunctor P L).map h.op = k := by
  obtain ⟨kb, kf⟩ := k
  obtain rfl : kb = L.map g.op :=
    (Category.comp_id _).symm.trans (hk.trans (Category.id_comp _))
  refine ⟨⟨g, grpdInv (P.obj ⟨L.obj (op z.base)⟩) kf⟩, ⟨rfl, ?_⟩, ?_⟩
  · refine Pseudofunctor.Grothendieck.Hom.ext _ _ rfl ?_
    exact (Category.id_comp _).trans (grpdInv_grpdInv (M := P.obj ⟨L.obj (op z.base)⟩) kf)
  · rintro ⟨g', f'⟩ ⟨h, h'⟩
    dsimp only at h
    subst h
    have e : grpdInv (P.obj ⟨L.obj (op z.base)⟩) f' = kf :=
      eq_of_heq (Pseudofunctor.Grothendieck.Hom.mk.inj h').2
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
    exact ((grpdInv_grpdInv (M := P.obj ⟨L.obj (op z.base)⟩) f').symm.trans
      (congrArg (grpdInv (P.obj ⟨L.obj (op z.base)⟩)) e)).trans (Category.comp_id _).symm

end HodgeAtoms.Stack
