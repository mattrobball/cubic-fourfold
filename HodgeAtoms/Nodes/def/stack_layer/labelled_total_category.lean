module

public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism.point_lift_comp

/-!
# The total category of all arrows of the indexing category

For a category-valued pseudofunctor `B` on `D` and a functor `J : Cᵒᵖ ⥤ D`, the total category of
the restriction of `B` along `J` maps to the total category of `B` itself. A natural transformation
between two such functors `J` gives a natural transformation between the two maps.
-/

public section

open CategoryTheory Opposite Bicategory
open CategoryTheory.Pseudofunctor

namespace HodgeAtoms.Stack

universe v w v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

set_option backward.isDefEq.respectTransparency false

/-- The contravariant total category of a covariantly indexed pseudofunctor `B` on `D`: an arrow
from `x` over `d` to `y` over `e` is an arrow `f : e ⟶ d` with an arrow `x ⟶ B(f)(y)`. -/
abbrev LabelledTotal (B : LocallyDiscrete D ⥤ᵖ Cat.{v, w}) :=
  ((unopUnop D).toPseudofunctor.comp B).CoGrothendieck

variable (B : LocallyDiscrete D ⥤ᵖ Cat.{v, w})

private theorem mapComp'_inv_app_congr {x y z : LocallyDiscrete D} (p : x ⟶ y) (q : y ⟶ z)
    {r r' : x ⟶ z} (h : p ≫ q = r) (h' : p ≫ q = r') (X : B.obj x) :
    (B.mapComp' p q r h).inv.toNatTrans.app X =
      (B.mapComp' p q r' h').inv.toNatTrans.app X ≫
        eqToHom (congrArg (fun s => (B.map s).toFunctor.obj X) (h'.symm.trans h)) := by
  subst h h'
  simp

private theorem mapId'_inv_app_congr {x : LocallyDiscrete D} {r r' : x ⟶ x} (h : r = 𝟙 x)
    (h' : r' = 𝟙 x) (X : B.obj x) :
    (B.mapId' r h).inv.toNatTrans.app X =
      (B.mapId' r' h').inv.toNatTrans.app X ≫
        eqToHom (congrArg (fun s => (B.map s).toFunctor.obj X) (h'.trans h.symm)) := by
  subst h h'
  simp

/-- The unit comparison of a restriction along an ordinary functor. -/
private theorem comp_mapId_inv_app (J : C ⥤ D) (x : LocallyDiscrete C)
    (X : (J.toPseudofunctor.comp B).obj x) :
    ((J.toPseudofunctor.comp B).mapId x).inv.toNatTrans.app X =
      (B.mapId' (J.toPseudofunctor.map (𝟙 x))
        (LocallyDiscrete.eq_of_hom (J.toPseudofunctor.mapId x).hom)).inv.toNatTrans.app X := by
  rw [comp_mapId_eq_mapId']

/-- The composition comparison of a restriction along an ordinary functor. -/
private theorem comp_mapComp_inv_app (J : C ⥤ D) {x y z : LocallyDiscrete C} (p : x ⟶ y)
    (q : y ⟶ z) (X : (J.toPseudofunctor.comp B).obj x) :
    ((J.toPseudofunctor.comp B).mapComp p q).inv.toNatTrans.app X =
      (B.mapComp' (J.toPseudofunctor.map p) (J.toPseudofunctor.map q)
        (J.toPseudofunctor.map (p ≫ q))
        (LocallyDiscrete.eq_of_hom (J.toPseudofunctor.mapComp p q).hom).symm).inv.toNatTrans.app
          X := by
  rw [comp_mapComp_eq_mapComp']

/-- The functor from the total category of the restriction of `B` along `J` to the total category of
`B`: an arrow over `f` is sent to the same arrow over `J f`. -/
def labelledTotalInclusion (J : Cᵒᵖ ⥤ D) :
    (J.toPseudofunctor.comp B).CoGrothendieck ⥤ LabelledTotal B where
  obj x := ⟨op (J.obj (op x.base)), x.fiber⟩
  map f := ⟨(J.map f.base.op).op, f.fiber⟩
  map_id x := by
    refine CoGrothendieck.Hom.ext _ _ (congrArg Quiver.Hom.op (J.map_id (op x.base))) ?_
    have h₂ := comp_mapId_inv_app B (unopUnop D) ⟨op (op (J.obj (op x.base)))⟩ x.fiber
    exact (comp_mapId_inv_app B J ⟨op x.base⟩ x.fiber).trans
      ((mapId'_inv_app_congr B
        (LocallyDiscrete.eq_of_hom (J.toPseudofunctor.mapId ⟨op x.base⟩).hom)
        (LocallyDiscrete.eq_of_hom ((unopUnop D).toPseudofunctor.mapId
          ⟨op (op (J.obj (op x.base)))⟩).hom) x.fiber).trans
        (congrArg (fun t => t ≫ eqToHom _) h₂.symm))
  map_comp {x y z} f g := by
    refine CoGrothendieck.Hom.ext _ _
      (congrArg Quiver.Hom.op (J.map_comp g.base.op f.base.op)) ?_
    have h₁ := comp_mapComp_inv_app B J g.base.op.toLoc f.base.op.toLoc z.fiber
    have h₂ := comp_mapComp_inv_app B (unopUnop D) (J.map g.base.op).op.op.toLoc
      (J.map f.base.op).op.op.toLoc z.fiber
    have h₃ := h₁.trans (mapComp'_inv_app_congr B _ _ _
      (LocallyDiscrete.eq_of_hom ((unopUnop D).toPseudofunctor.mapComp (J.map g.base.op).op.op.toLoc
        (J.map f.base.op).op.op.toLoc).hom).symm z.fiber)
    have h₄ := h₃.trans (congrArg (fun t => t ≫ eqToHom _) h₂.symm)
    refine (congrArg (fun t => f.fiber ≫ (B.map (J.map f.base.op).toLoc).toFunctor.map g.fiber ≫ t)
      h₄).trans ?_
    exact ((Category.assoc _ _ _).trans (congrArg (fun t => f.fiber ≫ t) (Category.assoc _ _ _))).symm

/-- The inclusion on objects. -/
theorem labelledTotalInclusion_obj (J : Cᵒᵖ ⥤ D) (x : (J.toPseudofunctor.comp B).CoGrothendieck) :
    (labelledTotalInclusion B J).obj x = ⟨op (J.obj (op x.base)), x.fiber⟩ := (rfl)

/-- If `J` is faithful, so is the inclusion of total categories. -/
instance labelledTotalInclusion_faithful (J : Cᵒᵖ ⥤ D) [J.Faithful] :
    (labelledTotalInclusion B J).Faithful where
  map_injective {x y} f g h := by
    obtain ⟨hb, hf⟩ := (CoGrothendieck.Hom.ext_iff _ _).mp h
    have hb' : f.base = g.base :=
      Quiver.Hom.op_inj (J.map_injective (Quiver.Hom.op_inj hb))
    exact CoGrothendieck.Hom.ext _ _ hb' hf

/-- The object of the base of the image of an object. -/
theorem labelledTotalInclusion_obj_base (J : Cᵒᵖ ⥤ D)
    (x : (J.toPseudofunctor.comp B).CoGrothendieck) :
    ((labelledTotalInclusion B J).obj x).base = op (J.obj (op x.base)) := (rfl)

/-- The arrow of the base of an arrow in the image of the inclusion. -/
theorem labelledTotalInclusion_map_base (J : Cᵒᵖ ⥤ D)
    {x y : (J.toPseudofunctor.comp B).CoGrothendieck} (f : x ⟶ y) :
    ((labelledTotalInclusion B J).map f).base =
      eqToHom (labelledTotalInclusion_obj_base B J x) ≫ (J.map f.base.op).op ≫
        eqToHom (labelledTotalInclusion_obj_base B J y).symm :=
  ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- An arrow of the total category of `B` lying over an arrow of the form `J b` comes from the total
category of the restriction of `B` along `J`. -/
theorem exists_labelledTotalInclusion_map_eq (J : Cᵒᵖ ⥤ D)
    {x y : (J.toPseudofunctor.comp B).CoGrothendieck}
    (φ : (labelledTotalInclusion B J).obj x ⟶ (labelledTotalInclusion B J).obj y)
    (b : x.base ⟶ y.base)
    (h : φ.base = eqToHom (labelledTotalInclusion_obj_base B J x) ≫ (J.map b.op).op ≫
      eqToHom (labelledTotalInclusion_obj_base B J y).symm) :
    ∃ f : x ⟶ y, f.base = b ∧ (labelledTotalInclusion B J).map f = φ := by
  have h' : φ.base = (J.map b.op).op :=
    h.trans ((Category.id_comp _).trans (Category.comp_id _))
  obtain ⟨c, φ⟩ := φ
  obtain rfl : c = (J.map b.op).op := h'
  exact ⟨⟨b, φ⟩, rfl, rfl⟩

private theorem isoMapOfCommSq_hom_app_comp {x y y' z : LocallyDiscrete D} {p : x ⟶ y} {q : x ⟶ y'}
    {p' : y ⟶ z} {q' : y' ⟶ z} (sq : CommSq p q p' q') {r r' : x ⟶ z} (h : q ≫ q' = r)
    (h' : p ≫ p' = r') (X : B.obj x) :
    (B.isoMapOfCommSq sq).hom.toNatTrans.app X ≫ (B.mapComp' q q' r h).inv.toNatTrans.app X =
      (B.mapComp' p p' r' h').inv.toNatTrans.app X ≫
        eqToHom (congrArg (fun s => (B.map s).toFunctor.obj X) (h'.symm.trans (sq.w.trans h))) := by
  subst h'
  rw [B.isoMapOfCommSq_eq sq r (sq.w.trans h), mapComp'_inv_app_congr B p p' rfl (sq.w.trans h)]
  have hc : (B.mapComp' q q' r h).hom.toNatTrans.app X ≫
      (B.mapComp' q q' r h).inv.toNatTrans.app X = 𝟙 _ := by
    rw [← Cat.Hom₂.comp_app, Iso.hom_inv_id, Cat.Hom₂.id_app]
  simp only [Iso.trans_hom, Iso.symm_hom, Cat.Hom₂.comp_app, Category.assoc, eqToHom_trans,
    eqToHom_refl, Category.comp_id]
  exact (congrArg (fun t => (B.mapComp' p p' r _).inv.toNatTrans.app X ≫ t) hc).trans
    (Category.comp_id _)

private theorem comp_map_id_comp {E E' : Type*} [Category E] [Category E'] (P : E ⥤ E') (X : E)
    {Y Y' : E'} (a : Y ⟶ P.obj X) (b : P.obj X ⟶ Y') : a ≫ P.map (𝟙 X) ≫ b = a ≫ b := by
  rw [CategoryTheory.Functor.map_id, Category.id_comp]

/-- A natural transformation `t : I ⟶ I'` of functors into `D` gives an arrow from the image of the
translate of `x` by `t` to the image of `x`, natural in `x`. -/
def labelledTotalTranslation {I I' : Cᵒᵖ ⥤ D} (t : I ⟶ I') :
    CoGrothendieck.map (B.mapNatTrans t) ⋙ labelledTotalInclusion B I' ⟶
      labelledTotalInclusion B I where
  app x := ⟨(t.app (op x.base)).op, 𝟙 _⟩
  naturality {x y} f := by
    refine CoGrothendieck.Hom.ext _ _
      (congrArg Quiver.Hom.op (t.naturality f.base.op)).symm ?_
    have h₁ := comp_mapComp_inv_app B (unopUnop D) (t.app (op y.base)).op.op.toLoc
      (I'.map f.base.op).op.op.toLoc y.fiber
    have h₂ := comp_mapComp_inv_app B (unopUnop D) (I.map f.base.op).op.op.toLoc
      (t.app (op x.base)).op.op.toLoc y.fiber
    have hsq := isoMapOfCommSq_hom_app_comp B (CommSq.mk (t.naturality f.base.op)).toLoc
      (LocallyDiscrete.eq_of_hom ((unopUnop D).toPseudofunctor.mapComp
        (t.app (op y.base)).op.op.toLoc (I'.map f.base.op).op.op.toLoc).hom).symm
      (LocallyDiscrete.eq_of_hom ((unopUnop D).toPseudofunctor.mapComp
        (I.map f.base.op).op.op.toLoc (t.app (op x.base)).op.op.toLoc).hom).symm y.fiber
    have hsq' := (congrArg (fun k => (B.isoMapOfCommSq
      (CommSq.mk (t.naturality f.base.op)).toLoc).hom.toNatTrans.app y.fiber ≫ k) h₁).trans
      (hsq.trans (congrArg (fun k => k ≫ eqToHom _) h₂.symm))
    change ((B.map (t.app (op x.base)).toLoc).toFunctor.map f.fiber ≫
        (B.isoMapOfCommSq (CommSq.mk (t.naturality f.base.op)).toLoc).hom.toNatTrans.app y.fiber) ≫
        (B.map (I'.map f.base.op).toLoc).toFunctor.map (𝟙 _) ≫ _ =
      (𝟙 _ ≫ (B.map (t.app (op x.base)).toLoc).toFunctor.map f.fiber ≫ _) ≫ eqToHom _
    refine (comp_map_id_comp (B.map (I'.map f.base.op).toLoc).toFunctor
      ((B.map (t.app (op y.base)).toLoc).toFunctor.obj y.fiber) _ _).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    refine Eq.trans ?_ (congrArg (fun k => k ≫ eqToHom _) (Category.id_comp _)).symm
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    exact congrArg (fun k => (B.map (t.app (op x.base)).toLoc).toFunctor.map f.fiber ≫ k) hsq'

end HodgeAtoms.Stack
