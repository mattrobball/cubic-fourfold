module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import Mathlib.CategoryTheory.Bicategory.Functor.Cat
import TauCeti.CategoryTheory.FiberedCategory.Grothendieck

/-! # Functors into the total category of a strict diagram of categories

For a functor `K : Cᵒᵖ ⥤ Cat`, the total category of the associated pseudofunctor has trivial
coherence. Everything is stated for an arbitrary `K`: applying these constants to a concrete
`K` is cheap for the kernel, while a functor written out over a concrete total category makes
the kernel unfold `K`. -/

public section

open CategoryTheory Opposite
open scoped Bicategory

universe w w' v v' u u'

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] (K : Cᵒᵖ ⥤ Cat.{w, w'})

/-- The pseudofunctor of a strict diagram of categories. -/
noncomputable abbrev strictPseudofunctor : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, w'} :=
  K.toPseudofunctor.comp (𝟭 Cat.{w, w'}).toPseudofunctor'

private theorem map₂Iso_eqToIso' {B D : Type*} [Bicategory B] [Bicategory D] (F : B ⥤ᵖ D)
    {a b : B} {f g : a ⟶ b} (h : f = g) :
    F.map₂Iso (eqToIso h) = eqToIso (congrArg F.map h) := by
  cases h; ext; simp; rfl

private theorem assoc_eqToHom {E : Type*} [Category E] {a b c d e : E} (p : a ⟶ b) (q : b ⟶ c)
    (h : c = d) (h' : d = e) (h'' : c = e) :
    p ≫ q ≫ eqToHom h'' = (p ≫ q ≫ eqToHom h) ≫ eqToHom h' := by
  cases h; cases h'; simp

theorem strictPseudofunctor_map_comp {a b c : Cᵒᵖ} (f : a ⟶ b) (g : b ⟶ c) :
    (strictPseudofunctor K).map (f.toLoc ≫ g.toLoc) =
      (strictPseudofunctor K).map f.toLoc ≫ (strictPseudofunctor K).map g.toLoc :=
  K.map_comp f g

theorem strictPseudofunctor_map_id (a : Cᵒᵖ) :
    (strictPseudofunctor K).map (𝟙 (LocallyDiscrete.mk a)) = 𝟙 _ := K.map_id a

private theorem strictPseudofunctor_mapComp {a b c : Cᵒᵖ} (f : a ⟶ b) (g : b ⟶ c) :
    (strictPseudofunctor K).mapComp f.toLoc g.toLoc =
      eqToIso (strictPseudofunctor_map_comp K f g) :=
  (congrArg (fun t => t ≪≫ Iso.refl _)
    (map₂Iso_eqToIso' (𝟭 Cat.{w, w'}).toPseudofunctor'
      (congrArg Quiver.Hom.toLoc (K.map_comp f g)))).trans (Iso.trans_refl _)

private theorem strictPseudofunctor_mapId (a : Cᵒᵖ) :
    (strictPseudofunctor K).mapId (LocallyDiscrete.mk a) =
      eqToIso (strictPseudofunctor_map_id K a) :=
  (congrArg (fun t => t ≪≫ Iso.refl _)
    (map₂Iso_eqToIso' (𝟭 Cat.{w, w'}).toPseudofunctor'
      (congrArg Quiver.Hom.toLoc (K.map_id a)))).trans (Iso.trans_refl _)

/-- The composition coherence of a strict diagram is the identity transport. -/
theorem strictPseudofunctor_mapComp_inv_app {a b c : Cᵒᵖ} (f : a ⟶ b) (g : b ⟶ c)
    (x : K.obj a) :
    ((strictPseudofunctor K).mapComp f.toLoc g.toLoc).inv.toNatTrans.app x =
      eqToHom (congrArg (fun T : (strictPseudofunctor K).obj ⟨a⟩ ⟶ (strictPseudofunctor K).obj ⟨c⟩ =>
        T.toFunctor.obj x) (strictPseudofunctor_map_comp K f g).symm) := by
  have ht : ((strictPseudofunctor K).mapComp f.toLoc g.toLoc).inv =
      eqToHom (strictPseudofunctor_map_comp K f g).symm :=
    (congrArg Iso.inv (strictPseudofunctor_mapComp K f g)).trans (eqToIso.inv _)
  rw [ht]
  exact Cat.eqToHom_app _ _ _ x

/-- The unit coherence of a strict diagram is the identity transport. -/
theorem strictPseudofunctor_mapId_inv_app (a : Cᵒᵖ) (x : K.obj a) :
    ((strictPseudofunctor K).mapId (LocallyDiscrete.mk a)).inv.toNatTrans.app x =
      eqToHom (congrArg (fun T : (strictPseudofunctor K).obj ⟨a⟩ ⟶ (strictPseudofunctor K).obj ⟨a⟩ =>
        T.toFunctor.obj x) (strictPseudofunctor_map_id K a).symm) := by
  have ht : ((strictPseudofunctor K).mapId (LocallyDiscrete.mk a)).inv =
      eqToHom (strictPseudofunctor_map_id K a).symm :=
    (congrArg Iso.inv (strictPseudofunctor_mapId K a)).trans (eqToIso.inv _)
  rw [ht]
  exact Cat.eqToHom_app _ _ _ x

/-- The image of the composition coherence under any functor out of a fibre is the identity
transport. Stated for a variable functor so that a user never rewrites inside a concrete fibre. -/
theorem strictPseudofunctor_map_mapComp_inv_app {Z : Type*} [Category Z] {a b c : Cᵒᵖ}
    (f : a ⟶ b) (g : b ⟶ c) (Φ : K.obj c ⥤ Z) (x : K.obj a) (z z' : Z)
    (hz : z = Φ.obj ((K.map g).toFunctor.obj ((K.map f).toFunctor.obj x)))
    (hz' : Φ.obj ((K.map (f ≫ g)).toFunctor.obj x) = z') :
    eqToHom hz ≫ Φ.map (((strictPseudofunctor K).mapComp f.toLoc g.toLoc).inv.toNatTrans.app x) ≫
      eqToHom hz' = eqToHom (hz.trans ((congrArg (fun T : K.obj a ⟶ K.obj c =>
        Φ.obj (T.toFunctor.obj x)) (K.map_comp f g).symm).trans hz')) := by
  subst hz hz'
  refine (Category.id_comp _).trans ((Category.comp_id _).trans ?_)
  exact (congrArg Φ.map (strictPseudofunctor_mapComp_inv_app K f g x)).trans (eqToHom_map Φ _)

/-- The fibre part of a composite in the total category of a strict diagram, seen through any
functor `Φ` out of the fibre: it is the composite of the two fibre parts, up to a transport.
The composite is a variable `n₁₂`, and the endpoints of the transport are free. -/
theorem strictPseudofunctor_map_comp_fiber {Z : Type*} [Category Z]
    {t₁ t₂ t₃ : (strictPseudofunctor K).CoGrothendieck} (n₁ : t₁ ⟶ t₂) (n₂ : t₂ ⟶ t₃)
    (n₁₂ : t₁ ⟶ t₃) (h : n₁₂ = n₁ ≫ n₂) (Φ : K.obj (op t₁.base) ⥤ Z)
    (e : Φ.obj ((K.map n₁.base.op).toFunctor.obj ((K.map n₂.base.op).toFunctor.obj t₃.fiber)) =
      Φ.obj ((K.map n₁₂.base.op).toFunctor.obj t₃.fiber)) :
    Φ.map n₁₂.fiber = Φ.map n₁.fiber ≫
      Φ.map ((K.map n₁.base.op).toFunctor.map n₂.fiber) ≫ eqToHom e := by
  subst h
  have hc := (congrArg Φ.map (strictPseudofunctor_mapComp_inv_app K n₂.base.op n₁.base.op
    t₃.fiber)).trans (eqToHom_map Φ _)
  refine (Φ.map_comp _ _).trans (congrArg (fun t => Φ.map n₁.fiber ≫ t) ?_)
  exact (Φ.map_comp _ _).trans
    (congrArg (fun t => Φ.map ((K.map n₁.base.op).toFunctor.map n₂.fiber) ≫ t) hc)

variable {D : Type u'} [Category.{v'} D]

/-- Data lifting a base functor `β : D ⥤ C` to the total category of `K`, stated in the
categories `K c` only: a point over each object, a comparison over each arrow, and the
identity and composition laws. -/
@[blueprint "strict_cogrothendieck_lift_data"]
structure StrictLiftData (β : D ⥤ C) where
  /-- The point over an object. -/
  pt : ∀ d, K.obj (op (β.obj d))
  /-- The comparison over an arrow. -/
  hom : ∀ {a b : D} (f : a ⟶ b), pt a ⟶ (K.map (β.map f).op).toFunctor.obj (pt b)
  id_obj : ∀ a, (K.map (β.map (𝟙 a)).op).toFunctor.obj (pt a) = pt a
  hom_id : ∀ a, hom (𝟙 a) = eqToHom (id_obj a).symm
  comp_obj : ∀ {a b c : D} (f : a ⟶ b) (g : b ⟶ c),
    (K.map (β.map f).op).toFunctor.obj ((K.map (β.map g).op).toFunctor.obj (pt c)) =
      (K.map (β.map (f ≫ g)).op).toFunctor.obj (pt c)
  hom_comp : ∀ {a b c : D} (f : a ⟶ b) (g : b ⟶ c),
    hom (f ≫ g) = hom f ≫ (K.map (β.map f).op).toFunctor.map (hom g) ≫ eqToHom (comp_obj f g)

variable {K} {β : D ⥤ C}

/-- The functor to the total category given by lifting data. -/
noncomputable def StrictLiftData.functor (L : StrictLiftData K β) :
    D ⥤ (strictPseudofunctor K).CoGrothendieck where
  obj d := ⟨β.obj d, L.pt d⟩
  map f := ⟨β.map f, L.hom f⟩
  map_id a := by
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ (β.map_id a) ?_
    refine (L.hom_id a).trans ?_
    refine Eq.trans ?_ (congrArg (fun t => t ≫ eqToHom _)
      (strictPseudofunctor_mapId_inv_app K _ (L.pt a)).symm)
    exact (eqToHom_trans _ _).symm
  map_comp {a b c} f g := by
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ (β.map_comp f g) ?_
    refine (L.hom_comp f g).trans ?_
    refine Eq.trans ?_ (congrArg (fun t => (L.hom f ≫ (K.map (β.map f).op).toFunctor.map
      (L.hom g) ≫ t) ≫ eqToHom _) (strictPseudofunctor_mapComp_inv_app K _ _ (L.pt c)).symm)
    exact assoc_eqToHom _ _ _ _ _

@[simp]
theorem StrictLiftData.functor_obj (L : StrictLiftData K β) (d : D) :
    L.functor.obj d = ⟨β.obj d, L.pt d⟩ := by rfl

/-- The lifted functor lies over the base functor. -/
theorem StrictLiftData.functor_forget (L : StrictLiftData K β) :
    L.functor ⋙ Pseudofunctor.CoGrothendieck.forget (strictPseudofunctor K) = β := by rfl

/-- An arrow between values of the lifted functor, read in the fibres: it is the image of an arrow
of `D` exactly when that arrow has the same base and the same comparison. -/
theorem StrictLiftData.exists_map_eq_iff (L : StrictLiftData K β) {a b : D}
    (n : L.functor.obj a ⟶ L.functor.obj b) :
    ∃ (m : β.obj a ⟶ β.obj b) (ξ : L.pt a ⟶ (K.map m.op).toFunctor.obj (L.pt b)),
      n.base ≫ eqToHom (Functor.congr_obj L.functor_forget b) =
        eqToHom (Functor.congr_obj L.functor_forget a) ≫ m ∧
      ∀ f : a ⟶ b, L.functor.map f = n ↔ ∃ e : β.map f = m,
        L.hom f ≫ eqToHom (congrArg (fun t => (K.map t.op).toFunctor.obj (L.pt b)) e) = ξ := by
  refine ⟨n.base, n.fiber, (Category.comp_id _).trans (Category.id_comp _).symm, fun f => ?_⟩
  constructor
  · intro h
    subst h
    exact ⟨rfl, Category.comp_id _⟩
  · rintro ⟨e, h⟩
    exact Pseudofunctor.CoGrothendieck.Hom.ext _ _ e ((comp_eqToHom_iff _ _ _).1 h)

/-- A point of the total category over a base isomorphic to `β a`, whose restriction is isomorphic
to the point of the lifting data, is isomorphic to the value of the lifted functor. -/
theorem StrictLiftData.exists_iso (L : StrictLiftData K β) (hK : ∀ c, IsGroupoid (K.obj c)) {a : D}
    (y : (strictPseudofunctor K).CoGrothendieck) (ζ : y.base ≅ β.obj a)
    (ξ : (K.map ζ.inv.op).toFunctor.obj y.fiber ⟶ L.pt a) :
    ∃ k : y ≅ L.functor.obj a,
      k.hom.base ≫ eqToHom (Functor.congr_obj L.functor_forget a) = ζ.hom := by
  have : ∀ c, IsGroupoid ((strictPseudofunctor K).obj c) := fun c => hK c.as
  have e : y.fiber = (K.map ζ.hom.op).toFunctor.obj ((K.map ζ.inv.op).toFunctor.obj y.fiber) := by
    have h : K.map ζ.inv.op ≫ K.map ζ.hom.op = 𝟙 _ := by
      rw [← K.map_comp, ← op_comp, ζ.hom_inv_id, op_id, K.map_id]
    exact (congrArg (fun t : K.obj (op y.base) ⟶ K.obj (op y.base) => t.toFunctor.obj y.fiber)
      h).symm
  let k : y ⟶ L.functor.obj a := ⟨ζ.hom, eqToHom e ≫ (K.map ζ.hom.op).toFunctor.map ξ⟩
  have hb : IsIso ((Pseudofunctor.CoGrothendieck.forget (strictPseudofunctor K)).map k) :=
    inferInstanceAs (IsIso ζ.hom)
  have : IsIso k := Functor.IsStronglyCartesian.isIso_of_base_isIso
    (Pseudofunctor.CoGrothendieck.forget (strictPseudofunctor K))
    ((Pseudofunctor.CoGrothendieck.forget (strictPseudofunctor K)).map k) k
  exact ⟨asIso k, Category.comp_id _⟩

/-- Composition law for the point of lifting data, over two arrows. -/
theorem StrictLiftData.comp_obj_eq (L : StrictLiftData K β) {a b c : D} (f : a ⟶ b)
    (g : b ⟶ c) :
    (K.map (β.map f).op).toFunctor.obj ((K.map (β.map g).op).toFunctor.obj (L.pt c)) =
      (K.map (β.map (f ≫ g)).op).toFunctor.obj (L.pt c) :=
  L.comp_obj f g

/-- Composition law for the comparison of lifting data, over two arrows. -/
theorem StrictLiftData.hom_comp_eq (L : StrictLiftData K β) {a b c : D} (f : a ⟶ b)
    (g : b ⟶ c) :
    L.hom (f ≫ g) = L.hom f ≫ (K.map (β.map f).op).toFunctor.map (L.hom g) ≫
      eqToHom (L.comp_obj f g) :=
  L.hom_comp f g

end HodgeAtoms.Stack
