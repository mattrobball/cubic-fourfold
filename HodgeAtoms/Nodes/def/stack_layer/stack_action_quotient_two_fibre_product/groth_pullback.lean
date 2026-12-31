module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_two_fibre_product.grothendieck_modification

public section

open CategoryTheory Pseudofunctor
open scoped Bicategory Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false

universe u v w w'

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C]
  {M M₁ M₂ M₀ : LocallyDiscrete C ⥤ᵖ Cat.{w, w'}}

/-- The morphism of the total category given by a morphism of a fibre. -/
private def vert (P : LocallyDiscrete C ⥤ᵖ Cat.{w, w'}) (b : C) {x y : P.obj ⟨b⟩} (f : x ⟶ y) :
    (⟨b, x⟩ : Pseudofunctor.Grothendieck P) ⟶ ⟨b, y⟩ :=
  ⟨𝟙 b, (P.mapId ⟨b⟩).hom.toNatTrans.app _ ≫ f⟩

variable {P : LocallyDiscrete C ⥤ᵖ Cat.{w, w'}}

/-- A morphism of the total category followed by a morphism of a fibre. -/
private theorem comp_vert {X : Pseudofunctor.Grothendieck P} {b : C} {x y : P.obj ⟨b⟩}
    (f : X ⟶ ⟨b, x⟩) (v : x ⟶ y) :
    f ≫ vert P b v = (⟨f.base, f.fiber ≫ v⟩ : X ⟶ ⟨b, y⟩) := by
  refine Pseudofunctor.Grothendieck.Hom.ext _ _ (Category.comp_id _) ?_
  have h := Pseudofunctor.Grothendieck.Hom.congr (Category.comp_id f)
  simp only [Pseudofunctor.Grothendieck.categoryStruct_comp_fiber,
    Pseudofunctor.Grothendieck.categoryStruct_id_fiber,
    Pseudofunctor.Grothendieck.categoryStruct_id_base] at h
  simp only [vert, Pseudofunctor.Grothendieck.categoryStruct_comp_fiber]
  rw [reassoc_of% h]
  simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- A morphism of a fibre followed by a morphism of the total category. -/
private theorem vert_comp_hom {b : C} {x y : P.obj ⟨b⟩} {W : Pseudofunctor.Grothendieck P}
    (u : x ⟶ y) (g : (⟨b, y⟩ : Pseudofunctor.Grothendieck P) ⟶ W) :
    vert P b u ≫ g =
      (⟨g.base, (P.map g.base.toLoc).toFunctor.map u ≫ g.fiber⟩ :
        (⟨b, x⟩ : Pseudofunctor.Grothendieck P) ⟶ W) := by
  refine Pseudofunctor.Grothendieck.Hom.ext _ _ (Category.id_comp _) ?_
  have h := Pseudofunctor.Grothendieck.Hom.congr (Category.id_comp
    (⟨g.base, 𝟙 _⟩ : (⟨b, x⟩ : Pseudofunctor.Grothendieck P) ⟶
      ⟨W.base, (P.map g.base.toLoc).toFunctor.obj x⟩))
  simp only [Pseudofunctor.Grothendieck.categoryStruct_comp_fiber,
    Pseudofunctor.Grothendieck.categoryStruct_id_fiber,
    Pseudofunctor.Grothendieck.categoryStruct_id_base, Category.comp_id] at h
  simp only [vert, Pseudofunctor.Grothendieck.categoryStruct_comp_fiber]
  rw [Functor.map_comp]
  simp only [Category.assoc]
  rw [reassoc_of% h]
  simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

private theorem vert_id (b : C) (x : P.obj ⟨b⟩) : vert P b (𝟙 x) = 𝟙 _ :=
  congrArg (fun m => (⟨𝟙 b, m⟩ : (⟨b, x⟩ : Pseudofunctor.Grothendieck P) ⟶ ⟨b, x⟩))
    (Category.comp_id _)

private theorem vert_comp (b : C) {x y z : P.obj ⟨b⟩} (f : x ⟶ y) (g : y ⟶ z) :
    vert P b (f ≫ g) = vert P b f ≫ vert P b g := by
  rw [comp_vert]
  exact congrArg (fun m => (⟨𝟙 b, m⟩ : (⟨b, x⟩ : Pseudofunctor.Grothendieck P) ⟶ ⟨b, z⟩))
    (Category.assoc _ _ _).symm

/-- The inclusion of a fibre is faithful. -/
private theorem vert_injective (b : C) {x y : P.obj ⟨b⟩} {f f' : x ⟶ y}
    (h : vert P b f = vert P b f') : f = f' := by
  have h' := Pseudofunctor.Grothendieck.Hom.congr h
  simp only [vert, eqToHom_refl, Category.id_comp] at h'
  exact (cancel_epi ((Cat.Hom.toNatIso (P.mapId ⟨b⟩)).hom.app x)).1 h'

/-- A morphism of the total category over an identity comes from the fibre. -/
private theorem exists_vert_eq (b : C) {x y : P.obj ⟨b⟩}
    (φ : (⟨b, x⟩ : Pseudofunctor.Grothendieck P) ⟶ ⟨b, y⟩) (hφ : φ.base = 𝟙 b) :
    ∃ f : x ⟶ y, vert P b f = φ := by
  obtain ⟨β, φ⟩ := φ
  subst hφ
  refine ⟨(Cat.Hom.toNatIso (P.mapId ⟨b⟩)).inv.app x ≫ φ, ?_⟩
  exact congrArg (fun m => (⟨𝟙 b, m⟩ : (⟨b, x⟩ : Pseudofunctor.Grothendieck P) ⟶ ⟨b, y⟩))
    ((Cat.Hom.toNatIso (P.mapId ⟨b⟩)).hom_inv_id_app_assoc x φ)

/-- The morphism of total categories induced by a strong transformation preserves the fibre
inclusions on morphisms. -/
private theorem grothendieckMap_vert {Q : LocallyDiscrete C ⥤ᵖ Cat.{w, w'}} (α : P ⟶ Q)
    (b : C) {x y : P.obj ⟨b⟩} (f : x ⟶ y) :
    (Pseudofunctor.Grothendieck.map α).map (vert P b f) =
      vert Q b ((α.app ⟨b⟩).toFunctor.map f) := by
  have h := Pseudofunctor.Grothendieck.Hom.congr
    ((Pseudofunctor.Grothendieck.map α).map_id (⟨b, x⟩ : Pseudofunctor.Grothendieck P))
  simp only [Pseudofunctor.Grothendieck.categoryStruct_id_fiber,
    Pseudofunctor.Grothendieck.map_map_fiber, eqToHom_refl, Category.id_comp,
    Pseudofunctor.Grothendieck.categoryStruct_id_base] at h
  refine Pseudofunctor.Grothendieck.Hom.ext _ _ rfl ?_
  refine (Category.id_comp _).trans ?_
  refine (congrArg ((α.naturality (𝟙 b).toLoc).inv.toNatTrans.app x ≫ ·)
    ((α.app ⟨b⟩).toFunctor.map_comp _ _)).trans ?_
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ (α.app ⟨b⟩).toFunctor.map f) h)

/-- The naturality of an isomorphism of squares of pseudofunctors, at an object. -/
private theorem modification_app_naturality_cov (k : M ⟶ M₁) (r : M ⟶ M₂) (q : M₁ ⟶ M₀)
    (t : M₂ ⟶ M₀) (ε : k ≫ q ≅ r ≫ t) {a a' : C} (b : a ⟶ a') (z : M.obj ⟨a⟩) :
    (ε.hom.as.app ⟨a'⟩).toNatTrans.app ((M.map b.toLoc).toFunctor.obj z) ≫
        (t.app ⟨a'⟩).toFunctor.map ((r.naturality b.toLoc).hom.toNatTrans.app z) ≫
          (t.naturality b.toLoc).hom.toNatTrans.app ((r.app ⟨a⟩).toFunctor.obj z) =
      (q.app ⟨a'⟩).toFunctor.map ((k.naturality b.toLoc).hom.toNatTrans.app z) ≫
        (q.naturality b.toLoc).hom.toNatTrans.app ((k.app ⟨a⟩).toFunctor.obj z) ≫
          (M₀.map b.toLoc).toFunctor.map ((ε.hom.as.app ⟨a⟩).toNatTrans.app z) := by
  have h := congrArg (fun τ => τ.toNatTrans.app z) (ε.hom.as.naturality b.toLoc)
  have h' : (ε.hom.as.app ⟨a'⟩).toNatTrans.app ((M.map b.toLoc).toFunctor.obj z) ≫ 𝟙 _ ≫
        (t.app ⟨a'⟩).toFunctor.map ((r.naturality b.toLoc).hom.toNatTrans.app z) ≫ 𝟙 _ ≫
          (t.naturality b.toLoc).hom.toNatTrans.app ((r.app ⟨a⟩).toFunctor.obj z) ≫ 𝟙 _ =
      (𝟙 _ ≫ (q.app ⟨a'⟩).toFunctor.map ((k.naturality b.toLoc).hom.toNatTrans.app z) ≫ 𝟙 _ ≫
        (q.naturality b.toLoc).hom.toNatTrans.app ((k.app ⟨a⟩).toFunctor.obj z) ≫ 𝟙 _) ≫
          (M₀.map b.toLoc).toFunctor.map ((ε.hom.as.app ⟨a⟩).toNatTrans.app z) := h
  simp only [Category.id_comp, Category.comp_id, Category.assoc] at h'
  exact h'

/-- A square of pseudofunctors commuting up to a modification which is a 2-pullback in every
fibre gives a 2-pullback square of total categories, commuting up to a vertical isomorphism. -/
theorem exists_grothendieck_pullback (k : M ⟶ M₁) (r : M ⟶ M₂) (q : M₁ ⟶ M₀) (t : M₂ ⟶ M₀)
    (ε : k ≫ q ≅ r ≫ t)
    (full : ∀ (j : C) {x y : M.obj ⟨j⟩}
      (n : (k.app ⟨j⟩).toFunctor.obj x ⟶ (k.app ⟨j⟩).toFunctor.obj y)
      (g : (r.app ⟨j⟩).toFunctor.obj x ⟶ (r.app ⟨j⟩).toFunctor.obj y),
      (q.app ⟨j⟩).toFunctor.map n ≫ (ε.hom.as.app ⟨j⟩).toNatTrans.app y =
        (ε.hom.as.app ⟨j⟩).toNatTrans.app x ≫ (t.app ⟨j⟩).toFunctor.map g →
      ∃! h : x ⟶ y, (k.app ⟨j⟩).toFunctor.map h = n ∧ (r.app ⟨j⟩).toFunctor.map h = g)
    (ess : ∀ (j : C) (y : M₁.obj ⟨j⟩) (c : M₂.obj ⟨j⟩)
      (ζ : (q.app ⟨j⟩).toFunctor.obj y ≅ (t.app ⟨j⟩).toFunctor.obj c),
      ∃ (z : M.obj ⟨j⟩) (a : y ≅ (k.app ⟨j⟩).toFunctor.obj z)
        (d : c ≅ (r.app ⟨j⟩).toFunctor.obj z),
        (q.app ⟨j⟩).toFunctor.map a.hom ≫ (ε.hom.as.app ⟨j⟩).toNatTrans.app z =
          ζ.hom ≫ (t.app ⟨j⟩).toFunctor.map d.hom) :
    ∃ E : Grothendieck.map k ⋙ Grothendieck.map q ≅ Grothendieck.map r ⋙ Grothendieck.map t,
      (∀ x : M.Grothendieck, E.hom.app x =
        (⟨𝟙 x.base, (M₀.mapId ⟨x.base⟩).hom.toNatTrans.app _ ≫
          (ε.hom.as.app ⟨x.base⟩).toNatTrans.app x.fiber⟩ :
          (Grothendieck.map k ⋙ Grothendieck.map q).obj x ⟶
            (Grothendieck.map r ⋙ Grothendieck.map t).obj x)) ∧
      (∀ x, ∃ h, (Grothendieck.forget M₀).map (E.hom.app x) = eqToHom h) ∧
      (∀ {x y : M.Grothendieck}
        (n : (Grothendieck.map k).obj x ⟶ (Grothendieck.map k).obj y)
        (g : (Grothendieck.map r).obj x ⟶ (Grothendieck.map r).obj y),
        (Grothendieck.map q).map n ≫ E.hom.app y = E.hom.app x ≫ (Grothendieck.map t).map g →
          ∃! h : x ⟶ y, (Grothendieck.map k).map h = n ∧ (Grothendieck.map r).map h = g) ∧
      ∀ (y : M₁.Grothendieck) (c : M₂.Grothendieck)
        (ζ : (Grothendieck.map q).obj y ≅ (Grothendieck.map t).obj c),
        (∃ h, (Grothendieck.forget M₀).map ζ.hom = eqToHom h) →
        ∃ (z : M.Grothendieck) (a : y ≅ (Grothendieck.map k).obj z)
          (d : c ≅ (Grothendieck.map r).obj z),
          (Grothendieck.map q).map a.hom ≫ E.hom.app z =
            ζ.hom ≫ (Grothendieck.map t).map d.hom ∧
          ∃ h, (Grothendieck.forget M₀).map ((Grothendieck.map q).map a.hom) = eqToHom h := by
  let E : Grothendieck.map k ⋙ Grothendieck.map q ≅
      Grothendieck.map r ⋙ Grothendieck.map t :=
    (eqToIso (Grothendieck.map_comp_eq k q)).symm ≪≫ grothendieckMapIso ε ≪≫
      eqToIso (Grothendieck.map_comp_eq r t)
  have hE : ∀ x : M.Grothendieck, E.hom.app x = vert M₀ x.base
      ((ε.hom.as.app ⟨x.base⟩).toNatTrans.app x.fiber) := fun x => by
    refine Eq.trans ?_ (grothendieckMapIso_hom_app ε x)
    simp only [E, Iso.trans_hom, Iso.symm_hom, eqToIso.hom, eqToIso.inv, NatTrans.comp_app,
      eqToHom_app]
    exact (Category.id_comp _).trans (Category.comp_id _)
  have faith : ∀ (j : C) {x y : M.obj ⟨j⟩} (m m' : x ⟶ y),
      (k.app ⟨j⟩).toFunctor.map m = (k.app ⟨j⟩).toFunctor.map m' →
      (r.app ⟨j⟩).toFunctor.map m = (r.app ⟨j⟩).toFunctor.map m' → m = m' := by
    intro j x y m m' e₁ e₂
    exact (full j _ _ ((ε.hom.as.app ⟨j⟩).toNatTrans.naturality m')).unique
      ⟨e₁, e₂⟩ ⟨rfl, rfl⟩
  refine ⟨E, hE, fun x => ?_, fun {x y} n g hsq => ?_, fun y c ζ hζ => ?_⟩
  · rw [hE]
    exact ⟨rfl, rfl⟩
  · obtain ⟨b, φ⟩ := n
    obtain ⟨b', ψ⟩ := g
    rw [hE x, hE y] at hsq
    have hL := comp_vert (X := (Grothendieck.map q).obj ((Grothendieck.map k).obj x))
      ((Grothendieck.map q).map (⟨b, φ⟩ : (Grothendieck.map k).obj x ⟶
        (Grothendieck.map k).obj y)) ((ε.hom.as.app ⟨y.base⟩).toNatTrans.app y.fiber)
    have hR := vert_comp_hom (W := (Grothendieck.map t).obj ((Grothendieck.map r).obj y))
      ((ε.hom.as.app ⟨x.base⟩).toNatTrans.app x.fiber)
      ((Grothendieck.map t).map (⟨b', ψ⟩ : (Grothendieck.map r).obj x ⟶
        (Grothendieck.map r).obj y))
    have htot := hL.symm.trans (hsq.trans hR)
    have hb : b = b' := congrArg Grothendieck.Hom.base htot
    subst hb
    let ik := (Cat.Hom.toNatIso (k.naturality b.toLoc)).app x.fiber
    let ir := (Cat.Hom.toNatIso (r.naturality b.toLoc)).app x.fiber
    let n₁ := ik.hom ≫ φ
    let g₁ := ir.hom ≫ ψ
    have hn₁ : ik.inv ≫ n₁ = φ := ik.inv_hom_id_assoc φ
    have hg₁ : ir.inv ≫ g₁ = ψ := ir.inv_hom_id_assoc ψ
    have key : ∀ h : (M.map b.toLoc).toFunctor.obj x.fiber ⟶ y.fiber,
        (Grothendieck.map k).map (⟨b, h⟩ : x ⟶ y) = ⟨b, φ⟩ ↔
          (k.app ⟨y.base⟩).toFunctor.map h = n₁ := by
      intro h
      constructor
      · intro e
        have e' : ik.inv ≫ (k.app ⟨y.base⟩).toFunctor.map h = φ :=
          (Grothendieck.Hom.congr e).trans (Category.id_comp _)
        exact (cancel_epi ik.inv).1 (e'.trans hn₁.symm)
      · intro e
        refine Grothendieck.Hom.ext _ _ rfl ?_
        refine (Category.id_comp _).trans ?_
        change ik.inv ≫ (k.app ⟨y.base⟩).toFunctor.map h = φ
        rw [e]
        exact hn₁
    have key' : ∀ h : (M.map b.toLoc).toFunctor.obj x.fiber ⟶ y.fiber,
        (Grothendieck.map r).map (⟨b, h⟩ : x ⟶ y) = ⟨b, ψ⟩ ↔
          (r.app ⟨y.base⟩).toFunctor.map h = g₁ := by
      intro h
      constructor
      · intro e
        have e' : ir.inv ≫ (r.app ⟨y.base⟩).toFunctor.map h = ψ :=
          (Grothendieck.Hom.congr e).trans (Category.id_comp _)
        exact (cancel_epi ir.inv).1 (e'.trans hg₁.symm)
      · intro e
        refine Grothendieck.Hom.ext _ _ rfl ?_
        refine (Category.id_comp _).trans ?_
        change ir.inv ≫ (r.app ⟨y.base⟩).toFunctor.map h = ψ
        rw [e]
        exact hg₁
    have sq : (q.app ⟨y.base⟩).toFunctor.map n₁ ≫
          (ε.hom.as.app ⟨y.base⟩).toNatTrans.app y.fiber =
        (ε.hom.as.app ⟨y.base⟩).toNatTrans.app ((M.map b.toLoc).toFunctor.obj x.fiber) ≫
          (t.app ⟨y.base⟩).toFunctor.map g₁ := by
      have hmod := modification_app_naturality_cov k r q t ε b x.fiber
      let iq := (Cat.Hom.toNatIso (q.naturality b.toLoc)).app
        ((k.app ⟨x.base⟩).toFunctor.obj x.fiber)
      let it := (Cat.Hom.toNatIso (t.naturality b.toLoc)).app
        ((r.app ⟨x.base⟩).toFunctor.obj x.fiber)
      let ex := (ε.hom.as.app ⟨x.base⟩).toNatTrans.app x.fiber
      let ey := (ε.hom.as.app ⟨y.base⟩).toNatTrans.app y.fiber
      have hf : (iq.inv ≫ (q.app ⟨y.base⟩).toFunctor.map φ) ≫ ey =
          (M₀.map b.toLoc).toFunctor.map ex ≫ it.inv ≫ (t.app ⟨y.base⟩).toFunctor.map ψ :=
        (Grothendieck.Hom.congr htot).trans (Category.id_comp _)
      have hf' : (q.app ⟨y.base⟩).toFunctor.map φ ≫ ey =
          iq.hom ≫ (M₀.map b.toLoc).toFunctor.map ex ≫ it.inv ≫
            (t.app ⟨y.base⟩).toFunctor.map ψ := by
        refine Eq.trans ?_ (congrArg (iq.hom ≫ ·) hf)
        refine Eq.trans ?_ (congrArg (iq.hom ≫ ·) (Category.assoc _ _ _)).symm
        exact (iq.hom_inv_id_assoc _).symm
      have hmod' : (ε.hom.as.app ⟨y.base⟩).toNatTrans.app
            ((M.map b.toLoc).toFunctor.obj x.fiber) ≫
          (t.app ⟨y.base⟩).toFunctor.map ir.hom ≫ it.hom =
          (q.app ⟨y.base⟩).toFunctor.map ik.hom ≫ iq.hom ≫
            (M₀.map b.toLoc).toFunctor.map ex := hmod
      have key : (q.app ⟨y.base⟩).toFunctor.map n₁ ≫ ey =
          (q.app ⟨y.base⟩).toFunctor.map ik.hom ≫ iq.hom ≫
            (M₀.map b.toLoc).toFunctor.map ex ≫ it.inv ≫
              (t.app ⟨y.base⟩).toFunctor.map ψ := by
        show (q.app ⟨y.base⟩).toFunctor.map (ik.hom ≫ φ) ≫ ey = _
        rw [CategoryTheory.Functor.map_comp, Category.assoc]
        exact congrArg ((q.app ⟨y.base⟩).toFunctor.map ik.hom ≫ ·) hf'
      refine key.trans ?_
      calc (q.app ⟨y.base⟩).toFunctor.map ik.hom ≫ iq.hom ≫
            (M₀.map b.toLoc).toFunctor.map ex ≫ it.inv ≫
              (t.app ⟨y.base⟩).toFunctor.map ψ
          = ((q.app ⟨y.base⟩).toFunctor.map ik.hom ≫ iq.hom ≫
              (M₀.map b.toLoc).toFunctor.map ex) ≫ it.inv ≫
              (t.app ⟨y.base⟩).toFunctor.map ψ := by
            simp only [Category.assoc]
        _ = ((ε.hom.as.app ⟨y.base⟩).toNatTrans.app
              ((M.map b.toLoc).toFunctor.obj x.fiber) ≫
              (t.app ⟨y.base⟩).toFunctor.map ir.hom ≫ it.hom) ≫ it.inv ≫
              (t.app ⟨y.base⟩).toFunctor.map ψ := by
            rw [hmod']
        _ = (ε.hom.as.app ⟨y.base⟩).toNatTrans.app
              ((M.map b.toLoc).toFunctor.obj x.fiber) ≫
              (t.app ⟨y.base⟩).toFunctor.map g₁ := by
            simp only [Category.assoc, it.hom_inv_id_assoc, ← Functor.map_comp]
            rfl
    obtain ⟨h, ⟨h₁, h₂⟩, hu⟩ := full y.base n₁ g₁ sq
    refine ⟨⟨b, h⟩, ⟨(key h).2 h₁, (key' h).2 h₂⟩, ?_⟩
    rintro ⟨b'', h'⟩ ⟨e₁, e₂⟩
    have hb'' : b'' = b := congrArg Grothendieck.Hom.base e₁
    subst hb''
    obtain rfl := hu h' ⟨(key h').1 e₁, (key' h').1 e₂⟩
    rfl
  · obtain ⟨j, y⟩ := y
    obtain ⟨j', c⟩ := c
    obtain ⟨hj, hζ⟩ := hζ
    change j = j' at hj
    subst hj
    have hinv : ζ.inv.base = 𝟙 j := by
      have h := congrArg Grothendieck.Hom.base ζ.hom_inv_id
      change ζ.hom.base ≫ ζ.inv.base = 𝟙 j at h
      change ζ.hom.base = 𝟙 j at hζ
      rw [hζ] at h
      exact (Category.id_comp _).symm.trans h
    obtain ⟨f, hf⟩ := exists_vert_eq (P := M₀) j ζ.hom hζ
    obtain ⟨f', hf'⟩ := exists_vert_eq (P := M₀) j ζ.inv hinv
    let ζ₀ : (q.app ⟨j⟩).toFunctor.obj y ≅ (t.app ⟨j⟩).toFunctor.obj c :=
      { hom := f
        inv := f'
        hom_inv_id := vert_injective (P := M₀) j (by
          rw [vert_comp, vert_id, hf, hf']
          exact ζ.hom_inv_id)
        inv_hom_id := vert_injective (P := M₀) j (by
          rw [vert_comp, vert_id, hf, hf']
          exact ζ.inv_hom_id) }
    obtain ⟨z, a, d, hz⟩ := ess j y c ζ₀
    have hA : (Grothendieck.map q).map (vert M₁ j a.hom) =
        vert M₀ j ((q.app ⟨j⟩).toFunctor.map a.hom) :=
      grothendieckMap_vert q j a.hom
    have hD : (Grothendieck.map t).map (vert M₂ j d.hom) =
        vert M₀ j ((t.app ⟨j⟩).toFunctor.map d.hom) :=
      grothendieckMap_vert t j d.hom
    let A : (⟨j, y⟩ : M₁.Grothendieck) ≅ ⟨j, (k.app ⟨j⟩).toFunctor.obj z⟩ :=
      { hom := vert M₁ j a.hom
        inv := vert M₁ j a.inv
        hom_inv_id := by rw [← vert_comp, a.hom_inv_id, vert_id]
        inv_hom_id := by rw [← vert_comp, a.inv_hom_id, vert_id] }
    let D : (⟨j, c⟩ : M₂.Grothendieck) ≅ ⟨j, (r.app ⟨j⟩).toFunctor.obj z⟩ :=
      { hom := vert M₂ j d.hom
        inv := vert M₂ j d.inv
        hom_inv_id := by rw [← vert_comp, d.hom_inv_id, vert_id]
        inv_hom_id := by rw [← vert_comp, d.inv_hom_id, vert_id] }
    refine ⟨⟨j, z⟩, A, D, ?_, ?_⟩
    · refine (congrArg₂ (· ≫ ·) hA (hE ⟨j, z⟩)).trans ?_
      refine (vert_comp _ _ _).symm.trans ?_
      refine (congrArg (vert M₀ j) hz).trans ?_
      refine (vert_comp _ _ _).trans ?_
      exact congrArg₂ (· ≫ ·) hf hD.symm
    · change ∃ h, ((Grothendieck.map q).map (vert M₁ j a.hom)).base = eqToHom h
      rw [hA]
      exact ⟨rfl, rfl⟩

end HodgeAtoms.Stack
