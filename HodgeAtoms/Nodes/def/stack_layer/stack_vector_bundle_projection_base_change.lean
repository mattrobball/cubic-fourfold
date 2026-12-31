module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_vector_bundle_projection
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_map_iso
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_vector_bundle_projection.api
import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp.is_equivalence
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.co_grothendieck_hom_is_iso_of_components
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback.api

public section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry Limits
open scoped Bicategory Pseudofunctor.StrongTrans

universe w v u v₁ u₁

namespace HodgeAtoms.Stack

section Vertical

variable {C : Type u₁} [Category.{v₁} C] {F G H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, u}}

private theorem vertical_comp {S : C} {x y : F.obj ⟨op S⟩} (φ : x ⟶ y) {Z : F.CoGrothendieck}
    (m : (⟨S, y⟩ : F.CoGrothendieck) ⟶ Z) :
    (Pseudofunctor.CoGrothendieck.ι F S).map φ ≫ m =
      (⟨m.base, φ ≫ m.fiber⟩ : (⟨S, x⟩ : F.CoGrothendieck) ⟶ Z) := by
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ (Category.id_comp _) ?_
  simp [Pseudofunctor.CoGrothendieck.ι, F.mapComp_id_right_inv_app,
    Bicategory.Strict.rightUnitor_eqToIso, ← NatTrans.naturality_assoc, PrelaxFunctor.map₂_eqToHom]
  exact (Category.assoc _ _ _).symm

private theorem comp_vertical {S : C} {x y : F.obj ⟨op S⟩} {X : F.CoGrothendieck}
    (m : X ⟶ (⟨S, x⟩ : F.CoGrothendieck)) (φ : x ⟶ y) :
    m ≫ (Pseudofunctor.CoGrothendieck.ι F S).map φ =
      (⟨m.base, m.fiber ≫ (F.map m.base.op.toLoc).toFunctor.map φ⟩ :
        X ⟶ (⟨S, y⟩ : F.CoGrothendieck)) := by
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ (Category.comp_id _) ?_
  simp [Pseudofunctor.CoGrothendieck.ι, F.mapComp_id_left_inv_app,
    Bicategory.Strict.leftUnitor_eqToIso, PrelaxFunctor.map₂_eqToHom]
  have e : (F.mapId ⟨op S⟩).inv.toNatTrans.app y ≫ (F.mapId ⟨op S⟩).hom.toNatTrans.app y =
      𝟙 _ := congrArg (fun m => m.toNatTrans.app y) (F.mapId ⟨op S⟩).inv_hom_id
  rw [← Functor.map_comp_assoc (F.map m.base.op.toLoc).toFunctor
    ((F.mapId ⟨op S⟩).inv.toNatTrans.app y), e]
  refine congrArg (fun z => m.fiber ≫ (F.map m.base.op.toLoc).toFunctor.map φ ≫ z) ?_
  exact (congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans (Category.id_comp _)

/-- The total pullback comparison uses the vertical inclusion of the given fibre cell. -/
theorem coGrothendieck_twoFiberProduct_withCell
    {F G H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, max u v}} (α : F ⟶ H) (β : G ⟶ H)
    [∀ U, IsGroupoid (H.obj U)] :
    ∃ γ : Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.fst α β) ⋙
          Pseudofunctor.CoGrothendieck.map α ≅
        Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.snd α β) ⋙
          Pseudofunctor.CoGrothendieck.map β,
      (∀ X, γ.hom.app X = (Pseudofunctor.CoGrothendieck.ι H X.base).map X.fiber.iso.hom) ∧
      (∀ {X Y} (m m' : X ⟶ Y),
        (Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.fst α β)).map m =
          (Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.fst α β)).map m' →
        (Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.snd α β)).map m =
          (Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.snd α β)).map m' →
        m = m') ∧
      (∀ X Y
        (g : (Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.fst α β)).obj X ⟶
          (Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.fst α β)).obj Y)
        (k : (Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.snd α β)).obj X ⟶
          (Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.snd α β)).obj Y),
        (Pseudofunctor.CoGrothendieck.map α).map g ≫ γ.hom.app Y =
          γ.hom.app X ≫ (Pseudofunctor.CoGrothendieck.map β).map k →
        ∃ h : X ⟶ Y,
          (Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.fst α β)).map h = g ∧
          (Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.snd α β)).map h = k) ∧
      (∀ (c : F.CoGrothendieck) (t : G.CoGrothendieck)
        (e : (Pseudofunctor.CoGrothendieck.map β).obj t ≅
          (Pseudofunctor.CoGrothendieck.map α).obj c),
        ∃ (X : (TauCeti.Stack.twoFiberProduct α β).CoGrothendieck)
          (a : (Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.fst α β)).obj X ≅ c)
          (b : (Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.snd α β)).obj X ≅ t),
          γ.hom.app X ≫ (Pseudofunctor.CoGrothendieck.map β).map b.hom ≫ e.hom =
            (Pseudofunctor.CoGrothendieck.map α).map a.hom) := by
  have h1 : ∀ {X Y : (TauCeti.Stack.twoFiberProduct α β).CoGrothendieck} (m : X ⟶ Y),
      (Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.fst α β)).map m =
        ⟨m.base, m.fiber.fst⟩ := fun m =>
    Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl
      ((Category.comp_id m.fiber.fst).trans (Category.comp_id m.fiber.fst).symm)
  have h2 : ∀ {X Y : (TauCeti.Stack.twoFiberProduct α β).CoGrothendieck} (m : X ⟶ Y),
      (Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.snd α β)).map m =
        ⟨m.base, m.fiber.snd⟩ := fun m =>
    Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl
      ((Category.comp_id m.fiber.snd).trans (Category.comp_id m.fiber.snd).symm)
  have hw : ∀ {X Y : (TauCeti.Stack.twoFiberProduct α β).CoGrothendieck} (g : X.base ⟶ Y.base)
      (a : X.fiber.fst ⟶ (F.map g.op.toLoc).toFunctor.obj Y.fiber.fst)
      (b : X.fiber.snd ⟶ (G.map g.op.toLoc).toFunctor.obj Y.fiber.snd),
      (α.app ⟨op X.base⟩).toFunctor.map a ≫
          (α.naturality g.op.toLoc).hom.toNatTrans.app Y.fiber.fst ≫
          (H.map g.op.toLoc).toFunctor.map Y.fiber.iso.hom =
        X.fiber.iso.hom ≫ (β.app ⟨op X.base⟩).toFunctor.map b ≫
          (β.naturality g.op.toLoc).hom.toNatTrans.app Y.fiber.snd →
      (α.app ⟨op X.base⟩).toFunctor.map a ≫
          (((TauCeti.Stack.twoFiberProduct α β).map g.op.toLoc).toFunctor.obj Y.fiber).iso.hom =
        X.fiber.iso.hom ≫ (β.app ⟨op X.base⟩).toFunctor.map b := by
    intro X Y g a b h
    change _ ≫ ((α.naturality g.op.toLoc).hom.toNatTrans.app Y.fiber.fst ≫
      (H.map g.op.toLoc).toFunctor.map Y.fiber.iso.hom ≫
      (β.naturality g.op.toLoc).inv.toNatTrans.app Y.fiber.snd) = _
    have h2 := congrArg (· ≫ (β.naturality g.op.toLoc).inv.toNatTrans.app Y.fiber.snd) h
    simp only [Category.assoc, Cat.Hom.hom_inv_id_toNatTrans_app] at h2
    erw [Category.comp_id] at h2
    exact h2
  have hγ : ∀ {X Y : (TauCeti.Stack.twoFiberProduct α β).CoGrothendieck} (m : X ⟶ Y),
      (Pseudofunctor.CoGrothendieck.map α).map
            ((Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.fst α β)).map m) ≫
          (Pseudofunctor.CoGrothendieck.ι H Y.base).map Y.fiber.iso.hom =
        (Pseudofunctor.CoGrothendieck.ι H X.base).map X.fiber.iso.hom ≫
          (Pseudofunctor.CoGrothendieck.map β).map
            ((Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.snd α β)).map m) := by
    intro X Y m
    rw [h1, h2]
    refine (comp_vertical _ _).trans (Eq.trans ?_ (vertical_comp _ _).symm)
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
    refine Eq.trans ?_ (Category.comp_id _).symm
    have w : (α.app ⟨op X.base⟩).toFunctor.map m.fiber.fst ≫
          (α.naturality m.base.op.toLoc).hom.toNatTrans.app Y.fiber.fst ≫
          (H.map m.base.op.toLoc).toFunctor.map Y.fiber.iso.hom ≫
          (β.naturality m.base.op.toLoc).inv.toNatTrans.app Y.fiber.snd =
        X.fiber.iso.hom ≫ (β.app ⟨op X.base⟩).toFunctor.map m.fiber.snd := m.fiber.w
    let n := (Cat.Hom.toNatIso (β.naturality m.base.op.toLoc)).app Y.fiber.snd
    have w1 : ((α.app ⟨op X.base⟩).toFunctor.map m.fiber.fst ≫
          (α.naturality m.base.op.toLoc).hom.toNatTrans.app Y.fiber.fst ≫
          (H.map m.base.op.toLoc).toFunctor.map Y.fiber.iso.hom) ≫ n.inv =
        X.fiber.iso.hom ≫ (β.app ⟨op X.base⟩).toFunctor.map m.fiber.snd :=
      (Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans w)
    have w2 := (Iso.comp_inv_eq n).1 w1
    change ((α.app ⟨op X.base⟩).toFunctor.map m.fiber.fst ≫
          (α.naturality m.base.op.toLoc).hom.toNatTrans.app Y.fiber.fst) ≫
          (H.map m.base.op.toLoc).toFunctor.map Y.fiber.iso.hom =
        X.fiber.iso.hom ≫ (β.app ⟨op X.base⟩).toFunctor.map m.fiber.snd ≫
          (β.naturality m.base.op.toLoc).hom.toNatTrans.app Y.fiber.snd
    exact (Category.assoc _ _ _).trans (w2.trans (Category.assoc _ _ _))
  let γ : Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.fst α β) ⋙
          Pseudofunctor.CoGrothendieck.map α ≅
        Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.snd α β) ⋙
          Pseudofunctor.CoGrothendieck.map β :=
    NatIso.ofComponents
      (fun X => (Pseudofunctor.CoGrothendieck.ι H X.base).mapIso X.fiber.iso)
      (fun m => hγ m)
  refine ⟨γ, fun _ => rfl, ?_, ?_, ?_⟩
  · intro X Y m m' ha hb
    rw [h1, h1] at ha
    rw [h2, h2] at hb
    obtain ⟨g, f⟩ := m
    obtain ⟨g', f'⟩ := m'
    obtain rfl : g = g' := congrArg Pseudofunctor.CoGrothendieck.Hom.base ha
    have ha' : f.fst = f'.fst := (Pseudofunctor.CoGrothendieck.Hom.congr ha).trans (Category.comp_id _)
    have hb' : f.snd = f'.snd := (Pseudofunctor.CoGrothendieck.Hom.congr hb).trans (Category.comp_id _)
    obtain rfl : f = f' := CategoricalPullback.hom_ext ha' hb' 
    rfl
  · intro X Y g k h
    obtain ⟨g, a⟩ := g
    obtain ⟨g', b⟩ := k
    have h0 := (comp_vertical _ _).symm.trans (h.trans (vertical_comp _ _))
    obtain rfl : g = g' := congrArg Pseudofunctor.CoGrothendieck.Hom.base h0
    have h' := (Pseudofunctor.CoGrothendieck.Hom.congr h0).trans (Category.comp_id _)
    let f : X.fiber ⟶ ((TauCeti.Stack.twoFiberProduct α β).map g.op.toLoc).toFunctor.obj Y.fiber :=
      CategoricalPullback.Hom.mk a b (hw g a b ((Category.assoc _ _ _).symm.trans h'))
    exact ⟨⟨g, f⟩, h1 _, h2 _⟩
  · intro c t e
    have : IsIso e.hom.base :=
      inferInstanceAs (IsIso ((Pseudofunctor.CoGrothendieck.forget H).map e.hom))
    let g : t.base ⟶ c.base := e.hom.base
    have : IsIso g := this
    let y := (F.map g.op.toLoc).toFunctor.obj c.fiber
    let q : (⟨t.base, y⟩ : F.CoGrothendieck) ⟶ c := ⟨g, 𝟙 y⟩
    have : IsIso q.base := inferInstanceAs (IsIso g)
    have : IsIso q.fiber := inferInstanceAs (IsIso (𝟙 y))
    have : IsIso q := coGrothendieck_hom_isIso_of_components q
    let m : (Pseudofunctor.CoGrothendieck.map α).obj ⟨t.base, y⟩ ⟶
        (Pseudofunctor.CoGrothendieck.map β).obj t :=
      (Pseudofunctor.CoGrothendieck.map α).map q ≫ e.inv
    have hm : m.base = 𝟙 t.base := by
      change g ≫ e.inv.base = 𝟙 t.base
      exact congrArg Pseudofunctor.CoGrothendieck.Hom.base e.hom_inv_id
    have key : ∀ (m : (⟨t.base, (α.app ⟨op t.base⟩).toFunctor.obj y⟩ : H.CoGrothendieck) ⟶
          ⟨t.base, (β.app ⟨op t.base⟩).toFunctor.obj t.fiber⟩), m.base = 𝟙 t.base →
        ∃ ψ : (α.app ⟨op t.base⟩).toFunctor.obj y ⟶ (β.app ⟨op t.base⟩).toFunctor.obj t.fiber,
          (Pseudofunctor.CoGrothendieck.ι H t.base).map ψ = m := by
      rintro ⟨mb, mf⟩ hb
      obtain rfl : mb = 𝟙 t.base := hb
      refine ⟨mf ≫ (H.mapId ⟨op t.base⟩).hom.toNatTrans.app _,
        Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_⟩
      change (mf ≫ _) ≫ _ = mf ≫ 𝟙 _
      refine (Category.assoc _ _ _).trans (congrArg (mf ≫ ·) ?_)
      exact congrArg (fun k => k.toNatTrans.app ((β.app ⟨op t.base⟩).toFunctor.obj t.fiber))
        (H.mapId ⟨op t.base⟩).hom_inv_id
    obtain ⟨ψ, hψ⟩ := key m hm
    let a : (⟨t.base, y⟩ : F.CoGrothendieck) ≅ c := asIso q
    refine ⟨⟨t.base, CategoricalPullback.mk y t.fiber (asIso ψ)⟩, a, Iso.refl _, ?_⟩
    change (Pseudofunctor.CoGrothendieck.ι H t.base).map ψ ≫
      (Pseudofunctor.CoGrothendieck.map β).map (𝟙 _) ≫ e.hom =
        (Pseudofunctor.CoGrothendieck.map α).map q
    rw [hψ, CategoryTheory.Functor.map_id]
    exact (congrArg (m ≫ ·) (Category.id_comp e.hom)).trans ((Category.assoc _ _ _).trans
      ((congrArg _ e.inv_hom_id).trans (Category.comp_id _)))

theorem coGrothendieck_twoFiberProduct
    {F G H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, max u v}} (α : F ⟶ H) (β : G ⟶ H)
    [∀ U, IsGroupoid (H.obj U)] :
    ∃ γ : Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.fst α β) ⋙
          Pseudofunctor.CoGrothendieck.map α ≅
        Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.snd α β) ⋙
          Pseudofunctor.CoGrothendieck.map β,
      (∀ {X Y} (m m' : X ⟶ Y),
        (Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.fst α β)).map m =
          (Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.fst α β)).map m' →
        (Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.snd α β)).map m =
          (Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.snd α β)).map m' →
        m = m') ∧
      (∀ X Y
        (g : (Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.fst α β)).obj X ⟶
          (Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.fst α β)).obj Y)
        (k : (Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.snd α β)).obj X ⟶
          (Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.snd α β)).obj Y),
        (Pseudofunctor.CoGrothendieck.map α).map g ≫ γ.hom.app Y =
          γ.hom.app X ≫ (Pseudofunctor.CoGrothendieck.map β).map k →
        ∃ h : X ⟶ Y,
          (Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.fst α β)).map h = g ∧
          (Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.snd α β)).map h = k) ∧
      (∀ (c : F.CoGrothendieck) (t : G.CoGrothendieck)
        (e : (Pseudofunctor.CoGrothendieck.map β).obj t ≅
          (Pseudofunctor.CoGrothendieck.map α).obj c),
        ∃ (X : (TauCeti.Stack.twoFiberProduct α β).CoGrothendieck)
          (a : (Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.fst α β)).obj X ≅ c)
          (b : (Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.snd α β)).obj X ≅ t),
          γ.hom.app X ≫ (Pseudofunctor.CoGrothendieck.map β).map b.hom ≫ e.hom =
            (Pseudofunctor.CoGrothendieck.map α).map a.hom) := by
  obtain ⟨γ, _, hinj, hfull, hess⟩ := coGrothendieck_twoFiberProduct_withCell α β
  exact ⟨γ, hinj, hfull, hess⟩

/-- The earlier name of `coGrothendieck_twoFiberProduct_withCell`. -/
theorem coGrothendieck_twoFiberProduct_marked
    {F G H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, max u v}} (α : F ⟶ H) (β : G ⟶ H)
    [∀ U, IsGroupoid (H.obj U)] :
    ∃ γ : Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.fst α β) ⋙
          Pseudofunctor.CoGrothendieck.map α ≅
        Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.snd α β) ⋙
          Pseudofunctor.CoGrothendieck.map β,
      (∀ X, γ.hom.app X = (Pseudofunctor.CoGrothendieck.ι H X.base).map X.fiber.iso.hom) ∧
      (∀ {X Y} (m m' : X ⟶ Y),
        (Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.fst α β)).map m =
          (Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.fst α β)).map m' →
        (Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.snd α β)).map m =
          (Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.snd α β)).map m' →
        m = m') ∧
      (∀ X Y
        (g : (Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.fst α β)).obj X ⟶
          (Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.fst α β)).obj Y)
        (k : (Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.snd α β)).obj X ⟶
          (Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.snd α β)).obj Y),
        (Pseudofunctor.CoGrothendieck.map α).map g ≫ γ.hom.app Y =
          γ.hom.app X ≫ (Pseudofunctor.CoGrothendieck.map β).map k →
        ∃ h : X ⟶ Y,
          (Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.fst α β)).map h = g ∧
          (Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.snd α β)).map h = k) ∧
      (∀ (c : F.CoGrothendieck) (t : G.CoGrothendieck)
        (e : (Pseudofunctor.CoGrothendieck.map β).obj t ≅
          (Pseudofunctor.CoGrothendieck.map α).obj c),
        ∃ (X : (TauCeti.Stack.twoFiberProduct α β).CoGrothendieck)
          (a : (Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.fst α β)).obj X ≅ c)
          (b : (Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.snd α β)).obj X ≅ t),
          γ.hom.app X ≫ (Pseudofunctor.CoGrothendieck.map β).map b.hom ≫ e.hom =
            (Pseudofunctor.CoGrothendieck.map α).map a.hom) :=
  coGrothendieck_twoFiberProduct_withCell α β

end Vertical

/-- A presentation of `T` as the sections of `Sec` over `F : T ⥤ C` pulls back along a functor
`M` which is a pseudo-pullback of `F` along `G`. -/
private theorem exists_elementsEquivalence_of_pullback {C C' T T' : Type*} [Category* C]
    [Category* C'] [Category* T] [Category* T'] (F : T ⥤ C) (G : C' ⥤ C) (M : T' ⥤ C')
    (N : T' ⥤ T) (α : M ⋙ G ≅ N ⋙ F) (Sec : Cᵒᵖ ⥤ Type w) (e : Tᵒᵖ ≌ Sec.Elements)
    (he : e.functor ⋙ Functor.Elements.π Sec = F.op)
    (hfaith : ∀ {t t' : T'} (h k : t ⟶ t'), M.map h = M.map k → N.map h = N.map k → h = k)
    (hfull : ∀ (t t' : T') (g : M.obj t ⟶ M.obj t') (k : N.obj t ⟶ N.obj t'),
      G.map g ≫ α.hom.app t' = α.hom.app t ≫ F.map k →
        ∃ h : t ⟶ t', M.map h = g ∧ N.map h = k)
    (hsurj : ∀ (c : C') (t : T) (β : F.obj t ≅ G.obj c),
      ∃ (t' : T') (a : M.obj t' ≅ c) (b : N.obj t' ≅ t),
        α.hom.app t' ≫ F.map b.hom ≫ β.hom = G.map a.hom) :
    ∃ e' : T'ᵒᵖ ≌ (G.op ⋙ Sec).Elements,
      e'.functor ⋙ Functor.Elements.π (G.op ⋙ Sec) = M.op := by
  have hobj : ∀ t : T, (e.functor.obj (op t)).1 = op (F.obj t) := fun t =>
    Functor.congr_obj he (op t)
  have hmap : ∀ {t t' : T} (k : t ⟶ t'), (e.functor.map k.op).1 =
      eqToHom (hobj t') ≫ (F.map k).op ≫ eqToHom (hobj t).symm := fun k =>
    Functor.congr_hom he k.op
  let s : ∀ t : T, Sec.obj (op (F.obj t)) := fun t =>
    Sec.map (eqToHom (hobj t)) (e.functor.obj (op t)).2
  have hs : ∀ t : T, (e.functor.obj (op t)).2 = Sec.map (eqToHom (hobj t).symm) (s t) := by
    intro t
    simp only [s, ← ConcreteCategory.comp_apply, ← Functor.map_comp, eqToHom_trans, eqToHom_refl,
      CategoryTheory.Functor.map_id, ConcreteCategory.id_apply]
  have snat : ∀ {t t' : T} (k : t ⟶ t'), Sec.map (F.map k).op (s t') = s t := by
    intro t t' k
    have h := (e.functor.map k.op).map_val
    rw [hmap k, hs t', hs t] at h
    simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp, eqToHom_trans_assoc,
      eqToHom_refl, Category.id_comp] at h
    rw [Functor.map_comp, ConcreteCategory.comp_apply] at h
    exact (ConcreteCategory.bijective_of_isIso (Sec.map (eqToHom (hobj t).symm))).injective h
  have hF : ∀ {t t' : T} (k l : t ⟶ t'), F.map k = F.map l → k = l := by
    intro t t' k l h
    apply Quiver.Hom.op_inj
    apply e.functor.map_injective
    apply Functor.Elements.hom_ext
    exact (hmap k).trans ((congrArg (fun z => eqToHom (hobj t') ≫ z ≫ eqToHom (hobj t).symm)
      (congrArg Quiver.Hom.op h)).trans (hmap l).symm)
  have sfull : ∀ {t t' : T} (g : F.obj t ⟶ F.obj t'), Sec.map g.op (s t') = s t →
      ∃ k : t ⟶ t', F.map k = g := by
    intro t t' g hg
    let x : e.functor.obj (op t') ⟶ e.functor.obj (op t) :=
      Functor.Elements.homMk (eqToHom (hobj t') ≫ g.op ≫ eqToHom (hobj t).symm) (by
        rw [hs t', hs t, ← hg]
        simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp, eqToHom_trans_assoc,
          eqToHom_refl, Category.id_comp])
    obtain ⟨k, hk⟩ := e.functor.map_surjective x
    refine ⟨k.unop, ?_⟩
    have h : (e.functor.map k).hom = x.hom := congrArg Functor.Elements.Hom.hom hk
    have h' := hmap k.unop
    rw [Quiver.Hom.op_unop] at h'
    rw [h'] at h
    apply Quiver.Hom.op_inj
    exact (cancel_mono (eqToHom (hobj t).symm)).1 ((cancel_epi (eqToHom (hobj t'))).1 h)
  have ssurj : ∀ (c : C) (x : Sec.obj (op c)), ∃ (t : T) (β : F.obj t ≅ c),
      Sec.map β.hom.op x = s t := by
    intro c x
    let X : Sec.Elements := Functor.elementsMk _ (op c) x
    let t : T := (e.inverse.obj X).unop
    let i : e.functor.obj (op t) ≅ X := e.counitIso.app X
    let j : op (F.obj t) ≅ op c := eqToIso (hobj t).symm ≪≫ (Functor.Elements.π Sec).mapIso i
    refine ⟨t, j.symm.unop, ?_⟩
    change Sec.map j.inv x = s t
    have h : Sec.map i.inv.hom x = (e.functor.obj (op t)).val := i.inv.map_val
    change Sec.map (i.inv.hom ≫ eqToHom (hobj t)) x = s t
    rw [Functor.map_comp, ConcreteCategory.comp_apply, h]
  let s' : ∀ t : T', Sec.obj (op (G.obj (M.obj t))) := fun t => Sec.map (α.hom.app t).op (s (N.obj t))
  have s'nat : ∀ {t t' : T'} (h : t ⟶ t'), Sec.map (G.map (M.map h)).op (s' t') = s' t := by
    intro t t' h
    have hn : α.hom.app t ≫ F.map (N.map h) = G.map (M.map h) ≫ α.hom.app t' :=
      (α.hom.naturality h).symm
    simp only [s']
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, ← hn, op_comp,
      Functor.map_comp, ConcreteCategory.comp_apply, snat]
  let Φ : T'ᵒᵖ ⥤ (G.op ⋙ Sec).Elements :=
    { obj := fun t => Functor.elementsMk _ (op (M.obj t.unop)) (s' t.unop)
      map := fun h => Functor.Elements.homMk (M.map h.unop).op (s'nat h.unop)
      map_id := fun t => Functor.Elements.hom_ext (congrArg Quiver.Hom.op (M.map_id t.unop))
      map_comp := fun f g =>
        Functor.Elements.hom_ext (congrArg Quiver.Hom.op (M.map_comp g.unop f.unop)) }
  have : Φ.Faithful := ⟨fun {t t'} h k hh => by
    have hM : M.map h.unop = M.map k.unop :=
      Quiver.Hom.op_inj (congrArg Functor.Elements.Hom.hom hh)
    refine Quiver.Hom.unop_inj (hfaith _ _ hM (hF _ _ ?_))
    have nh := α.hom.naturality h.unop
    have nk := α.hom.naturality k.unop
    dsimp only [Functor.comp_map] at nh nk
    rw [hM, nk] at nh
    exact ((cancel_epi (α.hom.app t'.unop)).1 nh).symm⟩
  have : Φ.Full := ⟨fun {t t'} x => by
    let g : M.obj t'.unop ⟶ M.obj t.unop := x.hom.unop
    have hg : Sec.map (G.map g).op (s' t.unop) = s' t'.unop := x.map_val
    obtain ⟨k, hk⟩ := sfull (α.inv.app t'.unop ≫ G.map g ≫ α.hom.app t.unop) (by
      rw [op_comp, op_comp, Functor.map_comp, Functor.map_comp, ConcreteCategory.comp_apply,
        ConcreteCategory.comp_apply]
      change Sec.map (α.inv.app t'.unop).op (Sec.map (G.map g).op (s' t.unop)) = _
      rw [hg]
      simp only [s']
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, Iso.inv_hom_id_app, op_id,
        CategoryTheory.Functor.map_id, ConcreteCategory.id_apply])
    obtain ⟨h, h₁, -⟩ := hfull _ _ g k (by
      rw [hk]
      simp)
    exact ⟨h.op, Functor.Elements.hom_ext (congrArg Quiver.Hom.op h₁)⟩⟩
  have : Φ.EssSurj := ⟨fun X => by
    obtain ⟨t, β, hβ⟩ := ssurj (G.obj X.1.unop) X.2
    obtain ⟨t', a, b, hab⟩ := hsurj X.1.unop t β
    have h : Sec.map (G.map a.hom).op X.val = s' t' := by
      rw [← hab]
      simp only [op_comp, Functor.map_comp, ConcreteCategory.comp_apply, hβ, snat, s']
    refine ⟨op t', ⟨(Functor.Elements.isoMk (x := X) (y := Φ.obj (op t')) a.op h).symm⟩⟩⟩
  have : Φ.IsEquivalence := { }
  exact ⟨Φ.asEquivalence, rfl⟩

/-- Rank-`r` vector bundle projections of stacks are stable under 2-Cartesian base change. -/
@[blueprint "stack_vector_bundle_projection_base_change"]
theorem IsStackVectorBundleProjection.of_isTwoCartesian {A B C D : StackInGroupoids.{u}}
    {top : StackInGroupoids.Hom A B} {left : StackInGroupoids.Hom A C}
    {right : StackInGroupoids.Hom B D} {bottom : StackInGroupoids.Hom C D}
    (hsq : IsTwoCartesian top left right bottom) {r : ℕ}
    (h : IsStackVectorBundleProjection bottom r) :
    IsStackVectorBundleProjection top r := by
  obtain ⟨E, hr, e, he⟩ := (IsStackVectorBundleProjection.iff _ _).1 h
  refine (IsStackVectorBundleProjection.iff _ _).2
    ⟨stackFiniteLocallyFree_pullback right E, fun x t => ?_, ?_⟩
  · rw [stackFiniteLocallyFree_pullback_pullback]
    exact hr ((Pseudofunctor.CoGrothendieck.map right).obj x) t
  obtain ⟨cell, hc⟩ := hsq.exists_lift_isEquivalence
  let l := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} right bottom top left cell
  have hL : (Pseudofunctor.CoGrothendieck.map l).IsEquivalence :=
    coGrothendieckMap_isEquivalence l (fun a => hc a.as)
  have : ∀ U, IsGroupoid (D.toSchPseudofunctor.obj U) := fun U => D.isGroupoid _
  obtain ⟨γ, pf, pfull, psurj⟩ :=
    coGrothendieck_twoFiberProduct.{u, u + 1, u, u + 1} (F := B.toSchPseudofunctor) (G := C.toSchPseudofunctor)
      (H := D.toSchPseudofunctor) right bottom
  let L := Pseudofunctor.CoGrothendieck.map l
  let i : Pseudofunctor.CoGrothendieck.map top ≅
      L ⋙ Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.fst right bottom) :=
    coGrothendieckMapIso (TauCeti.Stack.twoFiberProduct.liftCompFst right bottom top left cell).symm ≪≫
      eqToIso (Pseudofunctor.CoGrothendieck.map_comp_eq _ _)
  let α := Functor.isoWhiskerRight i (Pseudofunctor.CoGrothendieck.map right) ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft L γ ≪≫ (Functor.associator _ _ _).symm
  have hα : ∀ t, α.hom.app t = (Pseudofunctor.CoGrothendieck.map right).map (i.hom.app t) ≫
      γ.hom.app (L.obj t) := fun t => by
    simp [α]
  have key := exists_elementsEquivalence_of_pullback
    (Pseudofunctor.CoGrothendieck.map bottom) (Pseudofunctor.CoGrothendieck.map right)
    (Pseudofunctor.CoGrothendieck.map top)
    (L ⋙ Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.snd right bottom))
    α (E.carrier.val.presheaf ⋙ forget AddCommGrpCat) e he
    (fun h k h₁ h₂ => by
      refine L.map_injective (pf _ _ ?_ h₂)
      have nh := i.hom.naturality h
      have nk := i.hom.naturality k
      rw [h₁, nk] at nh
      exact ((cancel_epi (i.hom.app _)).1 nh).symm)
    (fun t t' g k hgk => by
      obtain ⟨h₀, hg, hk⟩ := pfull (L.obj t) (L.obj t') (i.inv.app t ≫ g ≫ i.hom.app t') k (by
        rw [hα, hα] at hgk
        simp only [Functor.map_comp, Category.assoc] at hgk ⊢
        rw [hgk, ← Functor.map_comp_assoc, Iso.inv_hom_id_app]
        erw [CategoryTheory.Functor.map_id, Category.id_comp])
      obtain ⟨h, rfl⟩ := L.map_surjective h₀
      refine ⟨h, ?_, hk⟩
      have nh := i.hom.naturality h
      erw [hg] at nh
      rw [Iso.hom_inv_id_app_assoc] at nh
      exact (cancel_mono (i.hom.app t')).1 nh)
    (fun c t β => by
      obtain ⟨X, a, b, hab⟩ := psurj c t β
      let j := L.objObjPreimageIso X
      refine ⟨L.objPreimage X, i.app _ ≪≫
        (Pseudofunctor.CoGrothendieck.map
          (TauCeti.Stack.twoFiberProduct.fst right bottom)).mapIso j ≪≫ a,
        (Pseudofunctor.CoGrothendieck.map
          (TauCeti.Stack.twoFiberProduct.snd right bottom)).mapIso j ≪≫ b, ?_⟩
      have hn := γ.hom.naturality j.hom
      dsimp only [Functor.comp_map] at hn
      rw [hα]
      simp only [Iso.trans_hom, Functor.mapIso_hom, Functor.map_comp, Category.assoc, Iso.app_hom]
      rw [← hab, reassoc_of% hn])
  rw [stackFiniteLocallyFree_pullback_carrier_val]
  exact key

end HodgeAtoms.Stack
