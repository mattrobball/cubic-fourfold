module

public import Mathlib.CategoryTheory.EqToHom
public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import Mathlib.CategoryTheory.Whiskering
import Mathlib.Tactic.CategoryTheory.Reassoc

public section

open CategoryTheory

namespace HodgeAtoms.Stack

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {F : Type u₁} [Category.{v₁} F] {D : Type u₂} [Category.{v₂} D]
  {V : Type u₃} [Category.{v₃} V] {S : Type u₄} [Category.{v₄} S]

/-- A functor carries a commuting square to a commuting square. -/
theorem mapSquare {F' : Type u₃} [Category.{v₃} F'] (f : F ⥤ F') {a b c d : F} {g : a ⟶ b}
    {h : b ⟶ d} {i : a ⟶ c} {j : c ⟶ d} (w : g ≫ h = i ≫ j) :
    f.map g ≫ f.map h = f.map i ≫ f.map j := by
  rw [← f.map_comp, ← f.map_comp, w]

/-- A functor applied to a triple composite. -/
theorem mapTriple {F' : Type u₃} [Category.{v₃} F'] (f : F ⥤ F') {a b c d : F} {g : a ⟶ b}
    {h : b ⟶ c} {i : c ⟶ d} {j : a ⟶ d} (w : g ≫ h ≫ i = j) :
    f.map g ≫ f.map h ≫ f.map i = f.map j := by
  rw [← f.map_comp, ← f.map_comp, w]

/-- A functor applied to an equality of triple composites. -/
theorem mapTripleSquare {F' : Type u₃} [Category.{v₃} F'] (f : F ⥤ F') {a b c d b' c' : F}
    {g : a ⟶ b} {h : b ⟶ c} {i : c ⟶ d} {g' : a ⟶ b'} {h' : b' ⟶ c'} {i' : c' ⟶ d}
    (w : g ≫ h ≫ i = g' ≫ h' ≫ i') :
    f.map g ≫ f.map h ≫ f.map i = f.map g' ≫ f.map h' ≫ f.map i' := by
  rw [mapTriple f w, f.map_comp, f.map_comp]

/-- Changing the target of an arrow along an equality of functors does not change the arrow. -/
theorem comp_map_eqToIso_inv (f : F ⥤ D) {G G' : S ⥤ F} (h : G = G') (x : S) {a : D}
    (g : a ⟶ f.obj (G'.obj x)) : HEq (g ≫ f.map ((eqToIso h).inv.app x)) g := by
  subst h
  simp

/-- The prescribed projection cell, evaluated at an object. -/
theorem projectionCell_app {N : Type*} [Category* N] {Y : Type*} [Category* Y] {X : Type*}
    [Category* X] {E : Type*} [Category* E] {φ : N ⥤ V} {πV : V ⥤ Y} {πφ πN : N ⥤ Y}
    (mc : πφ ≅ φ ⋙ πV) {bc : Y ⥤ X} {b : V ⥤ F} {pQ : F ⥤ X} (cb : πV ⋙ bc ≅ b ⋙ pQ)
    {a : N ⥤ E} {f : E ⥤ F} (τ : φ ⋙ b ≅ a ⋙ f) {pP : E ⥤ X} (h : f ⋙ pQ = pP)
    (ca : πN ⋙ bc ≅ a ⋙ pP) (x : N) :
    (Functor.isoWhiskerRight mc bc ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft φ cb ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight τ pQ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft a (eqToIso h) ≪≫ ca.symm).hom.app x =
    bc.map (mc.hom.app x) ≫ cb.hom.app (φ.obj x) ≫ pQ.map (τ.hom.app x) ≫
      (eqToIso h).hom.app (a.obj x) ≫ ca.inv.app x := by
  simp

/-- The prescribed zero cell, evaluated at an object and read in the target zero section. -/
theorem zeroCell_app {N : Type*} [Category* N] {Y : Type*} [Category* Y] {X : Type*}
    [Category* X] {E : Type*} [Category* E] {φ : N ⥤ V} {zA : Y ⥤ N} {zφ zB : Y ⥤ V}
    (mc : zφ ≅ zA ⋙ φ) {bc : Y ⥤ X} {b : V ⥤ F} {a : N ⥤ E} {f : E ⥤ F} (τ : φ ⋙ b ≅ a ⋙ f)
    {zP : X ⥤ E} {zPf zQ : X ⥤ F} (ca : zA ⋙ a ≅ bc ⋙ zP) (mc' : zPf ≅ zP ⋙ f) (κ : zPf ≅ zQ)
    (cb : zB ⋙ b ≅ bc ⋙ zQ) (x : Y) :
    (Functor.isoWhiskerRight mc b ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft zA τ ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight ca f ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft bc (mc'.symm ≪≫ κ) ≪≫ cb.symm).hom.app x ≫ cb.hom.app x =
    b.map (mc.hom.app x) ≫ τ.hom.app (zA.obj x) ≫ f.map (ca.hom.app x) ≫
      mc'.inv.app (bc.obj x) ≫ κ.hom.app (bc.obj x) := by
  simp

/-- Two identity factors drop out of a composite. -/
theorem dropIdentities {a b c d : F} (m : a ⟶ a) (hm : m = 𝟙 a) (g : a ⟶ b) (h : b ⟶ c)
    (n : c ⟶ c) (hn : n = 𝟙 c) (k : c ⟶ d) : m ≫ g ≫ h ≫ n ≫ k = g ≫ h ≫ k := by
  subst hm hn
  simp

/-- A commuting square extended by one arrow. -/
theorem extendSquare (Z₀ : S ⥤ F) {a b : F} {x y z : S} {i : a ⟶ b} {κ : b ⟶ Z₀.obj y}
    {κ₁ : a ⟶ Z₀.obj x} {g : x ⟶ y} (w : i ≫ κ = κ₁ ≫ Z₀.map g) (m : y ⟶ z) :
    i ≫ κ ≫ Z₀.map m = κ₁ ≫ Z₀.map (g ≫ m) := by
  rw [reassoc_of% w, Z₀.map_comp]

/-- Naturality of an intertwiner, read after the target action comparison: a commuting square of
scalar points gives the commuting square of their action images. -/
theorem intertwinerNaturalPaste (act : D ⥤ F) (b : V ⥤ F) [b.Faithful] {X' X Y' Y : D}
    (e' : X' ⟶ Y') (e : X ⟶ Y) (d : X' ⟶ X) (k : Y' ⟶ Y) (hs : e' ≫ k = d ≫ e)
    {v₁ v₂ v₃ v₄ : V} (m' : v₁ ⟶ v₂) (l : v₂ ⟶ v₄) (n : v₁ ⟶ v₃) (m : v₃ ⟶ v₄)
    (w' : b.obj v₂ ⟶ act.obj Y') (w : b.obj v₄ ⟶ act.obj Y) [Mono w]
    {g' g h' h : F} (τ' : b.obj v₁ ⟶ g') (τ : b.obj v₃ ⟶ g) (α' : g' ⟶ h') (α : g ⟶ h)
    (β' : h' ⟶ act.obj X') (β : h ⟶ act.obj X) (r : g' ⟶ g) (c : h' ⟶ h)
    (hm' : b.map m' ≫ w' = τ' ≫ α' ≫ β' ≫ act.map e')
    (hm : b.map m ≫ w = τ ≫ α ≫ β ≫ act.map e)
    (hl : b.map l ≫ w = w' ≫ act.map k) (hτ : b.map n ≫ τ = τ' ≫ r)
    (hα : r ≫ α = α' ≫ c) (hβ : c ≫ β = β' ≫ act.map d) :
    m' ≫ l = n ≫ m := by
  apply b.map_injective
  rw [← cancel_mono w, b.map_comp, b.map_comp, Category.assoc, Category.assoc, hl, hm,
    reassoc_of% hm', reassoc_of% hτ, reassoc_of% hα, reassoc_of% hβ, ← act.map_comp, hs,
    act.map_comp]

/-- The unit law of an intertwiner, read after the comparison with the canonical point at the
scalar one. -/
theorem intertwinerUnitPaste (act : D ⥤ F) (b : V ⥤ F) [b.Faithful] {X Y Z W : D}
    (e : X ⟶ Y) (v : Y ⟶ W) [IsIso v] (u : X ⟶ Z) (s : Z ⟶ W) (hs : e ≫ v = u ≫ s)
    {v₁ v₂ v₃ : V} (n : v₁ ⟶ v₂) (m : v₂ ⟶ v₃) (o : v₁ ⟶ v₃)
    (w : b.obj v₃ ⟶ act.obj Y) [Mono w]
    {g₁ g₂ h k : F} (τ₁ : b.obj v₁ ⟶ g₁) (τ₁' : g₁ ⟶ b.obj v₁) (hτ₁ : τ₁ ≫ τ₁' = 𝟙 _)
    (τ₂ : b.obj v₂ ⟶ g₂) (r : g₁ ⟶ g₂) (hτ : b.map n ≫ τ₂ = τ₁ ≫ r)
    (α : g₂ ⟶ h) (β : h ⟶ act.obj X) (hm : b.map m ≫ w = τ₂ ≫ α ≫ β ≫ act.map e)
    (c : h ⟶ k) (β' : k ⟶ act.obj Z) (hβ : c ≫ β' = β ≫ act.map u)
    (η : g₁ ⟶ k) (hη : r ≫ α ≫ c = η)
    (ηV : b.obj v₁ ⟶ act.obj W) (hηV : b.map o ≫ w ≫ act.map v = ηV)
    (ηF : g₁ ⟶ act.obj Z) (hlaw : η ≫ β' = ηF) (hnat : τ₁' ≫ ηV = ηF ≫ act.map s) :
    n ≫ m = o := by
  apply b.map_injective
  rw [← cancel_mono (w ≫ act.map v), hηV, b.map_comp, Category.assoc, reassoc_of% hm,
    ← act.map_comp, hs, act.map_comp, ← reassoc_of% hβ, reassoc_of% hτ, reassoc_of% hη,
    reassoc_of% hlaw, ← hnat, reassoc_of% hτ₁]

/-- The zero law of an intertwiner, read after the comparison of the target zero section. -/
theorem intertwinerZeroPaste (act : D ⥤ F) (b : V ⥤ F) [b.Faithful] (Z₀ : S ⥤ F)
    {X Y Z W : D} (e : X ⟶ Y) (v : Y ⟶ W) (u : X ⟶ Z) (s : Z ⟶ W) (hs : e ≫ v = u ≫ s)
    {v₁ v₂ v₃ v₄ v₅ : V} (n : v₁ ⟶ v₂) (l : v₂ ⟶ v₅) (m : v₁ ⟶ v₃) (o : v₃ ⟶ v₄) (x : v₄ ⟶ v₅)
    {x₄ x₅ y₀ y₁ : S} (c₅ : b.obj v₅ ⟶ Z₀.obj x₅) [Mono c₅] (c₄ : b.obj v₄ ⟶ Z₀.obj x₄)
    (θ : x₄ ⟶ x₅) (hx : b.map x ≫ c₅ = c₄ ≫ Z₀.map θ)
    (q : x₄ ⟶ y₁) (t : y₁ ⟶ y₀) (r : y₀ ⟶ x₅) (hθ : θ = q ≫ t ≫ r)
    (w : b.obj v₃ ⟶ act.obj Y) (ζV : act.obj W ⟶ Z₀.obj y₁)
    (ho : w ≫ act.map v ≫ ζV = b.map o ≫ c₄ ≫ Z₀.map q)
    {g₁ g₂ h k z₁ z₂ : F} (τ₁ : b.obj v₁ ⟶ g₁) (α : g₁ ⟶ h) (β : h ⟶ act.obj X)
    (hm : b.map m ≫ w = τ₁ ≫ α ≫ β ≫ act.map e)
    (ζF : act.obj Z ⟶ Z₀.obj y₀) (t' : y₀ ⟶ y₁) (ht : t' ≫ t = 𝟙 _)
    (hnat : act.map s ≫ ζV = ζF ≫ Z₀.map t')
    (c : h ⟶ k) (β' : k ⟶ act.obj Z) (hβ : c ≫ β' = β ≫ act.map u)
    (ζ : k ⟶ z₁) (κ₀ : z₁ ⟶ Z₀.obj y₀) (hlaw : ζ ≫ κ₀ = β' ≫ ζF)
    (j : g₁ ⟶ g₂) (c₀ : g₂ ⟶ z₂) (i : z₂ ⟶ z₁) (hζ : α ≫ c ≫ ζ = j ≫ c₀ ≫ i)
    (κ₁ : z₂ ⟶ Z₀.obj x₅) (q' : x₅ ⟶ y₀) (hq : q' ≫ r = 𝟙 _) (hκ : i ≫ κ₀ = κ₁ ≫ Z₀.map q')
    (τ₂ : b.obj v₂ ⟶ g₂) (hτ : b.map n ≫ τ₂ = τ₁ ≫ j)
    (hl : b.map l ≫ c₅ = τ₂ ≫ c₀ ≫ κ₁) :
    n ≫ l = m ≫ o ≫ x := by
  apply b.map_injective
  have hR : b.map (m ≫ o ≫ x) ≫ c₅ = τ₁ ≫ j ≫ c₀ ≫ κ₁ := by
    simp only [b.map_comp, Category.assoc]
    rw [hx, hθ, Z₀.map_comp, Z₀.map_comp, ← reassoc_of% ho, reassoc_of% hm,
      ← reassoc_of% act.map_comp, hs, act.map_comp, Category.assoc, reassoc_of% hnat,
      ← reassoc_of% Z₀.map_comp, ht, Z₀.map_id, Category.id_comp, ← reassoc_of% hβ,
      ← reassoc_of% hlaw, reassoc_of% hζ, reassoc_of% hκ, ← Z₀.map_comp, hq, Z₀.map_id,
      Category.comp_id]
  rw [← cancel_mono c₅, hR, b.map_comp, Category.assoc, hl, reassoc_of% hτ]

end HodgeAtoms.Stack
