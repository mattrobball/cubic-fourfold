module

public import Mathlib.CategoryTheory.Bicategory.Grothendieck

public section

open CategoryTheory

namespace HodgeAtoms.Stack

universe v u

/-- Gluing a projection equation along an isomorphism, with every arrow a variable. -/
theorem projectionGlue {E F : Type*} [Category* E] [Category* F] {π : E ⥤ F}
    {U V x w y : E} (hU : U = x) (hV : V = y) (ε : x ≅ w) (n : w ≅ y)
    {m : x ⟶ w} (hm : ε.hom = m) {r₀ : π.obj x ⟶ π.obj w} (h₀ : π.map m = r₀)
    {A B D G : F} {p : A ⟶ B} {t : B ⟶ D} {c : D ⟶ G} (hr₀ : HEq r₀ (p ≫ t ≫ c))
    (hA : π.obj x = A) (hG : π.obj w = G)
    {A₁ B₁ D₁ G₁ : F} {p₁ : A₁ ⟶ B₁} {t₁ : B₁ ⟶ D₁} {c₁ : D₁ ⟶ G₁}
    {r : π.obj U ⟶ π.obj V} (hr : HEq r (p₁ ≫ t₁ ≫ c₁))
    (hA₁ : A = A₁) (hB : B = B₁) (hD : D = D₁) (hG₁ : π.obj y = G₁)
    (hp : HEq p p₁) (ht : HEq t t₁)
    (hc : ∀ n' : G ⟶ G₁, HEq n' (π.map n.hom) → HEq (c ≫ n') c₁) :
    ∃ e : U ≅ V, HEq e (ε ≪≫ n) ∧ π.map e.hom = r := by
  subst hU hV hm hA hG hA₁ hB hD hG₁
  obtain rfl := eq_of_heq hp
  obtain rfl := eq_of_heq ht
  obtain rfl := eq_of_heq (hc _ HEq.rfl)
  obtain rfl := eq_of_heq hr
  refine ⟨ε ≪≫ n, HEq.rfl, ?_⟩
  rw [Iso.trans_hom, π.map_comp, h₀, eq_of_heq hr₀, Category.assoc, Category.assoc]

/-- `projectionGlue` with values in a total category, for its own composition. -/
theorem coGrothendieck_projectionGlue {E C : Type*} [Category* E] [Category* C]
    {H : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v, u}} {π : E ⥤ H.CoGrothendieck}
    {U V x w y : E} (hU : U = x) (hV : V = y) (ε : x ≅ w) (n : w ≅ y)
    {m : x ⟶ w} (hm : ε.hom = m) {r₀ : π.obj x ⟶ π.obj w} (h₀ : π.map m = r₀)
    {A B D G : H.CoGrothendieck} {p : A ⟶ B} {t : B ⟶ D} {c : D ⟶ G}
    (hr₀ : HEq r₀ (p ≫ t ≫ c)) (hA : π.obj x = A) (hG : π.obj w = G)
    {A₁ B₁ D₁ G₁ : H.CoGrothendieck} {p₁ : A₁ ⟶ B₁} {t₁ : B₁ ⟶ D₁} {c₁ : D₁ ⟶ G₁}
    {r : π.obj U ⟶ π.obj V} (hr : HEq r (p₁ ≫ t₁ ≫ c₁))
    (hA₁ : A = A₁) (hB : B = B₁) (hD : D = D₁) (hG₁ : π.obj y = G₁)
    (hp : HEq p p₁) (ht : HEq t t₁)
    (hc : ∀ n' : G ⟶ G₁, HEq n' (π.map n.hom) → HEq (c ≫ n') c₁) :
    ∃ e : U ≅ V, HEq e (ε ≪≫ n) ∧ π.map e.hom = r :=
  projectionGlue hU hV ε n hm h₀ hr₀ hA hG hr hA₁ hB hD hG₁ hp ht hc

/-- Naturality of a comparison at an isomorphism whose image is an identity. -/
theorem naturality_of_identity {C D E F : Type*} [Category* C] [Category* D] [Category* E]
    [Category* F] {q : C ⥤ D} {b : D ⥤ F} {v : C ⥤ E} {π : E ⥤ F} (a : q ⋙ b ≅ v ⋙ π)
    {w y : C} (k : w ≅ y) {z : D} (hw : q.obj w = z) (hy : q.obj y = z)
    (hk : HEq (q.map k.hom) (𝟙 z)) {D₁ G₁ : F} {c₁ : D₁ ⟶ G₁} (hD : (q ⋙ b).obj y = D₁)
    (hG : (v ⋙ π).obj y = G₁) (hc : HEq (a.hom.app y) c₁)
    (n : (v ⋙ π).obj w ⟶ G₁) (hn : HEq n (π.map (v.mapIso k).hom)) :
    HEq (a.hom.app w ≫ n) c₁ := by
  subst hD hG hy
  obtain rfl := eq_of_heq hc
  obtain rfl := eq_of_heq hn
  have h : HEq ((q ⋙ b).map k.hom ≫ a.hom.app y) (a.hom.app y) := by
    have hb : ∀ {i j : D} (r : i ⟶ j) (hi : i = j) {G : F} (l : b.obj j ⟶ G),
        HEq r (𝟙 j) → HEq (b.map r ≫ l) l := by
      intro i j r hi G l hr
      subst hi
      rw [eq_of_heq hr, b.map_id, Category.id_comp]
    exact hb _ hw _ hk
  exact (heq_of_eq (a.hom.naturality k.hom).symm).trans h

/-- `naturality_of_identity` with values in a total category, for its own composition. -/
theorem coGrothendieck_naturality_of_identity {C D E K : Type*} [Category* C] [Category* D]
    [Category* E] [Category* K] {H : Pseudofunctor (LocallyDiscrete Kᵒᵖ) Cat.{v, u}}
    {q : C ⥤ D} {b : D ⥤ H.CoGrothendieck} {v : C ⥤ E} {π : E ⥤ H.CoGrothendieck}
    (a : q ⋙ b ≅ v ⋙ π) {w y : C} (k : w ≅ y) {z : D} (hw : q.obj w = z) (hy : q.obj y = z)
    (hk : HEq (q.map k.hom) (𝟙 z)) {D₁ G₁ : H.CoGrothendieck} {c₁ : D₁ ⟶ G₁}
    (hD : (q ⋙ b).obj y = D₁) (hG : (v ⋙ π).obj y = G₁) (hc : HEq (a.hom.app y) c₁)
    {D₀ : H.CoGrothendieck} {c : D₀ ⟶ (v ⋙ π).obj w} (hD₀ : (q ⋙ b).obj w = D₀)
    (hc₀ : HEq (a.hom.app w) c)
    (n : (v ⋙ π).obj w ⟶ G₁) (hn : HEq n (π.map (v.mapIso k).hom)) :
    HEq (c ≫ n) c₁ := by
  subst hD₀
  obtain rfl := eq_of_heq hc₀
  exact naturality_of_identity a k hw hy hk hD hG hc n hn

end HodgeAtoms.Stack
