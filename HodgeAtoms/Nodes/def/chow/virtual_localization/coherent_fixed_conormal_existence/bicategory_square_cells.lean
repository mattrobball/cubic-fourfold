module

public import Mathlib.CategoryTheory.Bicategory.Basic
public import Mathlib.CategoryTheory.EqToHom

/-!
# Pasting square cells in a bicategory

Formal identities, valid in every bicategory, for the pasting of two square cells when the second
cell is given after composition with the last map.
-/

public section

open CategoryTheory
open scoped Bicategory

namespace HodgeAtoms

universe w v u

variable {B : Type u} [Bicategory.{w, v} B]

/-- The pasting of two square cells of a bicategory. -/
abbrev bicategoryPaste {F X F₁ X₁ F₂ X₂ : B} {i : F ⟶ X} {f : X₁ ⟶ X} {g : F₁ ⟶ F}
    {i₁ : F₁ ⟶ X₁} {f₁ : X₂ ⟶ X₁} {g₁ : F₂ ⟶ F₁} {i₂ : F₂ ⟶ X₂}
    (c : g ≫ i ≅ i₁ ≫ f) (c₁ : g₁ ≫ i₁ ≅ i₂ ≫ f₁) : (g₁ ≫ g) ≫ i ≅ i₂ ≫ f₁ ≫ f :=
  α_ g₁ g i ≪≫ Bicategory.whiskerLeftIso g₁ c ≪≫ (α_ g₁ i₁ f).symm ≪≫
    Bicategory.whiskerRightIso c₁ f ≪≫ α_ i₂ f₁ f

/-- The cell `(g₁ ≫ i₁) ≫ f ≅ (i₂ ≫ f₁) ≫ f` whose pasting with `c` is the given cell `t`. -/
abbrev bicategoryUnpaste {F X F₁ X₁ F₂ X₂ : B} {i : F ⟶ X} {f : X₁ ⟶ X} {g : F₁ ⟶ F}
    {i₁ : F₁ ⟶ X₁} {f₁ : X₂ ⟶ X₁} {g₁ : F₂ ⟶ F₁} {i₂ : F₂ ⟶ X₂}
    (c : g ≫ i ≅ i₁ ≫ f) (t : (g₁ ≫ g) ≫ i ≅ i₂ ≫ f₁ ≫ f) :
    (g₁ ≫ i₁) ≫ f ≅ (i₂ ≫ f₁) ≫ f :=
  α_ g₁ i₁ f ≪≫ Bicategory.whiskerLeftIso g₁ c.symm ≪≫ (α_ g₁ g i).symm ≪≫ t ≪≫
    (α_ i₂ f₁ f).symm

/-- If the second cell is, after composition with `f`, the unpasting of `t`, then the pasting is
`t`. -/
theorem bicategoryPaste_of_whiskerRight_eq {F X F₁ X₁ F₂ X₂ : B} {i : F ⟶ X} {f : X₁ ⟶ X}
    {g : F₁ ⟶ F} {i₁ : F₁ ⟶ X₁} {f₁ : X₂ ⟶ X₁} {g₁ : F₂ ⟶ F₁} {i₂ : F₂ ⟶ X₂}
    (c : g ≫ i ≅ i₁ ≫ f) (c₁ : g₁ ≫ i₁ ≅ i₂ ≫ f₁) (t : (g₁ ≫ g) ≫ i ≅ i₂ ≫ f₁ ≫ f)
    (h : Bicategory.whiskerRightIso c₁ f = bicategoryUnpaste c t) :
    bicategoryPaste c c₁ = t := by
  rw [bicategoryPaste, h]
  ext
  simp [bicategoryUnpaste]

/-- The comparison `(g₁ ≫ i₁) ≫ a ≅ (i₂ ≫ f₁) ≫ a` of a square with first projections. -/
abbrev bicategoryFstCell {F₁ X₁ F₂ X₂ Q K : B} {i₁ : F₁ ⟶ X₁} {f₁ : X₂ ⟶ X₁} {g₁ : F₂ ⟶ F₁}
    {i₂ : F₂ ⟶ X₂} {a : X₁ ⟶ K} {a' : F₁ ⟶ K} {t : X₂ ⟶ Q} {t' : F₂ ⟶ Q} {q : Q ⟶ K}
    (hj : i₁ ≫ a = a') (hg : g₁ ≫ a' = t' ≫ q) (eJ : i₂ ≫ t ≅ t') (hf : f₁ ≫ a ≅ t ≫ q) :
    (g₁ ≫ i₁) ≫ a ≅ (i₂ ≫ f₁) ≫ a :=
  α_ g₁ i₁ a ≪≫ Bicategory.whiskerLeftIso g₁ (eqToIso hj) ≪≫ eqToIso hg ≪≫
    Bicategory.whiskerRightIso eJ.symm q ≪≫ α_ i₂ t q ≪≫
    Bicategory.whiskerLeftIso i₂ hf.symm ≪≫ (α_ i₂ f₁ a).symm

/-- The cell of an outer square given by second projections `p ≫ i ≅ J ≫ s`, read through two
equalities of maps. -/
abbrev bicategorySndCell {P F X Q : B} {p p' : P ⟶ F} {i : F ⟶ X} {J : P ⟶ Q} {s s' : Q ⟶ X}
    (hp : p' = p) (e : p ≫ i ≅ J ≫ s) (hs : s' = s) : p' ≫ i ≅ J ≫ s' :=
  Bicategory.whiskerRightIso (eqToIso hp) i ≪≫ e ≪≫ Bicategory.whiskerLeftIso J (eqToIso hs.symm)

/-- Two cells read from the same cell `e` differ by the equalities of maps. -/
theorem bicategorySndCell_congr {P F X Q : B} {p p' p'' : P ⟶ F} {i : F ⟶ X} {J : P ⟶ Q}
    {s s' s'' : Q ⟶ X} (hp : p' = p) (e : p ≫ i ≅ J ≫ s) (hs : s' = s) (hp' : p'' = p)
    (hs' : s'' = s) :
    eqToIso (congrArg (fun k => k ≫ i) (hp'.trans hp.symm)) ≪≫ bicategorySndCell hp e hs ≪≫
      Bicategory.whiskerLeftIso J (eqToIso (hs.trans hs'.symm)) = bicategorySndCell hp' e hs' := by
  subst hp hs hp' hs'
  ext
  simp [bicategorySndCell]

/-- A cell read through an equality `h` on the left and a cell `η` on the right gives back the
original cell. -/
theorem eqToIso_trans_whisker_cancel {P F X Q : B} {p p' : P ⟶ F} {i : F ⟶ X} {J : P ⟶ Q}
    {s s' : Q ⟶ X} (h : p' = p) (c : p ≫ i ≅ J ≫ s) (η : s' ≅ s) :
    eqToIso (congrArg (fun k => k ≫ i) h.symm) ≪≫
      (Bicategory.whiskerRightIso (eqToIso h) i ≪≫ c ≪≫ Bicategory.whiskerLeftIso J η.symm) ≪≫
      Bicategory.whiskerLeftIso J η = c := by
  subst h
  ext
  simp

/-- The square over the base that defines an action-whiskered map:
`(t ≫ q₁) ≫ p ≅ (r ≫ act) ≫ x` when `q₁ ≫ p ≅ q₂ ≫ p`, `r ≫ a₁ = t ≫ q₂`,
`a₁ ≫ p ≅ a₂ ≫ x` and `act ≫ x = a₂ ≫ x`. -/
def bicategoryActionWhiskerCell {P Q K L X T : B}
    (t : P ⟶ Q) (q₁ q₂ : Q ⟶ K) (p : K ⟶ T) (cq : q₁ ≫ p ≅ q₂ ≫ p)
    (r : P ⟶ L) (a₁ : L ⟶ K) (hr : r ≫ a₁ = t ≫ q₂)
    (a₂ : L ⟶ X) (x : X ⟶ T) (ca : a₁ ≫ p ≅ a₂ ≫ x)
    (act : L ⟶ X) (hact : act ≫ x = a₂ ≫ x) :
    (t ≫ q₁) ≫ p ≅ (r ≫ act) ≫ x :=
  α_ t q₁ p ≪≫ Bicategory.whiskerLeftIso t cq ≪≫ (α_ t q₂ p).symm ≪≫
    Bicategory.whiskerRightIso (eqToIso hr.symm) p ≪≫ α_ r a₁ p ≪≫
    Bicategory.whiskerLeftIso r (ca ≪≫ eqToIso hact.symm) ≪≫ (α_ r act x).symm

/-- The square over the base that defines the map of products over a map `i` over the base. -/
def bicategoryProductMapCell {P Q F X T : B} (a : P ⟶ Q) (p : Q ⟶ T) (b : P ⟶ F) (y : F ⟶ T)
    (c : a ≫ p ≅ b ≫ y) (i : F ⟶ X) (x : X ⟶ T) (hi : i ≫ x = y) :
    a ≫ p ≅ (b ≫ i) ≫ x :=
  c ≪≫ Bicategory.whiskerLeftIso b (eqToIso hi.symm) ≪≫ (α_ b i x).symm

end HodgeAtoms
