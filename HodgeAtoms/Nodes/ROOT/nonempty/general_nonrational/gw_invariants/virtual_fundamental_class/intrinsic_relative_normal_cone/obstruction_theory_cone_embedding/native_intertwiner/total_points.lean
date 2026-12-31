module

public import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_map_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.native_intertwiner.paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.native_intertwiner.total_cells
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.native_intertwiner.total_pastes

public section

open CategoryTheory Bicategory Opposite
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (map)

namespace HodgeAtoms.Stack

/-- A naturality square may be read at an equal object. -/
theorem scalarTransport_unit {D F : Type*} [Category* D] [Category* F] (act : D ⥤ F) {w w' z : D}
    (hw : w' = w) {s : w' ⟶ z} {s₀ : w ⟶ z} (hs : HEq s s₀) {c : F} {x : c ⟶ act.obj w'}
    {y : c ⟶ act.obj w} (hxy : HEq x y) {c' : F} {t : c' ⟶ c} {g : c' ⟶ act.obj z}
    (hy : t ≫ y ≫ act.map s₀ = g) : g = (t ≫ x) ≫ act.map s := by
  subst hw
  obtain rfl := eq_of_heq hs
  obtain rfl := eq_of_heq hxy
  rw [Category.assoc, hy]

/-- A naturality square and a law ending at one object may both be read at an equal object. -/
theorem scalarTransport_zero {D F : Type*} [Category* D] [Category* F] (act : D ⥤ F) {w w' z : D}
    (hw : w' = w) {s : w' ⟶ z} {s₀ : w ⟶ z} (hs : HEq s s₀) {y y' c : F} (ζ₀ : act.obj w ⟶ y)
    {ζ' : act.obj z ⟶ y'} {k : y ⟶ y'} (hnat : act.map s₀ ≫ ζ' = ζ₀ ≫ k)
    {β : c ⟶ act.obj w'} {β₀ : c ⟶ act.obj w} (hβ : HEq β β₀) {g : c ⟶ y} (hg : g = β₀ ≫ ζ₀) :
    ∃ ζ : act.obj w' ⟶ y, g = β ≫ ζ ∧ act.map s ≫ ζ' = ζ ≫ k := by
  subst hw
  obtain rfl := eq_of_heq hs
  obtain rfl := eq_of_heq hβ
  exact ⟨ζ₀, hg, hnat⟩

universe vc uc w

variable {C : Type uc} [Category.{vc} C]
  {A A' E E' : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w, w + 1}}
  (α : A ⟶ E) (α' : A' ⟶ E') (F : E ⟶ E') (D : A ⟶ A') (κ : α ≫ F ≅ D ≫ α')
  {W : Type*} [Category* W] (pr : A'.CoGrothendieck ⥤ W) [pr.Faithful]
  {V : Type*} [Category* V] (b : V ⥤ E'.CoGrothendieck) [b.Faithful]
  {W' : Type*} [Category* W'] (pr' : A.CoGrothendieck ⥤ W')
  (u : E ⟶ A) (u' : E' ⟶ A')

/-- The unit law of an intertwiner on total categories, with canonical points given by two
sections of the action domains. -/
theorem totalPoint_unit (i : 𝟙 E ≅ u ≫ α) (i' : 𝟙 E' ≅ u' ≫ α')
    {x : A.CoGrothendieck} {y : A'.CoGrothendieck} {a₁ a₂ : E.CoGrothendieck} {v₁ v₂ v₃ : V}
    (t : b.obj v₁ ≅ (map F).obj a₁)
    (hw : (map D).obj ((map u).obj a₁) = (map u').obj ((map F).obj a₁))
    (s : (map D).obj ((map u).obj a₁) ⟶ (map u').obj (b.obj v₁)) (hs : HEq s ((map u').map t.inv))
    (hlaw : HEq ((map F).map ((coGrothendieckMapIso i).hom.app a₁) ≫
        (coGrothendieckMapIso κ).hom.app ((map u).obj a₁))
      ((coGrothendieckMapIso i').hom.app ((map F).obj a₁)))
    (c : pr.obj ((map D).obj x) ⟶ pr.obj y) (cu : pr'.obj x ⟶ pr'.obj ((map u).obj a₁))
    (cv : pr.obj y ⟶ pr.obj ((map u').obj (b.obj v₁)))
    (hsq : ∀ e : x ⟶ (map u).obj a₁, pr'.map e = cu →
      pr.map ((map D).map e) ≫ pr.map s = c ≫ cv)
    (r : a₁ ⟶ a₂) (j : a₂ ⟶ (map α).obj x)
    (n : v₁ ⟶ v₂) (m : v₂ ⟶ v₃) (o : v₁ ⟶ v₃) (w : b.obj v₃ ⟶ (map α').obj y) [Mono w]
    (τ : b.obj v₂ ⟶ (map F).obj a₂) (hτ : b.map n ≫ τ = t.hom ≫ (map F).map r)
    (hc : ∃ e : (map D).obj x ≅ y, pr.map e.hom = c ∧
      b.map m ≫ w = τ ≫ (map F).map j ≫ (coGrothendieckMapIso κ).hom.app x ≫
        (map α').map e.hom)
    (hu : ∃ e : x ≅ (map u).obj a₁, pr'.map e.hom = cu ∧
      r ≫ j ≫ (map α).map e.hom = (coGrothendieckMapIso i).hom.app a₁)
    (hv : ∃ e : y ≅ (map u').obj (b.obj v₁), pr.map e.hom = cv ∧
      b.map o ≫ w ≫ (map α').map e.hom = (coGrothendieckMapIso i').hom.app (b.obj v₁)) :
    n ≫ m = o := by
  have hnat : t.inv ≫ (coGrothendieckMapIso i').hom.app (b.obj v₁) =
      ((map F).map ((coGrothendieckMapIso i).hom.app a₁) ≫
        (coGrothendieckMapIso κ).hom.app ((map u).obj a₁)) ≫ (map α').map s := by
    have h := coGrothendieckMapIso_naturality_id u' α' i' t.inv
    have h' := scalarTransport_unit (map α') hw hs hlaw (t := 𝟙 ((map F).obj a₁))
      (g := t.inv ≫ (coGrothendieckMapIso i').hom.app (b.obj v₁))
      ((Category.id_comp _).trans h.symm)
    exact h'.trans (congrArg (· ≫ (map α').map s) (Category.id_comp _))
  exact totalPaste_unit α α' F D κ pr b pr' c cu cv s hsq r j n m o w t τ hτ
    ((coGrothendieckMapIso i).hom.app a₁) ((coGrothendieckMapIso i').hom.app (b.obj v₁)) _ rfl
    hnat hc hu hv

/-- The zero law of an intertwiner on total categories, with canonical points given by two
sections of the action domains. -/
theorem totalPoint_zero {X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w, w + 1}}
    (o : X ⟶ E) (o' : X ⟶ E') (κ₀ : o ≫ F ≅ o') (p : E ⟶ X) (p' : E' ⟶ X)
    (i : u ≫ α ≅ p ≫ o) (i' : u' ≫ α' ≅ p' ≫ o') (hp : map F ⋙ map p' = map p)
    {x : A.CoGrothendieck} {y : A'.CoGrothendieck} {a₀ a₁ a₂ : E.CoGrothendieck}
    {v₀ v₁ v₂ v₃ v₄ v₅ : V} {x₄ x₅ : X.CoGrothendieck}
    (t : b.obj v₀ ≅ (map F).obj a₀)
    (hw : (map D).obj ((map u).obj a₀) = (map u').obj ((map F).obj a₀))
    (s : (map D).obj ((map u).obj a₀) ⟶ (map u').obj (b.obj v₀)) (hs : HEq s ((map u').map t.inv))
    (hlaw : ∃ β₀ : (map F).obj ((map α).obj ((map u).obj a₀)) ⟶
        (map α').obj ((map u').obj ((map F).obj a₀)),
      HEq ((coGrothendieckMapIso κ).hom.app ((map u).obj a₀)) β₀ ∧
      HEq ((map F).map ((coGrothendieckMapIso i).hom.app a₀) ≫
          (coGrothendieckMapIso κ₀).hom.app ((map p).obj a₀))
        (β₀ ≫ (coGrothendieckMapIso i').hom.app ((map F).obj a₀)))
    (c : pr.obj ((map D).obj x) ⟶ pr.obj y) (cu : pr'.obj x ⟶ pr'.obj ((map u).obj a₀))
    (cv : pr.obj y ⟶ pr.obj ((map u').obj (b.obj v₀)))
    (hsq : ∀ e : x ⟶ (map u).obj a₀, pr'.map e = cu →
      pr.map ((map D).map e) ≫ pr.map s = c ≫ cv)
    (n : v₁ ⟶ v₂) (l : v₂ ⟶ v₅) (m : v₁ ⟶ v₃) (q₀ : v₃ ⟶ v₄) (q₁ : v₄ ⟶ v₅)
    (c₅ : b.obj v₅ ⟶ (map o').obj x₅) [Mono c₅] (c₄ : b.obj v₄ ⟶ (map o').obj x₄)
    (θ : x₄ ⟶ x₅) (hx : b.map q₁ ≫ c₅ = c₄ ≫ (map o').map θ)
    (ρ : x₄ ⟶ (map p').obj (b.obj v₀)) (π : x₅ ≅ (map p).obj a₀)
    (hθ : θ = ρ ≫ (map p').map t.hom ≫ (eqToIso hp).hom.app a₀ ≫ π.inv)
    (w : b.obj v₃ ⟶ (map α').obj y)
    (j : a₁ ⟶ (map α).obj x) (ν : a₁ ⟶ a₂) (c₀ : a₂ ⟶ (map o).obj x₅)
    (τ₁ : b.obj v₁ ⟶ (map F).obj a₁) (τ₂ : b.obj v₂ ⟶ (map F).obj a₂)
    (hτ : b.map n ≫ τ₂ = τ₁ ≫ (map F).map ν)
    (hl : b.map l ≫ c₅ = τ₂ ≫ (map F).map c₀ ≫ (coGrothendieckMapIso κ₀).hom.app x₅)
    (hc : ∃ e : (map D).obj x ≅ y, pr.map e.hom = c ∧
      b.map m ≫ w = τ₁ ≫ (map F).map j ≫ (coGrothendieckMapIso κ).hom.app x ≫
        (map α').map e.hom)
    (hu : ∃ e : x ≅ (map u).obj a₀, pr'.map e.hom = cu ∧
      j ≫ (map α).map e.hom ≫ (coGrothendieckMapIso i).hom.app a₀ =
        ν ≫ c₀ ≫ (map o).map π.hom)
    (hv : ∃ e : y ≅ (map u').obj (b.obj v₀), pr.map e.hom = cv ∧
      w ≫ (map α').map e.hom ≫ (coGrothendieckMapIso i').hom.app (b.obj v₀) =
        b.map q₀ ≫ c₄ ≫ (map o').map ρ) :
    n ≫ l = m ≫ q₀ ≫ q₁ := by
  obtain ⟨β₀, hβ, hg₀⟩ := hlaw
  have hg : (map F).map ((coGrothendieckMapIso i).hom.app a₀) ≫
      (coGrothendieckMapIso κ₀).hom.app ((map p).obj a₀) ≫
        (map o').map ((eqToIso hp).inv.app a₀) =
      β₀ ≫ (coGrothendieckMapIso i').hom.app ((map F).obj a₀) :=
    (Category.assoc _ _ _).symm.trans
      (eq_of_heq ((comp_map_eqToIso_inv (map o') hp a₀ _).trans hg₀))
  obtain ⟨ζF, hlaw', hnat⟩ := scalarTransport_zero (map α') hw hs
    ((coGrothendieckMapIso i').hom.app ((map F).obj a₀))
    (coGrothendieckMapIso_naturality_comp u' α' p' o' i' t.inv) hβ hg
  have ht : (map p').map t.inv ≫ (map p').map t.hom = 𝟙 _ := by
    rw [← Functor.map_comp, t.inv_hom_id, Functor.map_id]
  have hπ : (π.hom ≫ (eqToIso hp).inv.app a₀) ≫ (eqToIso hp).hom.app a₀ ≫ π.inv = 𝟙 x₅ := by
    rw [Category.assoc, Iso.inv_hom_id_app_assoc, π.hom_inv_id]
  exact totalPaste_zero α α' F D κ pr b pr' o o' κ₀ c cu cv s hsq n l m q₀ q₁ c₅ c₄ θ hx
    ρ ((map p').map t.hom) ((eqToIso hp).hom.app a₀ ≫ π.inv) hθ ((map p').map t.inv) ht
    π.hom ((eqToIso hp).inv.app a₀) hπ w j ν c₀ τ₁ τ₂ hτ hl
    ((coGrothendieckMapIso i).hom.app a₀) ((coGrothendieckMapIso i').hom.app (b.obj v₀)) ζF
    hlaw' hnat hc hu hv

end HodgeAtoms.Stack
