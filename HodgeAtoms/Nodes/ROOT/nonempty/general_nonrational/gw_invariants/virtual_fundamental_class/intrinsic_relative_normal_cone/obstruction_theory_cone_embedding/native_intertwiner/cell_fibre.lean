module

public import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_map_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_action_map_inclusion

public section

open CategoryTheory Bicategory Opposite
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (map ι)

namespace HodgeAtoms.Stack

/-- An arrow which agrees with another up to equalities of its ends is the composite of an
identity, an equality arrow, the other arrow and an equality arrow. -/
theorem eq_conj_of_heq {F F' : Type*} [Category* F] [Category* F'] (G : F' ⥤ F) {a₀ c d : F}
    {x y : F'} (ha : a₀ = G.obj y) (hx : x = y) (hc : c = d) {s : a₀ ⟶ G.obj y}
    (hs : HEq s (𝟙 (G.obj y))) {f : G.obj x ⟶ c} {g : a₀ ⟶ d} (hg : HEq g f) :
    g = s ≫ G.map (eqToIso hx).inv ≫ f ≫ eqToHom hc := by
  subst ha hx hc
  obtain rfl := eq_of_heq hs
  obtain rfl := eq_of_heq hg
  simp

universe vc uc w

variable {C : Type uc} [Category.{vc} C]
  {A B B' E : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w, w + 1}}
  (α : A ⟶ B) (β : B ⟶ E) (α' : A ⟶ B') (β' : B' ⟶ E) (i : α ≫ β ≅ α' ≫ β')

/-- A square of a comparison in one fibre gives the corresponding square on total categories, at
any objects equal to the inclusions of the objects of the fibre. -/
theorem cellFamily_fibre
    {κ : ∀ y : A.CoGrothendieck, (map β).obj ((map α).obj y) ⟶ (map β').obj ((map α').obj y)}
    (hκ : ∀ y, HEq (κ y) ((coGrothendieckMapIso i).hom.app y))
    {b : C} {a₁ a₂ : A.obj ⟨op b⟩} {z : B'.obj ⟨op b⟩}
    {p : (α.app ⟨op b⟩).toFunctor.obj a₁ ⟶ (α.app ⟨op b⟩).toFunctor.obj a₂}
    {q : (β'.app ⟨op b⟩).toFunctor.obj ((α'.app ⟨op b⟩).toFunctor.obj a₁) ⟶
      (β'.app ⟨op b⟩).toFunctor.obj z}
    {k : (α'.app ⟨op b⟩).toFunctor.obj a₂ ⟶ z}
    (h : (i.hom.as.app ⟨op b⟩).toNatTrans.app a₁ ≫ q =
      (β.app ⟨op b⟩).toFunctor.map p ≫ (i.hom.as.app ⟨op b⟩).toNatTrans.app a₂ ≫
        (β'.app ⟨op b⟩).toFunctor.map k)
    {m₁ m₂ : A.CoGrothendieck} {n₁ n₂ : B'.CoGrothendieck}
    (e₁ : m₁ = (ι A b).obj a₁) (e₂ : m₂ = (ι A b).obj a₂)
    (f₁ : n₁ = (map α').obj ((ι A b).obj a₁)) (f₂ : n₂ = (ι B' b).obj z)
    {v : (map α').obj m₁ ⟶ n₁} (hv : HEq v (𝟙 ((map α').obj ((ι A b).obj a₁))))
    {gp : (map α).obj m₁ ⟶ (map α).obj m₂} (hp : HEq gp ((ι B b).map p))
    {gq : (map β').obj n₁ ⟶ (map β').obj n₂} (hq : HEq gq ((ι E b).map q))
    {w : (map α').obj m₂ ⟶ n₂} (hw : HEq w ((ι B' b).map k)) :
    κ m₁ ≫ (map β').map v ≫ gq = (map β).map gp ≫ κ m₂ ≫ (map β').map w := by
  subst e₁ e₂ f₁ f₂
  have k₁ : κ ((ι A b).obj a₁) = (ι E b).map ((i.hom.as.app ⟨op b⟩).toNatTrans.app a₁) :=
    (eq_of_heq (hκ _)).trans (coGrothendieckMapIso_hom_app i _)
  have k₂ : κ ((ι A b).obj a₂) = (ι E b).map ((i.hom.as.app ⟨op b⟩).toNatTrans.app a₂) :=
    (eq_of_heq (hκ _)).trans (coGrothendieckMapIso_hom_app i _)
  have l₁ : (map β).map gp = (ι E b).map ((β.app ⟨op b⟩).toFunctor.map p) :=
    (congrArg (map β).map (eq_of_heq hp)).trans (coGrothendieck_map_ι_map β b p)
  have l₂ : (map β').map w = (ι E b).map ((β'.app ⟨op b⟩).toFunctor.map k) :=
    (congrArg (map β').map (eq_of_heq hw)).trans (coGrothendieck_map_ι_map β' b k)
  have l₃ : (map β').map v ≫ gq = (ι E b).map q :=
    (congrArg (fun r => (map β').map r ≫ gq) (eq_of_heq hv)).trans
      ((congrArg (· ≫ gq) ((map β').map_id _)).trans
        ((Category.id_comp gq).trans (eq_of_heq hq)))
  have h' := congrArg (ι E b).map h
  have l : κ ((ι A b).obj a₁) ≫ (map β').map v ≫ gq =
      (ι E b).map ((i.hom.as.app ⟨op b⟩).toNatTrans.app a₁ ≫ q) :=
    (congrArg₂ (· ≫ ·) k₁ l₃).trans ((ι E b).map_comp _ _).symm
  have r₂ : κ ((ι A b).obj a₂) ≫ (map β').map w =
      (ι E b).map ((i.hom.as.app ⟨op b⟩).toNatTrans.app a₂ ≫
        (β'.app ⟨op b⟩).toFunctor.map k) :=
    (congrArg₂ (· ≫ ·) k₂ l₂).trans ((ι E b).map_comp _ _).symm
  have r : (map β).map gp ≫ κ ((ι A b).obj a₂) ≫ (map β').map w =
      (ι E b).map ((β.app ⟨op b⟩).toFunctor.map p ≫
        (i.hom.as.app ⟨op b⟩).toNatTrans.app a₂ ≫ (β'.app ⟨op b⟩).toFunctor.map k) :=
    (congrArg₂ (· ≫ ·) l₁ r₂).trans ((ι E b).map_comp _ _).symm
  exact l.trans (h'.trans r.symm)

/-- The square of `cellFamily_fibre` when the arrows of the fibre have ends that are only equal to
the values of the morphisms. Every comparison of ends is a separate hypothesis. -/
theorem cellFamily_fibre_of_ends
    {κ : ∀ y : A.CoGrothendieck, (map β).obj ((map α).obj y) ⟶ (map β').obj ((map α').obj y)}
    (hκ : ∀ y, HEq (κ y) ((coGrothendieckMapIso i).hom.app y))
    {b : C} (a₁ a₂ : A.obj ⟨op b⟩) {z u : B'.obj ⟨op b⟩} {s₁ s₂ : B.obj ⟨op b⟩}
    {t₁ t₂ d₁ d₂ d₃ d₄ d₅ : E.obj ⟨op b⟩}
    {c₁ : d₁ ⟶ d₂} {q' : d₂ ⟶ d₅} {p' : d₁ ⟶ d₃} {c₂ : d₃ ⟶ d₄} {r' : d₄ ⟶ d₅}
    (h : c₁ ≫ q' = p' ≫ c₂ ≫ r') (p : s₁ ⟶ s₂) (q : t₁ ⟶ t₂) (k : u ⟶ z)
    (hs₁ : s₁ = (α.app ⟨op b⟩).toFunctor.obj a₁) (hs₂ : s₂ = (α.app ⟨op b⟩).toFunctor.obj a₂)
    (hu : u = (α'.app ⟨op b⟩).toFunctor.obj a₂)
    (ht₁ : t₁ = (β'.app ⟨op b⟩).toFunctor.obj ((α'.app ⟨op b⟩).toFunctor.obj a₁))
    (ht₂ : t₂ = (β'.app ⟨op b⟩).toFunctor.obj z)
    (hd₁ : d₁ = ((α ≫ β).app ⟨op b⟩).toFunctor.obj a₁)
    (hd₂ : d₂ = ((α' ≫ β').app ⟨op b⟩).toFunctor.obj a₁)
    (hd₃ : d₃ = ((α ≫ β).app ⟨op b⟩).toFunctor.obj a₂)
    (hd₄ : d₄ = ((α' ≫ β').app ⟨op b⟩).toFunctor.obj a₂)
    (hd₅ : d₅ = t₂)
    (hc₁ : HEq c₁ ((i.hom.as.app ⟨op b⟩).toNatTrans.app a₁))
    (hc₂ : HEq c₂ ((i.hom.as.app ⟨op b⟩).toNatTrans.app a₂))
    (hp' : HEq p' ((β.app ⟨op b⟩).toFunctor.map p)) (hq' : HEq q' q)
    (hr' : HEq r' ((β'.app ⟨op b⟩).toFunctor.map k))
    {m₁ m₂ : A.CoGrothendieck} {n₁ n₂ : B'.CoGrothendieck}
    (e₁ : m₁ = (ι A b).obj a₁) (e₂ : m₂ = (ι A b).obj a₂)
    (f₁ : n₁ = (map α').obj ((ι A b).obj a₁)) (f₂ : n₂ = (ι B' b).obj z)
    {v : (map α').obj m₁ ⟶ n₁} (hv : HEq v (𝟙 ((map α').obj ((ι A b).obj a₁))))
    {gp : (map α).obj m₁ ⟶ (map α).obj m₂} (hgp : HEq gp ((ι B b).map p))
    {gq : (map β').obj n₁ ⟶ (map β').obj n₂} (hgq : HEq gq ((ι E b).map q))
    {w : (map α').obj m₂ ⟶ n₂} (hw : HEq w ((ι B' b).map k)) :
    κ m₁ ≫ (map β').map v ≫ gq = (map β).map gp ≫ κ m₂ ≫ (map β').map w := by
  subst hs₁ hs₂ hu ht₁ hd₅ hd₁ hd₂ hd₃ hd₄ ht₂
  obtain rfl := eq_of_heq hc₁
  obtain rfl := eq_of_heq hc₂
  obtain rfl := eq_of_heq hp'
  obtain rfl := eq_of_heq hq'
  obtain rfl := eq_of_heq hr'
  exact cellFamily_fibre α β α' β' i hκ h e₁ e₂ f₁ f₂ hv hgp hgq hw

end HodgeAtoms.Stack
