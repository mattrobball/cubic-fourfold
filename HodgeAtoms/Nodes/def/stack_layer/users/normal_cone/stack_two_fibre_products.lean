module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProduct_universal
import Mathlib.CategoryTheory.Category.Quiv

/-!
# Projections and universal property of the 2-fibre product of pseudofunctors

For pseudofunctors `F G H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat` on any category `C` and strong
transformations `f : F ⟶ G`, `g : H ⟶ G`, the projections `F ×_G H ⟶ F` and `F ×_G H ⟶ H` of
the 2-fibre product `TauCeti.Stack.twoFiberProduct f g` (fibres: Mathlib's categorical pullbacks), the
invertible modification `π_F ≫ f ≅ π_H ≫ g`, the 2-universal property, and rebracketing and
exchange of iterated 2-fibre products.
-/

@[expose] public noncomputable section

open CategoryTheory Bicategory Limits Opposite

universe v w v₁ u₁

namespace HodgeAtoms.Stack

open scoped Pseudofunctor.StrongTrans
open CategoricalPullback

section

variable {C : Type u₁} [Category.{v₁} C] {F G H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, max v w}}
  (f : F ⟶ G) (g : H ⟶ G)



/-- Iterated 2-fibre products and their coherence. The rebracketing equivalence
`(F ×_G H) ×_G E ≃ F ×_G (H ×_G E)` comes with invertible modifications identifying its
composites with the projections to `F`, `H`, `E` with the corresponding projections of
`(F ×_G H) ×_G E`, compatible with the comparison modifications to `G`; any other 1-morphism
with such compatible data is related to it by a unique compatible invertible modification
(so all rebracketing composites agree, which is their identity/composition coherence).
Likewise the exchange equivalence `F ×_G H ≃ H ×_G F`, swapping the projections and
inverting the comparison. -/
@[blueprint "def.stack_layer.users.normal_cone.stack_two_fibre_products.iterated_rebracketing_and_exchange"]
theorem twoFibreProduct_rebracket {E : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, max v w}} (k : E ⟶ G) :
    (∃ (e : Bicategory.Equivalence (TauCeti.Stack.twoFiberProduct (TauCeti.Stack.twoFiberProduct.fst f g ≫ f) k)
        (TauCeti.Stack.twoFiberProduct f (TauCeti.Stack.twoFiberProduct.fst g k ≫ g)))
      (eF : e.hom ≫ (TauCeti.Stack.twoFiberProduct.fst f (TauCeti.Stack.twoFiberProduct.fst g k ≫ g)) ≅ (TauCeti.Stack.twoFiberProduct.fst (TauCeti.Stack.twoFiberProduct.fst f g ≫ f) k) ≫ (TauCeti.Stack.twoFiberProduct.fst f g))
      (eH : e.hom ≫ (TauCeti.Stack.twoFiberProduct.snd f (TauCeti.Stack.twoFiberProduct.fst g k ≫ g)) ≫ (TauCeti.Stack.twoFiberProduct.fst g k) ≅ (TauCeti.Stack.twoFiberProduct.fst (TauCeti.Stack.twoFiberProduct.fst f g ≫ f) k) ≫ (TauCeti.Stack.twoFiberProduct.snd f g))
      (eE : e.hom ≫ (TauCeti.Stack.twoFiberProduct.snd f (TauCeti.Stack.twoFiberProduct.fst g k ≫ g)) ≫ (TauCeti.Stack.twoFiberProduct.snd g k) ≅ (TauCeti.Stack.twoFiberProduct.snd (TauCeti.Stack.twoFiberProduct.fst f g ≫ f) k)),
      ((α_ e.hom (TauCeti.Stack.twoFiberProduct.fst f (TauCeti.Stack.twoFiberProduct.fst g k ≫ g)) f).hom ≫ e.hom ◁ (twoFibreProductComm.{v, w} f (TauCeti.Stack.twoFiberProduct.fst g k ≫ g)).hom ≫ e.hom ◁ (α_ (TauCeti.Stack.twoFiberProduct.snd f (TauCeti.Stack.twoFiberProduct.fst g k ≫ g)) (TauCeti.Stack.twoFiberProduct.fst g k) g).inv ≫
          (α_ e.hom ((TauCeti.Stack.twoFiberProduct.snd f (TauCeti.Stack.twoFiberProduct.fst g k ≫ g)) ≫ (TauCeti.Stack.twoFiberProduct.fst g k)) g).inv ≫ eH.hom ▷ g =
        eF.hom ▷ f ≫ (α_ (TauCeti.Stack.twoFiberProduct.fst (TauCeti.Stack.twoFiberProduct.fst f g ≫ f) k) (TauCeti.Stack.twoFiberProduct.fst f g) f).hom ≫ (TauCeti.Stack.twoFiberProduct.fst (TauCeti.Stack.twoFiberProduct.fst f g ≫ f) k) ◁ (twoFibreProductComm.{v, w} f g).hom ≫ (α_ (TauCeti.Stack.twoFiberProduct.fst (TauCeti.Stack.twoFiberProduct.fst f g ≫ f) k) (TauCeti.Stack.twoFiberProduct.snd f g) g).inv) ∧
      ((α_ e.hom ((TauCeti.Stack.twoFiberProduct.snd f (TauCeti.Stack.twoFiberProduct.fst g k ≫ g)) ≫ (TauCeti.Stack.twoFiberProduct.fst g k)) g).hom ≫ e.hom ◁ (α_ (TauCeti.Stack.twoFiberProduct.snd f (TauCeti.Stack.twoFiberProduct.fst g k ≫ g)) (TauCeti.Stack.twoFiberProduct.fst g k) g).hom ≫
          e.hom ◁ (TauCeti.Stack.twoFiberProduct.snd f (TauCeti.Stack.twoFiberProduct.fst g k ≫ g)) ◁ (twoFibreProductComm.{v, w} g k).hom ≫ e.hom ◁ (α_ (TauCeti.Stack.twoFiberProduct.snd f (TauCeti.Stack.twoFiberProduct.fst g k ≫ g)) (TauCeti.Stack.twoFiberProduct.snd g k) k).inv ≫
          (α_ e.hom ((TauCeti.Stack.twoFiberProduct.snd f (TauCeti.Stack.twoFiberProduct.fst g k ≫ g)) ≫ (TauCeti.Stack.twoFiberProduct.snd g k)) k).inv ≫ eE.hom ▷ k =
        eH.hom ▷ g ≫ (α_ (TauCeti.Stack.twoFiberProduct.fst (TauCeti.Stack.twoFiberProduct.fst f g ≫ f) k) (TauCeti.Stack.twoFiberProduct.snd f g) g).hom ≫ (TauCeti.Stack.twoFiberProduct.fst (TauCeti.Stack.twoFiberProduct.fst f g ≫ f) k) ◁ (twoFibreProductComm.{v, w} f g).inv ≫ (twoFibreProductComm.{v, w} (TauCeti.Stack.twoFiberProduct.fst f g ≫ f) k).hom) ∧
      ∀ (φ : TauCeti.Stack.twoFiberProduct (TauCeti.Stack.twoFiberProduct.fst f g ≫ f) k ⟶
          TauCeti.Stack.twoFiberProduct f (TauCeti.Stack.twoFiberProduct.fst g k ≫ g))
        (eF' : φ ≫ (TauCeti.Stack.twoFiberProduct.fst f (TauCeti.Stack.twoFiberProduct.fst g k ≫ g)) ≅ (TauCeti.Stack.twoFiberProduct.fst (TauCeti.Stack.twoFiberProduct.fst f g ≫ f) k) ≫ (TauCeti.Stack.twoFiberProduct.fst f g))
        (eH' : φ ≫ (TauCeti.Stack.twoFiberProduct.snd f (TauCeti.Stack.twoFiberProduct.fst g k ≫ g)) ≫ (TauCeti.Stack.twoFiberProduct.fst g k) ≅ (TauCeti.Stack.twoFiberProduct.fst (TauCeti.Stack.twoFiberProduct.fst f g ≫ f) k) ≫ (TauCeti.Stack.twoFiberProduct.snd f g))
        (eE' : φ ≫ (TauCeti.Stack.twoFiberProduct.snd f (TauCeti.Stack.twoFiberProduct.fst g k ≫ g)) ≫ (TauCeti.Stack.twoFiberProduct.snd g k) ≅ (TauCeti.Stack.twoFiberProduct.snd (TauCeti.Stack.twoFiberProduct.fst f g ≫ f) k)),
        ((α_ φ (TauCeti.Stack.twoFiberProduct.fst f (TauCeti.Stack.twoFiberProduct.fst g k ≫ g)) f).hom ≫ φ ◁ (twoFibreProductComm.{v, w} f (TauCeti.Stack.twoFiberProduct.fst g k ≫ g)).hom ≫ φ ◁ (α_ (TauCeti.Stack.twoFiberProduct.snd f (TauCeti.Stack.twoFiberProduct.fst g k ≫ g)) (TauCeti.Stack.twoFiberProduct.fst g k) g).inv ≫
          (α_ φ ((TauCeti.Stack.twoFiberProduct.snd f (TauCeti.Stack.twoFiberProduct.fst g k ≫ g)) ≫ (TauCeti.Stack.twoFiberProduct.fst g k)) g).inv ≫ eH'.hom ▷ g =
        eF'.hom ▷ f ≫ (α_ (TauCeti.Stack.twoFiberProduct.fst (TauCeti.Stack.twoFiberProduct.fst f g ≫ f) k) (TauCeti.Stack.twoFiberProduct.fst f g) f).hom ≫ (TauCeti.Stack.twoFiberProduct.fst (TauCeti.Stack.twoFiberProduct.fst f g ≫ f) k) ◁ (twoFibreProductComm.{v, w} f g).hom ≫ (α_ (TauCeti.Stack.twoFiberProduct.fst (TauCeti.Stack.twoFiberProduct.fst f g ≫ f) k) (TauCeti.Stack.twoFiberProduct.snd f g) g).inv) ∧
        ((α_ φ ((TauCeti.Stack.twoFiberProduct.snd f (TauCeti.Stack.twoFiberProduct.fst g k ≫ g)) ≫ (TauCeti.Stack.twoFiberProduct.fst g k)) g).hom ≫ φ ◁ (α_ (TauCeti.Stack.twoFiberProduct.snd f (TauCeti.Stack.twoFiberProduct.fst g k ≫ g)) (TauCeti.Stack.twoFiberProduct.fst g k) g).hom ≫
          φ ◁ (TauCeti.Stack.twoFiberProduct.snd f (TauCeti.Stack.twoFiberProduct.fst g k ≫ g)) ◁ (twoFibreProductComm.{v, w} g k).hom ≫ φ ◁ (α_ (TauCeti.Stack.twoFiberProduct.snd f (TauCeti.Stack.twoFiberProduct.fst g k ≫ g)) (TauCeti.Stack.twoFiberProduct.snd g k) k).inv ≫
          (α_ φ ((TauCeti.Stack.twoFiberProduct.snd f (TauCeti.Stack.twoFiberProduct.fst g k ≫ g)) ≫ (TauCeti.Stack.twoFiberProduct.snd g k)) k).inv ≫ eE'.hom ▷ k =
        eH'.hom ▷ g ≫ (α_ (TauCeti.Stack.twoFiberProduct.fst (TauCeti.Stack.twoFiberProduct.fst f g ≫ f) k) (TauCeti.Stack.twoFiberProduct.snd f g) g).hom ≫ (TauCeti.Stack.twoFiberProduct.fst (TauCeti.Stack.twoFiberProduct.fst f g ≫ f) k) ◁ (twoFibreProductComm.{v, w} f g).inv ≫ (twoFibreProductComm.{v, w} (TauCeti.Stack.twoFiberProduct.fst f g ≫ f) k).hom) →
        ∃! ν : e.hom ≅ φ, ν.hom ▷ (TauCeti.Stack.twoFiberProduct.fst f (TauCeti.Stack.twoFiberProduct.fst g k ≫ g)) ≫ eF'.hom = eF.hom ∧
          ν.hom ▷ ((TauCeti.Stack.twoFiberProduct.snd f (TauCeti.Stack.twoFiberProduct.fst g k ≫ g)) ≫ (TauCeti.Stack.twoFiberProduct.fst g k)) ≫ eH'.hom = eH.hom ∧
          ν.hom ▷ ((TauCeti.Stack.twoFiberProduct.snd f (TauCeti.Stack.twoFiberProduct.fst g k ≫ g)) ≫ (TauCeti.Stack.twoFiberProduct.snd g k)) ≫ eE'.hom = eE.hom) ∧
    (∃ (s : Bicategory.Equivalence (TauCeti.Stack.twoFiberProduct f g) (TauCeti.Stack.twoFiberProduct g f))
      (eH : s.hom ≫ (TauCeti.Stack.twoFiberProduct.fst g f) ≅ (TauCeti.Stack.twoFiberProduct.snd f g)) (eF : s.hom ≫ (TauCeti.Stack.twoFiberProduct.snd g f) ≅ (TauCeti.Stack.twoFiberProduct.fst f g)),
      ((α_ s.hom (TauCeti.Stack.twoFiberProduct.fst g f) g).hom ≫ s.hom ◁ (twoFibreProductComm.{v, w} g f).hom ≫ (α_ s.hom (TauCeti.Stack.twoFiberProduct.snd g f) f).inv ≫ eF.hom ▷ f =
        eH.hom ▷ g ≫ (twoFibreProductComm.{v, w} f g).inv) ∧
      ∀ (φ : TauCeti.Stack.twoFiberProduct f g ⟶ TauCeti.Stack.twoFiberProduct g f) (eH' : φ ≫ (TauCeti.Stack.twoFiberProduct.fst g f) ≅ (TauCeti.Stack.twoFiberProduct.snd f g))
        (eF' : φ ≫ (TauCeti.Stack.twoFiberProduct.snd g f) ≅ (TauCeti.Stack.twoFiberProduct.fst f g)),
        ((α_ φ (TauCeti.Stack.twoFiberProduct.fst g f) g).hom ≫ φ ◁ (twoFibreProductComm.{v, w} g f).hom ≫ (α_ φ (TauCeti.Stack.twoFiberProduct.snd g f) f).inv ≫ eF'.hom ▷ f =
        eH'.hom ▷ g ≫ (twoFibreProductComm.{v, w} f g).inv) →
        ∃! ν : s.hom ≅ φ, ν.hom ▷ (TauCeti.Stack.twoFiberProduct.fst g f) ≫ eH'.hom = eH.hom ∧
          ν.hom ▷ (TauCeti.Stack.twoFiberProduct.snd g f) ≫ eF'.hom = eF.hom) := by
  -- Pure category helpers for square pasting, inversion, and comparison
  have paste_sq : ∀ {D : Type (max v w)} [Category.{v} D] {x₀ x₁ x₂ y₀ y₁ y₂ : D}
      {a₁ : x₀ ⟶ x₁} {a₂ : x₁ ⟶ x₂} {b₁ : y₀ ⟶ y₁} {b₂ : y₁ ⟶ y₂}
      {u₀ : x₀ ⟶ y₀} {u₁ : x₁ ⟶ y₁} {u₂ : x₂ ⟶ y₂},
      a₁ ≫ u₁ = u₀ ≫ b₁ → a₂ ≫ u₂ = u₁ ≫ b₂ → (a₁ ≫ a₂) ≫ u₂ = u₀ ≫ (b₁ ≫ b₂) := by
    intro D _ _ _ _ _ _ _ _ _ _ _ _ _ _ h₁ h₂
    rw [Category.assoc, h₂, ← Category.assoc, h₁, Category.assoc]
  have map_paste_sq : ∀ {A₁ A₂ D : Type (max v w)} [Category.{v} A₁] [Category.{v} A₂]
      [Category.{v} D] (F₁ : A₁ ⥤ D) (F₂ : A₂ ⥤ D)
      {x₀ x₁ x₂ : A₁} {y₀ y₁ y₂ : A₂}
      {a₁ : x₀ ⟶ x₁} {a₂ : x₁ ⟶ x₂} {b₁ : y₀ ⟶ y₁} {b₂ : y₁ ⟶ y₂}
      {u₀ : F₁.obj x₀ ⟶ F₂.obj y₀} {u₁ : F₁.obj x₁ ⟶ F₂.obj y₁} {u₂ : F₁.obj x₂ ⟶ F₂.obj y₂},
      F₁.map a₁ ≫ u₁ = u₀ ≫ F₂.map b₁ → F₁.map a₂ ≫ u₂ = u₁ ≫ F₂.map b₂ →
      F₁.map (a₁ ≫ a₂) ≫ u₂ = u₀ ≫ F₂.map (b₁ ≫ b₂) := by
    intro _ _ _ _ _ _ F₁ F₂ _ _ _ _ _ _ _ _ _ _ _ _ _ h₁ h₂
    rw [F₁.map_comp, F₂.map_comp, Category.assoc, h₂, ← Category.assoc, h₁, Category.assoc]
  have inv_sq : ∀ {D : Type (max v w)} [Category.{v} D] {w₁ x₁ y₁ z₁ : D}
      {a : w₁ ⟶ x₁} {a' : x₁ ⟶ w₁} {b : x₁ ⟶ z₁} {c : w₁ ⟶ y₁} {d : y₁ ⟶ z₁} {d' : z₁ ⟶ y₁},
      a' ≫ a = 𝟙 x₁ → d ≫ d' = 𝟙 y₁ → a ≫ b = c ≫ d → a' ≫ c = b ≫ d' := by
    intro D _ w₁ x₁ y₁ z₁ a a' b c d d' ha hd h
    calc a' ≫ c = a' ≫ (c ≫ d) ≫ d' := by rw [Category.assoc, hd, Category.comp_id]
      _ = a' ≫ (a ≫ b) ≫ d' := by rw [← h]
      _ = b ≫ d' := by rw [← Category.assoc, ← Category.assoc, ha, Category.id_comp]
  have comp_inv_sq : ∀ {D : Type (max v w)} [Category.{v} D] {x₀ y₀ x₁ y₁ w₀ z₀ : D}
      {a : x₀ ⟶ w₀} {a' : x₁ ⟶ w₀} {a'_inv : w₀ ⟶ x₁}
      {b : y₀ ⟶ z₀} {b' : y₁ ⟶ z₀} {b'_inv : z₀ ⟶ y₁}
      {u : x₀ ⟶ y₀} {u' : x₁ ⟶ y₁} {w : w₀ ⟶ z₀},
      a'_inv ≫ a' = 𝟙 w₀ → b' ≫ b'_inv = 𝟙 y₁ → u ≫ b = a ≫ w → u' ≫ b' = a' ≫ w →
      (a ≫ a'_inv) ≫ u' = u ≫ (b ≫ b'_inv) := by
    intro D _ x₀ y₀ x₁ y₁ w₀ z₀ a a' a'_inv b b' b'_inv u u' w ha' hb' h h'
    calc (a ≫ a'_inv) ≫ u'
        = a ≫ a'_inv ≫ (u' ≫ b') ≫ b'_inv := by rw [Category.assoc, Category.assoc, hb', Category.comp_id]
      _ = a ≫ a'_inv ≫ (a' ≫ w) ≫ b'_inv := by rw [h']
      _ = (a ≫ (a'_inv ≫ a') ≫ w) ≫ b'_inv := by simp only [Category.assoc]
      _ = (a ≫ w) ≫ b'_inv := by rw [ha', Category.id_comp]
      _ = (u ≫ b) ≫ b'_inv := by rw [← h]
      _ = u ≫ (b ≫ b'_inv) := Category.assoc _ _ _
  have map_comp_inv_sq : ∀ {A₁ A₂ D : Type (max v w)} [Category.{v} A₁] [Category.{v} A₂]
      [Category.{v} D] (F₁ : A₁ ⥤ D) (F₂ : A₂ ⥤ D)
      {x₀ x₁ w₀ : A₁} {y₀ y₁ z₀ : A₂}
      {a : x₀ ⟶ w₀} {a' : x₁ ⟶ w₀} {a'_inv : w₀ ⟶ x₁}
      {b : y₀ ⟶ z₀} {b' : y₁ ⟶ z₀} {b'_inv : z₀ ⟶ y₁}
      {u : F₁.obj x₀ ⟶ F₂.obj y₀} {u' : F₁.obj x₁ ⟶ F₂.obj y₁} {w : F₁.obj w₀ ⟶ F₂.obj z₀},
      F₁.map a'_inv ≫ F₁.map a' = 𝟙 _ → F₂.map b' ≫ F₂.map b'_inv = 𝟙 _ →
      u ≫ F₂.map b = F₁.map a ≫ w → u' ≫ F₂.map b' = F₁.map a' ≫ w →
      F₁.map (a ≫ a'_inv) ≫ u' = u ≫ F₂.map (b ≫ b'_inv) := by
    intro _ _ _ _ _ _ F₁ F₂ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha' hb' h h'
    rw [F₁.map_comp, F₂.map_comp]
    exact comp_inv_sq ha' hb' h h'
  have cancel_right : ∀ {D : Type (max v w)} [Category.{v} D] {x₀ x₁ x₂ x₃ : D}
      {p : x₀ ⟶ x₁} {q : x₁ ⟶ x₂} {r : x₂ ⟶ x₃} {r' : x₃ ⟶ x₂},
      r ≫ r' = 𝟙 x₂ → (p ≫ q ≫ r) ≫ r' = p ≫ q := by
    intro _ _ _ _ _ _ p q r r' hr
    rw [Category.assoc, Category.assoc, hr, Category.comp_id]
  have chain_cancel : ∀ {D : Type (max v w)} [Category.{v} D] {x₀ x₁ x₂ y₀ y₂ z₀ : D}
      {p : x₀ ⟶ x₁} {q : x₁ ⟶ x₂} {r : x₂ ⟶ y₂} {s : x₀ ⟶ y₀} {t : y₀ ⟶ x₂} {u : z₀ ⟶ y₂}
      {s' : y₀ ⟶ x₀} {v : x₀ ⟶ z₀},
      s ≫ s' = 𝟙 x₀ → p ≫ q = s ≫ t → t ≫ r = (s' ≫ v) ≫ u → p ≫ (q ≫ r) = v ≫ u := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs h₁ h₂
    rw [← Category.assoc, h₁, Category.assoc, h₂, ← Category.assoc, ← Category.assoc, hs,
      Category.id_comp]
  have shift_inv_left : ∀ {D : Type (max v w)} [Category.{v} D] {x₀ x₁ x₂ y₀ y₁ y₂ : D}
      {a : x₀ ⟶ x₁} {b : x₁ ⟶ x₂} {c : x₂ ⟶ y₂} {s : x₀ ⟶ y₀} {s' : y₀ ⟶ x₀}
      {d : y₀ ⟶ x₂} {e : x₀ ⟶ y₁} {u : y₁ ⟶ y₂},
      s' ≫ s = 𝟙 y₀ → a ≫ b = s ≫ d → a ≫ b ≫ c = e ≫ u → d ≫ c = (s' ≫ e) ≫ u := by
    intro _ _ _ _ _ _ _ _ a b c s s' d e u hs h₁ h₂
    calc d ≫ c = (s' ≫ s) ≫ d ≫ c := by rw [hs, Category.id_comp]
      _ = s' ≫ (s ≫ d) ≫ c := by simp only [Category.assoc]
      _ = s' ≫ (a ≫ b) ≫ c := by rw [← h₁]
      _ = s' ≫ e ≫ u := by rw [Category.assoc, h₂]
      _ = (s' ≫ e) ≫ u := (Category.assoc _ _ _).symm
  have map_inv_hom : ∀ {A' B' K' : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, max v w}}
      (F' : A' ⟶ B') {X' Y' : K' ⟶ A'} (α : X' ≅ Y') (b : Cᵒᵖ) (z : K'.obj ⟨b⟩),
      (F'.app ⟨b⟩).toFunctor.map ((α.inv.as.app ⟨b⟩).toNatTrans.app z) ≫
        (F'.app ⟨b⟩).toFunctor.map ((α.hom.as.app ⟨b⟩).toNatTrans.app z) = 𝟙 _ := by
    intro A' B' K' F' X' Y' α b z
    rw [← Functor.map_comp,
      show (α.inv.as.app ⟨b⟩).toNatTrans.app z ≫ (α.hom.as.app ⟨b⟩).toNatTrans.app z = 𝟙 _ from
        congrArg (fun t => (t.as.app ⟨b⟩).toNatTrans.app z) α.inv_hom_id,
      CategoryTheory.Functor.map_id]
  have map_hom_inv : ∀ {A' B' K' : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, max v w}}
      (F' : A' ⟶ B') {X' Y' : K' ⟶ A'} (α : X' ≅ Y') (b : Cᵒᵖ) (z : K'.obj ⟨b⟩),
      (F'.app ⟨b⟩).toFunctor.map ((α.hom.as.app ⟨b⟩).toNatTrans.app z) ≫
        (F'.app ⟨b⟩).toFunctor.map ((α.inv.as.app ⟨b⟩).toNatTrans.app z) = 𝟙 _ := by
    intro A' B' K' F' X' Y' α b z
    rw [← Functor.map_comp,
      show (α.hom.as.app ⟨b⟩).toNatTrans.app z ≫ (α.inv.as.app ⟨b⟩).toNatTrans.app z = 𝟙 _ from
        congrArg (fun t => (t.as.app ⟨b⟩).toNatTrans.app z) α.hom_inv_id,
      CategoryTheory.Functor.map_id]
  have cancel_comp_iso : ∀ {A B : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, max v w}}
      {X Y Z : A ⟶ B}
      (f : X ⟶ Y) (e : Y ≅ Z) (e' : X ≅ Z),
      f ≫ e.hom = e'.hom → f = (e' ≪≫ e.symm).hom := by
    intro A B X Y Z f e e' h
    exact (Iso.eq_comp_inv e).mpr h
  have cancel_comp_iso_hom : ∀ {A B : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, max v w}}
      {X Y Z : A ⟶ B} (e : Y ≅ Z) (e' : X ≅ Z),
      (e' ≪≫ e.symm).hom ≫ e.hom = e'.hom := by
    intro A B X Y Z e e'
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  -- Helper A: unique 2-isomorphism into a 2-fibre product from compatible projection 2-isomorphisms
  have twoFibreProduct_iso_unique :
      ∀ {F' H' K : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, max v w}}
        (f' : F' ⟶ G) (g' : H' ⟶ G)
        (L L' : K ⟶ TauCeti.Stack.twoFiberProduct f' g')
        (μA : L ≫ TauCeti.Stack.twoFiberProduct.fst f' g' ≅ L' ≫ TauCeti.Stack.twoFiberProduct.fst f' g')
        (μB : L ≫ TauCeti.Stack.twoFiberProduct.snd f' g' ≅ L' ≫ TauCeti.Stack.twoFiberProduct.snd f' g'),
        (μA.hom ▷ f' ≫ (α_ L' (TauCeti.Stack.twoFiberProduct.fst f' g') f').hom ≫
            L' ◁ (twoFibreProductComm f' g').hom ≫ (α_ L' (TauCeti.Stack.twoFiberProduct.snd f' g') g').inv =
          (α_ L (TauCeti.Stack.twoFiberProduct.fst f' g') f').hom ≫ L ◁ (twoFibreProductComm f' g').hom ≫
            (α_ L (TauCeti.Stack.twoFiberProduct.snd f' g') g').inv ≫ μB.hom ▷ g') →
        ∃! ν : L ≅ L',
          ν.hom ▷ TauCeti.Stack.twoFiberProduct.fst f' g' = μA.hom ∧
          ν.hom ▷ TauCeti.Stack.twoFiberProduct.snd f' g' = μB.hom := by
    intro F' H' K f' g' L L' μA μB hμ
    obtain ⟨ν_hom, ⟨hνA, hνB⟩, hν_uniq⟩ :=
      (twoFibreProduct_universal f' g' K).2 L L' μA.hom μB.hom hμ
    have hμ_inv :
        μA.inv ▷ f' ≫ (α_ L (TauCeti.Stack.twoFiberProduct.fst f' g') f').hom ≫
            L ◁ (twoFibreProductComm f' g').hom ≫ (α_ L (TauCeti.Stack.twoFiberProduct.snd f' g') g').inv =
          (α_ L' (TauCeti.Stack.twoFiberProduct.fst f' g') f').hom ≫ L' ◁ (twoFibreProductComm f' g').hom ≫
            (α_ L' (TauCeti.Stack.twoFiberProduct.snd f' g') g').inv ≫ μB.inv ▷ g' := by
      have h1 : (μA.hom ▷ f') ≫ ((α_ L' (TauCeti.Stack.twoFiberProduct.fst f' g') f').hom ≫
          L' ◁ (twoFibreProductComm f' g').hom ≫ (α_ L' (TauCeti.Stack.twoFiberProduct.snd f' g') g').inv) ≫
          (μB.inv ▷ g') =
          ((α_ L (TauCeti.Stack.twoFiberProduct.fst f' g') f').hom ≫ L ◁ (twoFibreProductComm f' g').hom ≫
          (α_ L (TauCeti.Stack.twoFiberProduct.snd f' g') g').inv) := by
        calc (μA.hom ▷ f') ≫ ((α_ L' (TauCeti.Stack.twoFiberProduct.fst f' g') f').hom ≫
              L' ◁ (twoFibreProductComm f' g').hom ≫ (α_ L' (TauCeti.Stack.twoFiberProduct.snd f' g') g').inv) ≫
              (μB.inv ▷ g')
            = ((μA.hom ▷ f') ≫ (α_ L' (TauCeti.Stack.twoFiberProduct.fst f' g') f').hom ≫
              L' ◁ (twoFibreProductComm f' g').hom ≫ (α_ L' (TauCeti.Stack.twoFiberProduct.snd f' g') g').inv) ≫
              (μB.inv ▷ g') := by simp only [Category.assoc]
          _ = ((α_ L (TauCeti.Stack.twoFiberProduct.fst f' g') f').hom ≫ L ◁ (twoFibreProductComm f' g').hom ≫
              (α_ L (TauCeti.Stack.twoFiberProduct.snd f' g') g').inv ≫ μB.hom ▷ g') ≫ (μB.inv ▷ g') := by rw [hμ]
          _ = (α_ L (TauCeti.Stack.twoFiberProduct.fst f' g') f').hom ≫ L ◁ (twoFibreProductComm f' g').hom ≫
              (α_ L (TauCeti.Stack.twoFiberProduct.snd f' g') g').inv ≫ (μB.hom ≫ μB.inv) ▷ g' := by
              simp only [Category.assoc, comp_whiskerRight]
          _ = _ := by simp only [Iso.hom_inv_id, id_whiskerRight, Category.comp_id]
      calc μA.inv ▷ f' ≫ (α_ L (TauCeti.Stack.twoFiberProduct.fst f' g') f').hom ≫
            L ◁ (twoFibreProductComm f' g').hom ≫ (α_ L (TauCeti.Stack.twoFiberProduct.snd f' g') g').inv
          = μA.inv ▷ f' ≫ (μA.hom ▷ f') ≫ ((α_ L' (TauCeti.Stack.twoFiberProduct.fst f' g') f').hom ≫
            L' ◁ (twoFibreProductComm f' g').hom ≫ (α_ L' (TauCeti.Stack.twoFiberProduct.snd f' g') g').inv) ≫
            (μB.inv ▷ g') := by rw [h1]
        _ = (μA.inv ≫ μA.hom) ▷ f' ≫ ((α_ L' (TauCeti.Stack.twoFiberProduct.fst f' g') f').hom ≫
            L' ◁ (twoFibreProductComm f' g').hom ≫ (α_ L' (TauCeti.Stack.twoFiberProduct.snd f' g') g').inv) ≫
            (μB.inv ▷ g') := by simp only [← Category.assoc, comp_whiskerRight]
        _ = _ := by simp only [Iso.inv_hom_id, id_whiskerRight, Category.id_comp, Category.assoc]
    obtain ⟨ν_inv, ⟨hνiA, hνiB⟩, _⟩ :=
      (twoFibreProduct_universal f' g' K).2 L' L μA.inv μB.inv hμ_inv
    have h_hom_inv : ν_hom ≫ ν_inv = 𝟙 L := by
      have hid : ∃! τ : L ⟶ L,
          τ ▷ TauCeti.Stack.twoFiberProduct.fst f' g' = 𝟙 _ ∧ τ ▷ TauCeti.Stack.twoFiberProduct.snd f' g' = 𝟙 _ :=
        (twoFibreProduct_universal f' g' K).2 L L
          (𝟙 (L ≫ TauCeti.Stack.twoFiberProduct.fst f' g')) (𝟙 (L ≫ TauCeti.Stack.twoFiberProduct.snd f' g')) (by
            rw [id_whiskerRight, id_whiskerRight, Category.id_comp, Category.comp_id])
      exact hid.unique
        ⟨by rw [comp_whiskerRight, hνA, hνiA, Iso.hom_inv_id],
         by rw [comp_whiskerRight, hνB, hνiB, Iso.hom_inv_id]⟩
        ⟨id_whiskerRight _ _, id_whiskerRight _ _⟩
    have h_inv_hom : ν_inv ≫ ν_hom = 𝟙 L' := by
      have hid : ∃! τ : L' ⟶ L',
          τ ▷ TauCeti.Stack.twoFiberProduct.fst f' g' = 𝟙 _ ∧ τ ▷ TauCeti.Stack.twoFiberProduct.snd f' g' = 𝟙 _ :=
        (twoFibreProduct_universal f' g' K).2 L' L'
          (𝟙 (L' ≫ TauCeti.Stack.twoFiberProduct.fst f' g')) (𝟙 (L' ≫ TauCeti.Stack.twoFiberProduct.snd f' g')) (by
            rw [id_whiskerRight, id_whiskerRight, Category.id_comp, Category.comp_id])
      exact hid.unique
        ⟨by rw [comp_whiskerRight, hνiA, hνA, Iso.inv_hom_id],
         by rw [comp_whiskerRight, hνiB, hνB, Iso.inv_hom_id]⟩
        ⟨id_whiskerRight _ _, id_whiskerRight _ _⟩
    refine ⟨⟨ν_hom, ν_inv, h_hom_inv, h_inv_hom⟩, ⟨hνA, hνB⟩, ?_⟩
    intro ν' hν'
    exact Iso.ext (hν_uniq ν'.hom hν')
  constructor
  · -- Part (i): Rebracketing `(F ×_G H) ×_G E ≃ F ×_G (H ×_G E)`
    let P_FH := TauCeti.Stack.twoFiberProduct f g
    let P_HE := TauCeti.Stack.twoFiberProduct g k
    let pF := TauCeti.Stack.twoFiberProduct.fst f g
    let pH := TauCeti.Stack.twoFiberProduct.snd f g
    let κ_fg := twoFibreProductComm.{v, w} f g
    let rH := TauCeti.Stack.twoFiberProduct.fst g k
    let rE := TauCeti.Stack.twoFiberProduct.snd g k
    let κ_gk := twoFibreProductComm.{v, w} g k
    let Q := TauCeti.Stack.twoFiberProduct (pF ≫ f) k
    let q1 := TauCeti.Stack.twoFiberProduct.fst (pF ≫ f) k
    let q2 := TauCeti.Stack.twoFiberProduct.snd (pF ≫ f) k
    let κ_Q := twoFibreProductComm.{v, w} (pF ≫ f) k
    let S := TauCeti.Stack.twoFiberProduct f (rH ≫ g)
    let s1 := TauCeti.Stack.twoFiberProduct.fst f (rH ≫ g)
    let s2 := TauCeti.Stack.twoFiberProduct.snd f (rH ≫ g)
    let κ_S := twoFibreProductComm.{v, w} f (rH ≫ g)
    -- Helper B: unique 2-iso into S = F ×_G (H ×_G E) from 3 compatible projection 2-isos
    have twoFibreProduct_S_iso_unique :
        ∀ {K : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, max v w}} (L L' : K ⟶ S)
          (μF : L ≫ s1 ≅ L' ≫ s1)
          (μH : L ≫ s2 ≫ rH ≅ L' ≫ s2 ≫ rH)
          (μE : L ≫ s2 ≫ rE ≅ L' ≫ s2 ≫ rE),
          (∀ (b : Cᵒᵖ) (z : K.obj ⟨b⟩),
            (f.app ⟨b⟩).toFunctor.map ((μF.hom.as.app ⟨b⟩).toNatTrans.app z) ≫
                ((L'.app ⟨b⟩).toFunctor.obj z).iso.hom =
              ((L.app ⟨b⟩).toFunctor.obj z).iso.hom ≫
                (g.app ⟨b⟩).toFunctor.map ((μH.hom.as.app ⟨b⟩).toNatTrans.app z)) →
          (∀ (b : Cᵒᵖ) (z : K.obj ⟨b⟩),
            (g.app ⟨b⟩).toFunctor.map ((μH.hom.as.app ⟨b⟩).toNatTrans.app z) ≫
                ((L'.app ⟨b⟩).toFunctor.obj z).snd.iso.hom =
              ((L.app ⟨b⟩).toFunctor.obj z).snd.iso.hom ≫
                (k.app ⟨b⟩).toFunctor.map ((μE.hom.as.app ⟨b⟩).toNatTrans.app z)) →
          ∃! ν : L ≅ L',
            ν.hom ▷ s1 = μF.hom ∧ ν.hom ▷ (s2 ≫ rH) = μH.hom ∧ ν.hom ▷ (s2 ≫ rE) = μE.hom := by
      intro K L L' μF μH μE h1 h2
      let μH' : (L ≫ s2) ≫ rH ≅ (L' ≫ s2) ≫ rH :=
        α_ L s2 rH ≪≫ μH ≪≫ (α_ L' s2 rH).symm
      let μE' : (L ≫ s2) ≫ rE ≅ (L' ≫ s2) ≫ rE :=
        α_ L s2 rE ≪≫ μE ≪≫ (α_ L' s2 rE).symm
      have hcompatM :
          μH'.hom ▷ g ≫ (α_ (L' ≫ s2) rH g).hom ≫ (L' ≫ s2) ◁ κ_gk.hom ≫
              (α_ (L' ≫ s2) rE k).inv =
            (α_ (L ≫ s2) rH g).hom ≫ (L ≫ s2) ◁ κ_gk.hom ≫
              (α_ (L ≫ s2) rE k).inv ≫ μE'.hom ▷ k := by
        ext ⟨b⟩ z
        change (g.app ⟨b⟩).toFunctor.map (𝟙 _ ≫ (μH.hom.as.app ⟨b⟩).toNatTrans.app z ≫ 𝟙 _) ≫
            𝟙 _ ≫ ((L'.app ⟨b⟩).toFunctor.obj z).snd.iso.hom ≫ 𝟙 _ =
          𝟙 _ ≫ ((L.app ⟨b⟩).toFunctor.obj z).snd.iso.hom ≫ 𝟙 _ ≫
            (k.app ⟨b⟩).toFunctor.map (𝟙 _ ≫ (μE.hom.as.app ⟨b⟩).toNatTrans.app z ≫ 𝟙 _)
        simp only [Category.id_comp]
        repeat erw [Category.comp_id]
        exact h2 b z
      obtain ⟨μM, ⟨hμMH, hμME⟩, _⟩ :=
        twoFibreProduct_iso_unique g k (L ≫ s2) (L' ≫ s2) μH' μE' hcompatM
      have hμMH_app : ∀ (b : Cᵒᵖ) (z : K.obj ⟨b⟩),
          ((μM.hom.as.app ⟨b⟩).toNatTrans.app z).fst = (μH.hom.as.app ⟨b⟩).toNatTrans.app z := by
        intro b z
        have h := congrArg (fun t => (t.as.app ⟨b⟩).toNatTrans.app z) hμMH
        change ((μM.hom.as.app ⟨b⟩).toNatTrans.app z).fst =
            𝟙 _ ≫ (μH.hom.as.app ⟨b⟩).toNatTrans.app z ≫ 𝟙 _ at h
        simp only [Category.id_comp] at h
        erw [Category.comp_id] at h
        exact h
      have hμME_app : ∀ (b : Cᵒᵖ) (z : K.obj ⟨b⟩),
          ((μM.hom.as.app ⟨b⟩).toNatTrans.app z).snd = (μE.hom.as.app ⟨b⟩).toNatTrans.app z := by
        intro b z
        have h := congrArg (fun t => (t.as.app ⟨b⟩).toNatTrans.app z) hμME
        change ((μM.hom.as.app ⟨b⟩).toNatTrans.app z).snd =
            𝟙 _ ≫ (μE.hom.as.app ⟨b⟩).toNatTrans.app z ≫ 𝟙 _ at h
        simp only [Category.id_comp] at h
        erw [Category.comp_id] at h
        exact h
      have hcompatS :
          μF.hom ▷ f ≫ (α_ L' s1 f).hom ≫ L' ◁ κ_S.hom ≫ (α_ L' s2 (rH ≫ g)).inv =
            (α_ L s1 f).hom ≫ L ◁ κ_S.hom ≫ (α_ L s2 (rH ≫ g)).inv ≫ μM.hom ▷ (rH ≫ g) := by
        ext ⟨b⟩ z
        change (f.app ⟨b⟩).toFunctor.map ((μF.hom.as.app ⟨b⟩).toNatTrans.app z) ≫
            𝟙 _ ≫ ((L'.app ⟨b⟩).toFunctor.obj z).iso.hom ≫ 𝟙 _ =
          𝟙 _ ≫ ((L.app ⟨b⟩).toFunctor.obj z).iso.hom ≫ 𝟙 _ ≫
            (g.app ⟨b⟩).toFunctor.map ((μM.hom.as.app ⟨b⟩).toNatTrans.app z).fst
        repeat erw [Category.id_comp]
        repeat erw [Category.comp_id]
        rw [hμMH_app b z]
        exact h1 b z
      obtain ⟨ν, ⟨hνF, hνM⟩, _⟩ := twoFibreProduct_iso_unique f (rH ≫ g) L L' μF μM hcompatS
      refine ⟨ν, ⟨hνF, ?_, ?_⟩, ?_⟩
      · ext ⟨b⟩ z
        have hM := congrArg (fun t => ((t.as.app ⟨b⟩).toNatTrans.app z).fst) hνM
        exact hM.trans (hμMH_app b z)
      · ext ⟨b⟩ z
        have hM := congrArg (fun t => ((t.as.app ⟨b⟩).toNatTrans.app z).snd) hνM
        exact hM.trans (hμME_app b z)
      · intro ν' ⟨hF', hH', hE'⟩
        apply Iso.ext
        ext ⟨b⟩ z
        apply CategoricalPullback.hom_ext
        · exact (congrArg (fun t => (t.as.app ⟨b⟩).toNatTrans.app z) hF').trans
            (congrArg (fun t => (t.as.app ⟨b⟩).toNatTrans.app z) hνF).symm
        · apply CategoricalPullback.hom_ext
          · exact (congrArg (fun t => (t.as.app ⟨b⟩).toNatTrans.app z) hH').trans
              ((hμMH_app b z).symm.trans
                (congrArg (fun t => ((t.as.app ⟨b⟩).toNatTrans.app z).fst) hνM).symm)
          · exact (congrArg (fun t => (t.as.app ⟨b⟩).toNatTrans.app z) hE').trans
              ((hμME_app b z).symm.trans
                (congrArg (fun t => ((t.as.app ⟨b⟩).toNatTrans.app z).snd) hνM).symm)
    -- Helper B': existence of a 2-iso into Q = (F ×_G H) ×_G E from 3 compatible projection 2-isos
    have twoFibreProduct_Q_iso_ex :
        ∀ {K : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, max v w}} (L L' : K ⟶ Q)
          (μF : L ≫ q1 ≫ pF ≅ L' ≫ q1 ≫ pF)
          (μH : L ≫ q1 ≫ pH ≅ L' ≫ q1 ≫ pH)
          (μE : L ≫ q2 ≅ L' ≫ q2),
          (∀ (b : Cᵒᵖ) (z : K.obj ⟨b⟩),
            (f.app ⟨b⟩).toFunctor.map ((μF.hom.as.app ⟨b⟩).toNatTrans.app z) ≫
                ((L'.app ⟨b⟩).toFunctor.obj z).fst.iso.hom =
              ((L.app ⟨b⟩).toFunctor.obj z).fst.iso.hom ≫
                (g.app ⟨b⟩).toFunctor.map ((μH.hom.as.app ⟨b⟩).toNatTrans.app z)) →
          (∀ (b : Cᵒᵖ) (z : K.obj ⟨b⟩),
            (f.app ⟨b⟩).toFunctor.map ((μF.hom.as.app ⟨b⟩).toNatTrans.app z) ≫
                ((L'.app ⟨b⟩).toFunctor.obj z).iso.hom =
              ((L.app ⟨b⟩).toFunctor.obj z).iso.hom ≫
                (k.app ⟨b⟩).toFunctor.map ((μE.hom.as.app ⟨b⟩).toNatTrans.app z)) →
          ∃ η : L ≅ L', True := by
      intro K L L' μF μH μE h1 h2
      let μF' : (L ≫ q1) ≫ pF ≅ (L' ≫ q1) ≫ pF :=
        α_ L q1 pF ≪≫ μF ≪≫ (α_ L' q1 pF).symm
      let μH' : (L ≫ q1) ≫ pH ≅ (L' ≫ q1) ≫ pH :=
        α_ L q1 pH ≪≫ μH ≪≫ (α_ L' q1 pH).symm
      have hcompatN :
          μF'.hom ▷ f ≫ (α_ (L' ≫ q1) pF f).hom ≫ (L' ≫ q1) ◁ κ_fg.hom ≫
              (α_ (L' ≫ q1) pH g).inv =
            (α_ (L ≫ q1) pF f).hom ≫ (L ≫ q1) ◁ κ_fg.hom ≫
              (α_ (L ≫ q1) pH g).inv ≫ μH'.hom ▷ g := by
        ext ⟨b⟩ z
        change (f.app ⟨b⟩).toFunctor.map (𝟙 _ ≫ (μF.hom.as.app ⟨b⟩).toNatTrans.app z ≫ 𝟙 _) ≫
            𝟙 _ ≫ ((L'.app ⟨b⟩).toFunctor.obj z).fst.iso.hom ≫ 𝟙 _ =
          𝟙 _ ≫ ((L.app ⟨b⟩).toFunctor.obj z).fst.iso.hom ≫ 𝟙 _ ≫
            (g.app ⟨b⟩).toFunctor.map (𝟙 _ ≫ (μH.hom.as.app ⟨b⟩).toNatTrans.app z ≫ 𝟙 _)
        simp only [Category.id_comp]
        repeat erw [Category.comp_id]
        exact h1 b z
      obtain ⟨μN, ⟨hμNF, _⟩, _⟩ :=
        twoFibreProduct_iso_unique f g (L ≫ q1) (L' ≫ q1) μF' μH' hcompatN
      have hμNF_app : ∀ (b : Cᵒᵖ) (z : K.obj ⟨b⟩),
          ((μN.hom.as.app ⟨b⟩).toNatTrans.app z).fst = (μF.hom.as.app ⟨b⟩).toNatTrans.app z := by
        intro b z
        have h := congrArg (fun t => (t.as.app ⟨b⟩).toNatTrans.app z) hμNF
        change ((μN.hom.as.app ⟨b⟩).toNatTrans.app z).fst =
            𝟙 _ ≫ (μF.hom.as.app ⟨b⟩).toNatTrans.app z ≫ 𝟙 _ at h
        simp only [Category.id_comp] at h
        erw [Category.comp_id] at h
        exact h
      have hcompatQ :
          μN.hom ▷ (pF ≫ f) ≫ (α_ L' q1 (pF ≫ f)).hom ≫ L' ◁ κ_Q.hom ≫ (α_ L' q2 k).inv =
            (α_ L q1 (pF ≫ f)).hom ≫ L ◁ κ_Q.hom ≫ (α_ L q2 k).inv ≫ μE.hom ▷ k := by
        ext ⟨b⟩ z
        change (f.app ⟨b⟩).toFunctor.map ((μN.hom.as.app ⟨b⟩).toNatTrans.app z).fst ≫
            𝟙 _ ≫ ((L'.app ⟨b⟩).toFunctor.obj z).iso.hom ≫ 𝟙 _ =
          𝟙 _ ≫ ((L.app ⟨b⟩).toFunctor.obj z).iso.hom ≫ 𝟙 _ ≫
            (k.app ⟨b⟩).toFunctor.map ((μE.hom.as.app ⟨b⟩).toNatTrans.app z)
        simp only [Category.id_comp]
        repeat erw [Category.comp_id]
        rw [hμNF_app b z]
        exact h2 b z
      obtain ⟨η, _, _⟩ := twoFibreProduct_iso_unique (pF ≫ f) k L L' μN μE hcompatQ
      exact ⟨η, trivial⟩
    -- Step 1: construct e_hom : Q ⟶ S and eF, eH, eE
    obtain ⟨m, mH, mE, hm⟩ :=
      (twoFibreProduct_universal g k Q).1 (q1 ≫ pH) q2
        (α_ q1 pH g ≪≫ whiskerLeftIso q1 κ_fg.symm ≪≫ κ_Q)
    obtain ⟨e_hom, eF, eM, he⟩ :=
      (twoFibreProduct_universal f (rH ≫ g) Q).1 (q1 ≫ pF) m
        (α_ q1 pF f ≪≫ whiskerLeftIso q1 κ_fg ≪≫ (α_ q1 pH g).symm ≪≫
          whiskerRightIso mH.symm g ≪≫ α_ m rH g)
    let eH : e_hom ≫ s2 ≫ rH ≅ q1 ≫ pH :=
      (α_ e_hom s2 rH).symm ≪≫ whiskerRightIso eM rH ≪≫ mH
    let eE : e_hom ≫ s2 ≫ rE ≅ q2 :=
      (α_ e_hom s2 rE).symm ≪≫ whiskerRightIso eM rE ≪≫ mE
    have hm_app : ∀ (b : Cᵒᵖ) (x : Q.obj ⟨b⟩),
        (g.app ⟨b⟩).toFunctor.map ((mH.hom.as.app ⟨b⟩).toNatTrans.app x) ≫
            x.fst.iso.inv ≫ x.iso.hom =
          ((m.app ⟨b⟩).toFunctor.obj x).iso.hom ≫
            (k.app ⟨b⟩).toFunctor.map ((mE.hom.as.app ⟨b⟩).toNatTrans.app x) := by
      intro b x
      have h := congrArg (fun t => (t.as.app ⟨b⟩).toNatTrans.app x) hm
      change (g.app ⟨b⟩).toFunctor.map ((mH.hom.as.app ⟨b⟩).toNatTrans.app x) ≫
          (𝟙 _ ≫ x.fst.iso.inv ≫ x.iso.hom) =
        𝟙 _ ≫ ((m.app ⟨b⟩).toFunctor.obj x).iso.hom ≫ 𝟙 _ ≫
          (k.app ⟨b⟩).toFunctor.map ((mE.hom.as.app ⟨b⟩).toNatTrans.app x) at h
      simp only [Category.id_comp] at h
      exact h
    have he_app : ∀ (b : Cᵒᵖ) (x : Q.obj ⟨b⟩),
        (f.app ⟨b⟩).toFunctor.map ((eF.hom.as.app ⟨b⟩).toNatTrans.app x) ≫
            x.fst.iso.hom ≫ (g.app ⟨b⟩).toFunctor.map ((mH.inv.as.app ⟨b⟩).toNatTrans.app x) =
          ((e_hom.app ⟨b⟩).toFunctor.obj x).iso.hom ≫
            (g.app ⟨b⟩).toFunctor.map (((eM.hom.as.app ⟨b⟩).toNatTrans.app x).fst) := by
      intro b x
      have h := congrArg (fun t => (t.as.app ⟨b⟩).toNatTrans.app x) he
      change (f.app ⟨b⟩).toFunctor.map ((eF.hom.as.app ⟨b⟩).toNatTrans.app x) ≫
          (𝟙 _ ≫ x.fst.iso.hom ≫ 𝟙 _ ≫
            (g.app ⟨b⟩).toFunctor.map ((mH.inv.as.app ⟨b⟩).toNatTrans.app x) ≫ 𝟙 _) =
        𝟙 _ ≫ ((e_hom.app ⟨b⟩).toFunctor.obj x).iso.hom ≫ 𝟙 _ ≫
          (g.app ⟨b⟩).toFunctor.map (((eM.hom.as.app ⟨b⟩).toNatTrans.app x).fst) at h
      repeat erw [Category.id_comp] at h
      repeat erw [Category.comp_id] at h
      exact h
    have heH_app : ∀ (b : Cᵒᵖ) (x : Q.obj ⟨b⟩),
        (eH.hom.as.app ⟨b⟩).toNatTrans.app x =
          ((eM.hom.as.app ⟨b⟩).toNatTrans.app x).fst ≫ (mH.hom.as.app ⟨b⟩).toNatTrans.app x := by
      intro b x
      change 𝟙 _ ≫ ((eM.hom.as.app ⟨b⟩).toNatTrans.app x).fst ≫
          (mH.hom.as.app ⟨b⟩).toNatTrans.app x = _
      simp only [Category.id_comp]
    have heE_app : ∀ (b : Cᵒᵖ) (x : Q.obj ⟨b⟩),
        (eE.hom.as.app ⟨b⟩).toNatTrans.app x =
          ((eM.hom.as.app ⟨b⟩).toNatTrans.app x).snd ≫ (mE.hom.as.app ⟨b⟩).toNatTrans.app x := by
      intro b x
      change 𝟙 _ ≫ ((eM.hom.as.app ⟨b⟩).toNatTrans.app x).snd ≫
          (mE.hom.as.app ⟨b⟩).toNatTrans.app x = _
      simp only [Category.id_comp]
    have he1_app : ∀ (b : Cᵒᵖ) (x : Q.obj ⟨b⟩),
        ((e_hom.app ⟨b⟩).toFunctor.obj x).iso.hom ≫
            (g.app ⟨b⟩).toFunctor.map ((eH.hom.as.app ⟨b⟩).toNatTrans.app x) =
          (f.app ⟨b⟩).toFunctor.map ((eF.hom.as.app ⟨b⟩).toNatTrans.app x) ≫ x.fst.iso.hom := by
      intro b x
      have h := congrArg (· ≫ (g.app ⟨b⟩).toFunctor.map ((mH.hom.as.app ⟨b⟩).toNatTrans.app x))
        (he_app b x).symm
      rw [heH_app]
      erw [Functor.map_comp, ← Category.assoc]
      refine h.trans ?_
      exact cancel_right (map_inv_hom g mH b x)
    have he2_app : ∀ (b : Cᵒᵖ) (x : Q.obj ⟨b⟩),
        ((e_hom.app ⟨b⟩).toFunctor.obj x).snd.iso.hom ≫
            (k.app ⟨b⟩).toFunctor.map ((eE.hom.as.app ⟨b⟩).toNatTrans.app x) =
          (g.app ⟨b⟩).toFunctor.map ((eH.hom.as.app ⟨b⟩).toNatTrans.app x) ≫
            x.fst.iso.inv ≫ x.iso.hom := by
      intro b x
      have hw : (g.app ⟨b⟩).toFunctor.map (((eM.hom.as.app ⟨b⟩).toNatTrans.app x).fst) ≫
          ((m.app ⟨b⟩).toFunctor.obj x).iso.hom =
          ((e_hom.app ⟨b⟩).toFunctor.obj x).snd.iso.hom ≫
            (k.app ⟨b⟩).toFunctor.map (((eM.hom.as.app ⟨b⟩).toNatTrans.app x).snd) :=
        ((eM.hom.as.app ⟨b⟩).toNatTrans.app x).w
      rw [heE_app, heH_app]
      erw [Functor.map_comp, Functor.map_comp]
      exact (paste_sq hw (hm_app b x)).symm
    -- Step 2: construct e_inv : S ⟶ Q and dF, dH, dE
    obtain ⟨n, nF, nH, hn⟩ :=
      (twoFibreProduct_universal f g S).1 s1 (s2 ≫ rH) (κ_S ≪≫ (α_ s2 rH g).symm)
    obtain ⟨e_inv, dN, dE, hd⟩ :=
      (twoFibreProduct_universal (pF ≫ f) k S).1 n (s2 ≫ rE)
        ((α_ n pF f).symm ≪≫ whiskerRightIso nF f ≪≫ κ_S ≪≫
          whiskerLeftIso s2 κ_gk ≪≫ (α_ s2 rE k).symm)
    let dF : e_inv ≫ q1 ≫ pF ≅ s1 :=
      (α_ e_inv q1 pF).symm ≪≫ whiskerRightIso dN pF ≪≫ nF
    let dH : e_inv ≫ q1 ≫ pH ≅ s2 ≫ rH :=
      (α_ e_inv q1 pH).symm ≪≫ whiskerRightIso dN pH ≪≫ nH
    have hn_app : ∀ (b : Cᵒᵖ) (y : S.obj ⟨b⟩),
        (f.app ⟨b⟩).toFunctor.map ((nF.hom.as.app ⟨b⟩).toNatTrans.app y) ≫ y.iso.hom =
          ((n.app ⟨b⟩).toFunctor.obj y).iso.hom ≫
            (g.app ⟨b⟩).toFunctor.map ((nH.hom.as.app ⟨b⟩).toNatTrans.app y) := by
      intro b y
      have h := congrArg (fun t => (t.as.app ⟨b⟩).toNatTrans.app y) hn
      change (f.app ⟨b⟩).toFunctor.map ((nF.hom.as.app ⟨b⟩).toNatTrans.app y) ≫ (y.iso.hom ≫ 𝟙 _) =
        𝟙 _ ≫ ((n.app ⟨b⟩).toFunctor.obj y).iso.hom ≫ 𝟙 _ ≫
          (g.app ⟨b⟩).toFunctor.map ((nH.hom.as.app ⟨b⟩).toNatTrans.app y) at h
      repeat erw [Category.id_comp] at h
      repeat erw [Category.comp_id] at h
      exact h
    have hd_app : ∀ (b : Cᵒᵖ) (y : S.obj ⟨b⟩),
        (f.app ⟨b⟩).toFunctor.map (((dN.hom.as.app ⟨b⟩).toNatTrans.app y).fst) ≫
            (f.app ⟨b⟩).toFunctor.map ((nF.hom.as.app ⟨b⟩).toNatTrans.app y) ≫
              y.iso.hom ≫ y.snd.iso.hom =
          ((e_inv.app ⟨b⟩).toFunctor.obj y).iso.hom ≫
            (k.app ⟨b⟩).toFunctor.map ((dE.hom.as.app ⟨b⟩).toNatTrans.app y) := by
      intro b y
      have h := congrArg (fun t => (t.as.app ⟨b⟩).toNatTrans.app y) hd
      change (f.app ⟨b⟩).toFunctor.map (((dN.hom.as.app ⟨b⟩).toNatTrans.app y).fst) ≫
          (𝟙 _ ≫ (f.app ⟨b⟩).toFunctor.map ((nF.hom.as.app ⟨b⟩).toNatTrans.app y) ≫
            y.iso.hom ≫ y.snd.iso.hom ≫ 𝟙 _) =
        𝟙 _ ≫ ((e_inv.app ⟨b⟩).toFunctor.obj y).iso.hom ≫ 𝟙 _ ≫
          (k.app ⟨b⟩).toFunctor.map ((dE.hom.as.app ⟨b⟩).toNatTrans.app y) at h
      repeat erw [Category.id_comp] at h
      repeat erw [Category.comp_id] at h
      exact h
    have hdF_app : ∀ (b : Cᵒᵖ) (y : S.obj ⟨b⟩),
        (dF.hom.as.app ⟨b⟩).toNatTrans.app y =
          ((dN.hom.as.app ⟨b⟩).toNatTrans.app y).fst ≫ (nF.hom.as.app ⟨b⟩).toNatTrans.app y := by
      intro b y
      change 𝟙 _ ≫ ((dN.hom.as.app ⟨b⟩).toNatTrans.app y).fst ≫
          (nF.hom.as.app ⟨b⟩).toNatTrans.app y = _
      simp only [Category.id_comp]
    have hdH_app : ∀ (b : Cᵒᵖ) (y : S.obj ⟨b⟩),
        (dH.hom.as.app ⟨b⟩).toNatTrans.app y =
          ((dN.hom.as.app ⟨b⟩).toNatTrans.app y).snd ≫ (nH.hom.as.app ⟨b⟩).toNatTrans.app y := by
      intro b y
      change 𝟙 _ ≫ ((dN.hom.as.app ⟨b⟩).toNatTrans.app y).snd ≫
          (nH.hom.as.app ⟨b⟩).toNatTrans.app y = _
      simp only [Category.id_comp]
    have hd1_app : ∀ (b : Cᵒᵖ) (y : S.obj ⟨b⟩),
        (f.app ⟨b⟩).toFunctor.map ((dF.hom.as.app ⟨b⟩).toNatTrans.app y) ≫ y.iso.hom =
          ((e_inv.app ⟨b⟩).toFunctor.obj y).fst.iso.hom ≫
            (g.app ⟨b⟩).toFunctor.map ((dH.hom.as.app ⟨b⟩).toNatTrans.app y) := by
      intro b y
      have hw : (f.app ⟨b⟩).toFunctor.map (((dN.hom.as.app ⟨b⟩).toNatTrans.app y).fst) ≫
          ((n.app ⟨b⟩).toFunctor.obj y).iso.hom =
          ((e_inv.app ⟨b⟩).toFunctor.obj y).fst.iso.hom ≫
            (g.app ⟨b⟩).toFunctor.map (((dN.hom.as.app ⟨b⟩).toNatTrans.app y).snd) :=
        ((dN.hom.as.app ⟨b⟩).toNatTrans.app y).w
      rw [hdF_app, hdH_app]
      erw [Functor.map_comp, Functor.map_comp]
      exact paste_sq hw (hn_app b y)
    have hd2_app : ∀ (b : Cᵒᵖ) (y : S.obj ⟨b⟩),
        (f.app ⟨b⟩).toFunctor.map ((dF.hom.as.app ⟨b⟩).toNatTrans.app y) ≫
            y.iso.hom ≫ y.snd.iso.hom =
          ((e_inv.app ⟨b⟩).toFunctor.obj y).iso.hom ≫
            (k.app ⟨b⟩).toFunctor.map ((dE.hom.as.app ⟨b⟩).toNatTrans.app y) := by
      intro b y
      rw [hdF_app]
      erw [Functor.map_comp]
      rw [Category.assoc]
      exact hd_app b y
    -- Step 3: construct η : 𝟙 Q ≅ e_hom ≫ e_inv
    have hη_ex : ∃ η : 𝟙 Q ≅ e_hom ≫ e_inv, True := by
      let μF : 𝟙 Q ≫ q1 ≫ pF ≅ (e_hom ≫ e_inv) ≫ q1 ≫ pF :=
        λ_ (q1 ≫ pF) ≪≫ eF.symm ≪≫ whiskerLeftIso e_hom dF.symm ≪≫
          (α_ e_hom e_inv (q1 ≫ pF)).symm
      let μH : 𝟙 Q ≫ q1 ≫ pH ≅ (e_hom ≫ e_inv) ≫ q1 ≫ pH :=
        λ_ (q1 ≫ pH) ≪≫ eH.symm ≪≫ whiskerLeftIso e_hom dH.symm ≪≫
          (α_ e_hom e_inv (q1 ≫ pH)).symm
      let μE : 𝟙 Q ≫ q2 ≅ (e_hom ≫ e_inv) ≫ q2 :=
        λ_ q2 ≪≫ eE.symm ≪≫ whiskerLeftIso e_hom dE.symm ≪≫ (α_ e_hom e_inv q2).symm
      refine twoFibreProduct_Q_iso_ex (𝟙 Q) (e_hom ≫ e_inv) μF μH μE ?_ ?_
      · intro b x
        have h1e : (f.app ⟨b⟩).toFunctor.map ((eF.inv.as.app ⟨b⟩).toNatTrans.app x) ≫
            ((e_hom.app ⟨b⟩).toFunctor.obj x).iso.hom = x.fst.iso.hom ≫
              (g.app ⟨b⟩).toFunctor.map ((eH.inv.as.app ⟨b⟩).toNatTrans.app x) :=
          inv_sq (map_inv_hom f eF b x) (map_hom_inv g eH b x) (he1_app b x).symm
        have h1d : (f.app ⟨b⟩).toFunctor.map
              ((dF.inv.as.app ⟨b⟩).toNatTrans.app ((e_hom.app ⟨b⟩).toFunctor.obj x)) ≫
            ((e_inv.app ⟨b⟩).toFunctor.obj ((e_hom.app ⟨b⟩).toFunctor.obj x)).fst.iso.hom =
            ((e_hom.app ⟨b⟩).toFunctor.obj x).iso.hom ≫
              (g.app ⟨b⟩).toFunctor.map
                ((dH.inv.as.app ⟨b⟩).toNatTrans.app ((e_hom.app ⟨b⟩).toFunctor.obj x)) :=
          inv_sq (map_inv_hom f dF b _) (map_hom_inv g dH b _) (hd1_app b _)
        change (f.app ⟨b⟩).toFunctor.map
              (𝟙 _ ≫ (eF.inv.as.app ⟨b⟩).toNatTrans.app x ≫
                (dF.inv.as.app ⟨b⟩).toNatTrans.app ((e_hom.app ⟨b⟩).toFunctor.obj x) ≫ 𝟙 _) ≫
            ((e_inv.app ⟨b⟩).toFunctor.obj ((e_hom.app ⟨b⟩).toFunctor.obj x)).fst.iso.hom =
          x.fst.iso.hom ≫ (g.app ⟨b⟩).toFunctor.map
              (𝟙 _ ≫ (eH.inv.as.app ⟨b⟩).toNatTrans.app x ≫
                (dH.inv.as.app ⟨b⟩).toNatTrans.app ((e_hom.app ⟨b⟩).toFunctor.obj x) ≫ 𝟙 _)
        repeat erw [Category.id_comp]
        repeat erw [Category.comp_id]
        exact map_paste_sq (f.app ⟨b⟩).toFunctor (g.app ⟨b⟩).toFunctor h1e h1d
      · intro b x
        have h1e : (f.app ⟨b⟩).toFunctor.map ((eF.inv.as.app ⟨b⟩).toNatTrans.app x) ≫
            ((e_hom.app ⟨b⟩).toFunctor.obj x).iso.hom = x.fst.iso.hom ≫
              (g.app ⟨b⟩).toFunctor.map ((eH.inv.as.app ⟨b⟩).toNatTrans.app x) :=
          inv_sq (map_inv_hom f eF b x) (map_hom_inv g eH b x) (he1_app b x).symm
        have h2e_mid : (g.app ⟨b⟩).toFunctor.map ((eH.inv.as.app ⟨b⟩).toNatTrans.app x) ≫
            ((e_hom.app ⟨b⟩).toFunctor.obj x).snd.iso.hom =
            (x.fst.iso.inv ≫ x.iso.hom) ≫
              (k.app ⟨b⟩).toFunctor.map ((eE.inv.as.app ⟨b⟩).toNatTrans.app x) :=
          inv_sq (map_inv_hom g eH b x) (map_hom_inv k eE b x) (he2_app b x).symm
        have h2e : (f.app ⟨b⟩).toFunctor.map ((eF.inv.as.app ⟨b⟩).toNatTrans.app x) ≫
            (((e_hom.app ⟨b⟩).toFunctor.obj x).iso.hom ≫
              ((e_hom.app ⟨b⟩).toFunctor.obj x).snd.iso.hom) =
            x.iso.hom ≫ (k.app ⟨b⟩).toFunctor.map ((eE.inv.as.app ⟨b⟩).toNatTrans.app x) :=
          chain_cancel x.fst.iso.hom_inv_id h1e h2e_mid
        have h2d : (f.app ⟨b⟩).toFunctor.map
              ((dF.inv.as.app ⟨b⟩).toNatTrans.app ((e_hom.app ⟨b⟩).toFunctor.obj x)) ≫
            ((e_inv.app ⟨b⟩).toFunctor.obj ((e_hom.app ⟨b⟩).toFunctor.obj x)).iso.hom =
            (((e_hom.app ⟨b⟩).toFunctor.obj x).iso.hom ≫
                ((e_hom.app ⟨b⟩).toFunctor.obj x).snd.iso.hom) ≫
              (k.app ⟨b⟩).toFunctor.map
                ((dE.inv.as.app ⟨b⟩).toNatTrans.app ((e_hom.app ⟨b⟩).toFunctor.obj x)) :=
          inv_sq (map_inv_hom f dF b _) (map_hom_inv k dE b _) (hd2_app b _)
        change (f.app ⟨b⟩).toFunctor.map
              (𝟙 _ ≫ (eF.inv.as.app ⟨b⟩).toNatTrans.app x ≫
                (dF.inv.as.app ⟨b⟩).toNatTrans.app ((e_hom.app ⟨b⟩).toFunctor.obj x) ≫ 𝟙 _) ≫
            ((e_inv.app ⟨b⟩).toFunctor.obj ((e_hom.app ⟨b⟩).toFunctor.obj x)).iso.hom =
          x.iso.hom ≫ (k.app ⟨b⟩).toFunctor.map
              (𝟙 _ ≫ (eE.inv.as.app ⟨b⟩).toNatTrans.app x ≫
                (dE.inv.as.app ⟨b⟩).toNatTrans.app ((e_hom.app ⟨b⟩).toFunctor.obj x) ≫ 𝟙 _)
        repeat erw [Category.id_comp]
        repeat erw [Category.comp_id]
        exact map_paste_sq (f.app ⟨b⟩).toFunctor (k.app ⟨b⟩).toFunctor h2e h2d
    -- Step 4: construct ε : e_inv ≫ e_hom ≅ 𝟙 S
    have hε_ex : ∃ ε : e_inv ≫ e_hom ≅ 𝟙 S, True := by
      let μF' : (e_inv ≫ e_hom) ≫ s1 ≅ 𝟙 S ≫ s1 :=
        α_ e_inv e_hom s1 ≪≫ whiskerLeftIso e_inv eF ≪≫ dF ≪≫ (λ_ s1).symm
      let μH' : (e_inv ≫ e_hom) ≫ s2 ≫ rH ≅ 𝟙 S ≫ s2 ≫ rH :=
        α_ e_inv e_hom (s2 ≫ rH) ≪≫ whiskerLeftIso e_inv eH ≪≫ dH ≪≫ (λ_ (s2 ≫ rH)).symm
      let μE' : (e_inv ≫ e_hom) ≫ s2 ≫ rE ≅ 𝟙 S ≫ s2 ≫ rE :=
        α_ e_inv e_hom (s2 ≫ rE) ≪≫ whiskerLeftIso e_inv eE ≪≫ dE ≪≫ (λ_ (s2 ≫ rE)).symm
      obtain ⟨ε, _, _⟩ := twoFibreProduct_S_iso_unique (e_inv ≫ e_hom) (𝟙 S) μF' μH' μE'
        (by
          intro b y
          change (f.app ⟨b⟩).toFunctor.map
                (𝟙 _ ≫ (eF.hom.as.app ⟨b⟩).toNatTrans.app ((e_inv.app ⟨b⟩).toFunctor.obj y) ≫
                  (dF.hom.as.app ⟨b⟩).toNatTrans.app y ≫ 𝟙 _) ≫ y.iso.hom =
            ((e_hom.app ⟨b⟩).toFunctor.obj ((e_inv.app ⟨b⟩).toFunctor.obj y)).iso.hom ≫
              (g.app ⟨b⟩).toFunctor.map
                (𝟙 _ ≫ (eH.hom.as.app ⟨b⟩).toNatTrans.app ((e_inv.app ⟨b⟩).toFunctor.obj y) ≫
                  (dH.hom.as.app ⟨b⟩).toNatTrans.app y ≫ 𝟙 _)
          repeat erw [Category.id_comp]
          repeat erw [Category.comp_id]
          exact map_paste_sq (f.app ⟨b⟩).toFunctor (g.app ⟨b⟩).toFunctor
            (he1_app b ((e_inv.app ⟨b⟩).toFunctor.obj y)).symm (hd1_app b y))
        (by
          intro b y
          have hhd : (g.app ⟨b⟩).toFunctor.map ((dH.hom.as.app ⟨b⟩).toNatTrans.app y) ≫
              y.snd.iso.hom =
              (((e_inv.app ⟨b⟩).toFunctor.obj y).fst.iso.inv ≫
                ((e_inv.app ⟨b⟩).toFunctor.obj y).iso.hom) ≫
                (k.app ⟨b⟩).toFunctor.map ((dE.hom.as.app ⟨b⟩).toNatTrans.app y) :=
            shift_inv_left ((e_inv.app ⟨b⟩).toFunctor.obj y).fst.iso.inv_hom_id
              (hd1_app b y) (hd2_app b y)
          change (g.app ⟨b⟩).toFunctor.map
                (𝟙 _ ≫ (eH.hom.as.app ⟨b⟩).toNatTrans.app ((e_inv.app ⟨b⟩).toFunctor.obj y) ≫
                  (dH.hom.as.app ⟨b⟩).toNatTrans.app y ≫ 𝟙 _) ≫ y.snd.iso.hom =
            ((e_hom.app ⟨b⟩).toFunctor.obj ((e_inv.app ⟨b⟩).toFunctor.obj y)).snd.iso.hom ≫
              (k.app ⟨b⟩).toFunctor.map
                (𝟙 _ ≫ (eE.hom.as.app ⟨b⟩).toNatTrans.app ((e_inv.app ⟨b⟩).toFunctor.obj y) ≫
                  (dE.hom.as.app ⟨b⟩).toNatTrans.app y ≫ 𝟙 _)
          repeat erw [Category.id_comp]
          repeat erw [Category.comp_id]
          exact map_paste_sq (g.app ⟨b⟩).toFunctor (k.app ⟨b⟩).toFunctor
            (he2_app b ((e_inv.app ⟨b⟩).toFunctor.obj y)).symm hhd)
      exact ⟨ε, trivial⟩
    obtain ⟨η, _⟩ := hη_ex
    obtain ⟨ε, _⟩ := hε_ex
    refine ⟨Bicategory.Equivalence.mkOfAdjointifyCounit η ε, eF, eH, eE, ?_, ?_, ?_⟩
    · ext ⟨b⟩ x
      change 𝟙 _ ≫ ((e_hom.app ⟨b⟩).toFunctor.obj x).iso.hom ≫ 𝟙 _ ≫ 𝟙 _ ≫
          (g.app ⟨b⟩).toFunctor.map ((eH.hom.as.app ⟨b⟩).toNatTrans.app x) =
        (f.app ⟨b⟩).toFunctor.map ((eF.hom.as.app ⟨b⟩).toNatTrans.app x) ≫
          𝟙 _ ≫ x.fst.iso.hom ≫ 𝟙 _
      repeat erw [Category.id_comp]
      repeat erw [Category.comp_id]
      exact he1_app b x
    · ext ⟨b⟩ x
      change 𝟙 _ ≫ 𝟙 _ ≫ ((e_hom.app ⟨b⟩).toFunctor.obj x).snd.iso.hom ≫ 𝟙 _ ≫ 𝟙 _ ≫
          (k.app ⟨b⟩).toFunctor.map ((eE.hom.as.app ⟨b⟩).toNatTrans.app x) =
        (g.app ⟨b⟩).toFunctor.map ((eH.hom.as.app ⟨b⟩).toNatTrans.app x) ≫
          𝟙 _ ≫ x.fst.iso.inv ≫ x.iso.hom
      repeat erw [Category.id_comp]
      exact he2_app b x
    · intro φ eF' eH' eE' ⟨hφ1, hφ2⟩
      have hφ1_app : ∀ (b : Cᵒᵖ) (x : Q.obj ⟨b⟩),
          ((φ.app ⟨b⟩).toFunctor.obj x).iso.hom ≫
              (g.app ⟨b⟩).toFunctor.map ((eH'.hom.as.app ⟨b⟩).toNatTrans.app x) =
            (f.app ⟨b⟩).toFunctor.map ((eF'.hom.as.app ⟨b⟩).toNatTrans.app x) ≫ x.fst.iso.hom := by
        intro b x
        have h := congrArg (fun t => (t.as.app ⟨b⟩).toNatTrans.app x) hφ1
        change 𝟙 _ ≫ ((φ.app ⟨b⟩).toFunctor.obj x).iso.hom ≫ 𝟙 _ ≫ 𝟙 _ ≫
            (g.app ⟨b⟩).toFunctor.map ((eH'.hom.as.app ⟨b⟩).toNatTrans.app x) =
          (f.app ⟨b⟩).toFunctor.map ((eF'.hom.as.app ⟨b⟩).toNatTrans.app x) ≫
            𝟙 _ ≫ x.fst.iso.hom ≫ 𝟙 _ at h
        repeat erw [Category.id_comp] at h
        repeat erw [Category.comp_id] at h
        exact h
      have hφ2_app : ∀ (b : Cᵒᵖ) (x : Q.obj ⟨b⟩),
          ((φ.app ⟨b⟩).toFunctor.obj x).snd.iso.hom ≫
              (k.app ⟨b⟩).toFunctor.map ((eE'.hom.as.app ⟨b⟩).toNatTrans.app x) =
            (g.app ⟨b⟩).toFunctor.map ((eH'.hom.as.app ⟨b⟩).toNatTrans.app x) ≫
              x.fst.iso.inv ≫ x.iso.hom := by
        intro b x
        have h := congrArg (fun t => (t.as.app ⟨b⟩).toNatTrans.app x) hφ2
        change 𝟙 _ ≫ 𝟙 _ ≫ ((φ.app ⟨b⟩).toFunctor.obj x).snd.iso.hom ≫ 𝟙 _ ≫ 𝟙 _ ≫
            (k.app ⟨b⟩).toFunctor.map ((eE'.hom.as.app ⟨b⟩).toNatTrans.app x) =
          (g.app ⟨b⟩).toFunctor.map ((eH'.hom.as.app ⟨b⟩).toNatTrans.app x) ≫
            𝟙 _ ≫ x.fst.iso.inv ≫ x.iso.hom at h
        repeat erw [Category.id_comp] at h
        exact h
      obtain ⟨ν, ⟨hνF, hνH, hνE⟩, hν_uniq⟩ :=
        twoFibreProduct_S_iso_unique e_hom φ (eF ≪≫ eF'.symm) (eH ≪≫ eH'.symm) (eE ≪≫ eE'.symm)
          (by
            intro b x
            change (f.app ⟨b⟩).toFunctor.map
                  ((eF.hom.as.app ⟨b⟩).toNatTrans.app x ≫ (eF'.inv.as.app ⟨b⟩).toNatTrans.app x) ≫
                ((φ.app ⟨b⟩).toFunctor.obj x).iso.hom =
              ((e_hom.app ⟨b⟩).toFunctor.obj x).iso.hom ≫ (g.app ⟨b⟩).toFunctor.map
                  ((eH.hom.as.app ⟨b⟩).toNatTrans.app x ≫ (eH'.inv.as.app ⟨b⟩).toNatTrans.app x)
            exact map_comp_inv_sq (f.app ⟨b⟩).toFunctor (g.app ⟨b⟩).toFunctor
              (map_inv_hom f eF' b x) (map_hom_inv g eH' b x)
              (he1_app b x) (hφ1_app b x))
          (by
            intro b x
            change (g.app ⟨b⟩).toFunctor.map
                  ((eH.hom.as.app ⟨b⟩).toNatTrans.app x ≫ (eH'.inv.as.app ⟨b⟩).toNatTrans.app x) ≫
                ((φ.app ⟨b⟩).toFunctor.obj x).snd.iso.hom =
              ((e_hom.app ⟨b⟩).toFunctor.obj x).snd.iso.hom ≫ (k.app ⟨b⟩).toFunctor.map
                  ((eE.hom.as.app ⟨b⟩).toNatTrans.app x ≫ (eE'.inv.as.app ⟨b⟩).toNatTrans.app x)
            exact map_comp_inv_sq (g.app ⟨b⟩).toFunctor (k.app ⟨b⟩).toFunctor
              (map_inv_hom g eH' b x) (map_hom_inv k eE' b x)
              (he2_app b x) (hφ2_app b x))
      refine ⟨ν, ⟨?_, ?_, ?_⟩, ?_⟩
      · change ν.hom ▷ s1 ≫ eF'.hom = eF.hom
        rw [hνF]
        exact cancel_comp_iso_hom eF' eF
      · change ν.hom ▷ (s2 ≫ rH) ≫ eH'.hom = eH.hom
        rw [hνH]
        exact cancel_comp_iso_hom eH' eH
      · change ν.hom ▷ (s2 ≫ rE) ≫ eE'.hom = eE.hom
        rw [hνE]
        exact cancel_comp_iso_hom eE' eE
      · intro ν' ⟨h1, h2, h3⟩
        let ν'' : e_hom ≅ φ := ν'
        exact hν_uniq ν'' ⟨
          cancel_comp_iso _ eF' eF h1,
          cancel_comp_iso _ eH' eH h2,
          cancel_comp_iso _ eE' eE h3⟩
  · -- Part (ii): Exchange `F ×_G H ≃ H ×_G F`
    let P := TauCeti.Stack.twoFiberProduct f g
    let P' := TauCeti.Stack.twoFiberProduct g f
    obtain ⟨s_hom, eH, eF, hs⟩ :=
      (twoFibreProduct_universal g f P).1
        (TauCeti.Stack.twoFiberProduct.snd f g) (TauCeti.Stack.twoFiberProduct.fst f g)
        (twoFibreProductComm.{v, w} f g).symm
    obtain ⟨s_inv, dF, dH, hd⟩ :=
      (twoFibreProduct_universal f g P').1
        (TauCeti.Stack.twoFiberProduct.snd g f) (TauCeti.Stack.twoFiberProduct.fst g f)
        (twoFibreProductComm.{v, w} g f).symm
    have hs_app : ∀ (b : Cᵒᵖ) (x : P.obj ⟨b⟩),
        (g.app ⟨b⟩).toFunctor.map ((eH.hom.as.app ⟨b⟩).toNatTrans.app x) ≫ x.iso.inv =
          ((s_hom.app ⟨b⟩).toFunctor.obj x).iso.hom ≫
            (f.app ⟨b⟩).toFunctor.map ((eF.hom.as.app ⟨b⟩).toNatTrans.app x) := by
      intro b x
      have h : (g.app ⟨b⟩).toFunctor.map ((eH.hom.as.app ⟨b⟩).toNatTrans.app x) ≫ x.iso.inv =
          𝟙 _ ≫ ((s_hom.app ⟨b⟩).toFunctor.obj x).iso.hom ≫ 𝟙 _ ≫
            (f.app ⟨b⟩).toFunctor.map ((eF.hom.as.app ⟨b⟩).toNatTrans.app x) :=
        congrArg (fun t => (t.as.app ⟨b⟩).toNatTrans.app x) hs
      simpa only [Category.id_comp] using h
    have hd_app : ∀ (b : Cᵒᵖ) (y : P'.obj ⟨b⟩),
        (f.app ⟨b⟩).toFunctor.map ((dF.hom.as.app ⟨b⟩).toNatTrans.app y) ≫ y.iso.inv =
          ((s_inv.app ⟨b⟩).toFunctor.obj y).iso.hom ≫
            (g.app ⟨b⟩).toFunctor.map ((dH.hom.as.app ⟨b⟩).toNatTrans.app y) := by
      intro b y
      have h : (f.app ⟨b⟩).toFunctor.map ((dF.hom.as.app ⟨b⟩).toNatTrans.app y) ≫ y.iso.inv =
          𝟙 _ ≫ ((s_inv.app ⟨b⟩).toFunctor.obj y).iso.hom ≫ 𝟙 _ ≫
            (g.app ⟨b⟩).toFunctor.map ((dH.hom.as.app ⟨b⟩).toNatTrans.app y) :=
        congrArg (fun t => (t.as.app ⟨b⟩).toNatTrans.app y) hd
      simpa only [Category.id_comp] using h
    have hη_ex : ∃ η : 𝟙 P ≅ s_hom ≫ s_inv, True := by
      let μF : 𝟙 P ≫ TauCeti.Stack.twoFiberProduct.fst f g ≅
          (s_hom ≫ s_inv) ≫ TauCeti.Stack.twoFiberProduct.fst f g :=
        λ_ (TauCeti.Stack.twoFiberProduct.fst f g) ≪≫ eF.symm ≪≫
          whiskerLeftIso s_hom dF.symm ≪≫ (α_ s_hom s_inv (TauCeti.Stack.twoFiberProduct.fst f g)).symm
      let μH : 𝟙 P ≫ TauCeti.Stack.twoFiberProduct.snd f g ≅
          (s_hom ≫ s_inv) ≫ TauCeti.Stack.twoFiberProduct.snd f g :=
        λ_ (TauCeti.Stack.twoFiberProduct.snd f g) ≪≫ eH.symm ≪≫
          whiskerLeftIso s_hom dH.symm ≪≫ (α_ s_hom s_inv (TauCeti.Stack.twoFiberProduct.snd f g)).symm
      have hcompat :
          μF.hom ▷ f ≫ (α_ (s_hom ≫ s_inv) (TauCeti.Stack.twoFiberProduct.fst f g) f).hom ≫
              (s_hom ≫ s_inv) ◁ (twoFibreProductComm f g).hom ≫
              (α_ (s_hom ≫ s_inv) (TauCeti.Stack.twoFiberProduct.snd f g) g).inv =
            (α_ (𝟙 P) (TauCeti.Stack.twoFiberProduct.fst f g) f).hom ≫ 𝟙 P ◁ (twoFibreProductComm f g).hom ≫
              (α_ (𝟙 P) (TauCeti.Stack.twoFiberProduct.snd f g) g).inv ≫ μH.hom ▷ g := by
        ext ⟨b⟩ x
        have h1_mid : ((s_hom.app ⟨b⟩).toFunctor.obj x).iso.inv ≫
            (g.app ⟨b⟩).toFunctor.map ((eH.hom.as.app ⟨b⟩).toNatTrans.app x) =
            (f.app ⟨b⟩).toFunctor.map ((eF.hom.as.app ⟨b⟩).toNatTrans.app x) ≫ x.iso.hom :=
          inv_sq ((s_hom.app ⟨b⟩).toFunctor.obj x).iso.inv_hom_id x.iso.inv_hom_id (hs_app b x).symm
        have h1' : (f.app ⟨b⟩).toFunctor.map ((eF.inv.as.app ⟨b⟩).toNatTrans.app x) ≫
            ((s_hom.app ⟨b⟩).toFunctor.obj x).iso.inv =
            x.iso.hom ≫ (g.app ⟨b⟩).toFunctor.map ((eH.inv.as.app ⟨b⟩).toNatTrans.app x) :=
          inv_sq (map_inv_hom f eF b x) (map_hom_inv g eH b x) h1_mid.symm
        have h2' : (f.app ⟨b⟩).toFunctor.map
              ((dF.inv.as.app ⟨b⟩).toNatTrans.app ((s_hom.app ⟨b⟩).toFunctor.obj x)) ≫
            ((s_inv.app ⟨b⟩).toFunctor.obj ((s_hom.app ⟨b⟩).toFunctor.obj x)).iso.hom =
            ((s_hom.app ⟨b⟩).toFunctor.obj x).iso.inv ≫
              (g.app ⟨b⟩).toFunctor.map
                ((dH.inv.as.app ⟨b⟩).toNatTrans.app ((s_hom.app ⟨b⟩).toFunctor.obj x)) :=
          inv_sq (map_inv_hom f dF b _) (map_hom_inv g dH b _) (hd_app b _)
        change (f.app ⟨b⟩).toFunctor.map
              (𝟙 _ ≫ (eF.inv.as.app ⟨b⟩).toNatTrans.app x ≫
                (dF.inv.as.app ⟨b⟩).toNatTrans.app ((s_hom.app ⟨b⟩).toFunctor.obj x) ≫ 𝟙 _) ≫
            𝟙 _ ≫ ((s_inv.app ⟨b⟩).toFunctor.obj ((s_hom.app ⟨b⟩).toFunctor.obj x)).iso.hom ≫ 𝟙 _ =
          𝟙 _ ≫ x.iso.hom ≫ 𝟙 _ ≫ (g.app ⟨b⟩).toFunctor.map
              (𝟙 _ ≫ (eH.inv.as.app ⟨b⟩).toNatTrans.app x ≫
                (dH.inv.as.app ⟨b⟩).toNatTrans.app ((s_hom.app ⟨b⟩).toFunctor.obj x) ≫ 𝟙 _)
        repeat erw [Category.id_comp]
        repeat erw [Category.comp_id]
        exact map_paste_sq (f.app ⟨b⟩).toFunctor (g.app ⟨b⟩).toFunctor h1' h2'
      obtain ⟨η, _, _⟩ := twoFibreProduct_iso_unique f g (𝟙 P) (s_hom ≫ s_inv) μF μH hcompat
      exact ⟨η, trivial⟩
    have hε_ex : ∃ ε : s_inv ≫ s_hom ≅ 𝟙 P', True := by
      let μH' : (s_inv ≫ s_hom) ≫ TauCeti.Stack.twoFiberProduct.fst g f ≅
          𝟙 P' ≫ TauCeti.Stack.twoFiberProduct.fst g f :=
        α_ s_inv s_hom (TauCeti.Stack.twoFiberProduct.fst g f) ≪≫
          whiskerLeftIso s_inv eH ≪≫ dH ≪≫ (λ_ (TauCeti.Stack.twoFiberProduct.fst g f)).symm
      let μF' : (s_inv ≫ s_hom) ≫ TauCeti.Stack.twoFiberProduct.snd g f ≅
          𝟙 P' ≫ TauCeti.Stack.twoFiberProduct.snd g f :=
        α_ s_inv s_hom (TauCeti.Stack.twoFiberProduct.snd g f) ≪≫
          whiskerLeftIso s_inv eF ≪≫ dF ≪≫ (λ_ (TauCeti.Stack.twoFiberProduct.snd g f)).symm
      have hcompat :
          μH'.hom ▷ g ≫ (α_ (𝟙 P') (TauCeti.Stack.twoFiberProduct.fst g f) g).hom ≫
              𝟙 P' ◁ (twoFibreProductComm g f).hom ≫
              (α_ (𝟙 P') (TauCeti.Stack.twoFiberProduct.snd g f) f).inv =
            (α_ (s_inv ≫ s_hom) (TauCeti.Stack.twoFiberProduct.fst g f) g).hom ≫
              (s_inv ≫ s_hom) ◁ (twoFibreProductComm g f).hom ≫
              (α_ (s_inv ≫ s_hom) (TauCeti.Stack.twoFiberProduct.snd g f) f).inv ≫ μF'.hom ▷ f := by
        ext ⟨b⟩ y
        have h1 := hs_app b ((s_inv.app ⟨b⟩).toFunctor.obj y)
        have h2 := hd_app b y
        change (g.app ⟨b⟩).toFunctor.map
              (𝟙 _ ≫ (eH.hom.as.app ⟨b⟩).toNatTrans.app ((s_inv.app ⟨b⟩).toFunctor.obj y) ≫
                (dH.hom.as.app ⟨b⟩).toNatTrans.app y ≫ 𝟙 _) ≫
            𝟙 _ ≫ y.iso.hom ≫ 𝟙 _ =
          𝟙 _ ≫ ((s_hom.app ⟨b⟩).toFunctor.obj ((s_inv.app ⟨b⟩).toFunctor.obj y)).iso.hom ≫ 𝟙 _ ≫
            (f.app ⟨b⟩).toFunctor.map
              (𝟙 _ ≫ (eF.hom.as.app ⟨b⟩).toNatTrans.app ((s_inv.app ⟨b⟩).toFunctor.obj y) ≫
                (dF.hom.as.app ⟨b⟩).toNatTrans.app y ≫ 𝟙 _)
        repeat erw [Category.id_comp]
        repeat erw [Category.comp_id]
        have h2' : (g.app ⟨b⟩).toFunctor.map ((dH.hom.as.app ⟨b⟩).toNatTrans.app y) ≫ y.iso.hom =
            ((s_inv.app ⟨b⟩).toFunctor.obj y).iso.inv ≫
              (f.app ⟨b⟩).toFunctor.map ((dF.hom.as.app ⟨b⟩).toNatTrans.app y) :=
          (inv_sq ((s_inv.app ⟨b⟩).toFunctor.obj y).iso.inv_hom_id y.iso.inv_hom_id h2.symm).symm
        exact map_paste_sq (g.app ⟨b⟩).toFunctor (f.app ⟨b⟩).toFunctor h1 h2'
      obtain ⟨ε, _, _⟩ := twoFibreProduct_iso_unique g f (s_inv ≫ s_hom) (𝟙 P') μH' μF' hcompat
      exact ⟨ε, trivial⟩
    obtain ⟨η, _⟩ := hη_ex
    obtain ⟨ε, _⟩ := hε_ex
    refine ⟨Bicategory.Equivalence.mkOfAdjointifyCounit η ε, eH, eF, hs.symm, ?_⟩
    intro φ eH' eF' hφ
    have hcompat :
        (eH ≪≫ eH'.symm).hom ▷ g ≫ (α_ φ (TauCeti.Stack.twoFiberProduct.fst g f) g).hom ≫
            φ ◁ (twoFibreProductComm g f).hom ≫ (α_ φ (TauCeti.Stack.twoFiberProduct.snd g f) f).inv =
          (α_ s_hom (TauCeti.Stack.twoFiberProduct.fst g f) g).hom ≫ s_hom ◁ (twoFibreProductComm g f).hom ≫
            (α_ s_hom (TauCeti.Stack.twoFiberProduct.snd g f) f).inv ≫ (eF ≪≫ eF'.symm).hom ▷ f := by
      ext ⟨b⟩ x
      have h2 : ((φ.app ⟨b⟩).toFunctor.obj x).iso.hom ≫
          (f.app ⟨b⟩).toFunctor.map ((eF'.hom.as.app ⟨b⟩).toNatTrans.app x) =
          (g.app ⟨b⟩).toFunctor.map ((eH'.hom.as.app ⟨b⟩).toNatTrans.app x) ≫ x.iso.inv := by
        have h := congrArg (fun t => (t.as.app ⟨b⟩).toNatTrans.app x) hφ
        change 𝟙 _ ≫ ((φ.app ⟨b⟩).toFunctor.obj x).iso.hom ≫ 𝟙 _ ≫
            (f.app ⟨b⟩).toFunctor.map ((eF'.hom.as.app ⟨b⟩).toNatTrans.app x) =
            (g.app ⟨b⟩).toFunctor.map ((eH'.hom.as.app ⟨b⟩).toNatTrans.app x) ≫ x.iso.inv at h
        simpa only [Category.id_comp] using h
      change (g.app ⟨b⟩).toFunctor.map
            ((eH.hom.as.app ⟨b⟩).toNatTrans.app x ≫ (eH'.inv.as.app ⟨b⟩).toNatTrans.app x) ≫
          𝟙 _ ≫ ((φ.app ⟨b⟩).toFunctor.obj x).iso.hom ≫ 𝟙 _ =
        𝟙 _ ≫ ((s_hom.app ⟨b⟩).toFunctor.obj x).iso.hom ≫ 𝟙 _ ≫
          (f.app ⟨b⟩).toFunctor.map
            ((eF.hom.as.app ⟨b⟩).toNatTrans.app x ≫ (eF'.inv.as.app ⟨b⟩).toNatTrans.app x)
      simp only [Category.id_comp]
      erw [Category.comp_id]
      exact map_comp_inv_sq (g.app ⟨b⟩).toFunctor (f.app ⟨b⟩).toFunctor
        (map_inv_hom g eH' b x) (map_hom_inv f eF' b x) (hs_app b x).symm h2
    obtain ⟨ν, ⟨hνH, hνF⟩, hν_uniq⟩ :=
      twoFibreProduct_iso_unique g f s_hom φ (eH ≪≫ eH'.symm) (eF ≪≫ eF'.symm) hcompat
    clear hcompat
    refine ⟨ν, ⟨?_, ?_⟩, ?_⟩
    · change ν.hom ▷ TauCeti.Stack.twoFiberProduct.fst g f ≫ eH'.hom = eH.hom
      rw [hνH]
      exact cancel_comp_iso_hom eH' eH
    · change ν.hom ▷ TauCeti.Stack.twoFiberProduct.snd g f ≫ eF'.hom = eF.hom
      rw [hνF]
      exact cancel_comp_iso_hom eF' eF
    · intro ν'
      rintro ⟨h1, h2⟩
      exact hν_uniq ν' ⟨
        cancel_comp_iso _ eH' eH h1,
        cancel_comp_iso _ eF' eF h2⟩

end

end HodgeAtoms.Stack
