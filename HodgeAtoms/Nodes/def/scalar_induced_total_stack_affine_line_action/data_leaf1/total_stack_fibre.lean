module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete

public import HodgeAtoms.Nodes.def.stack_layer.slice_extension.effective_descent.cartesian_lift_comp_iota_map

@[expose] public section

/-!
# The total stack of a stack on the big flat site

For `X : Stk` and a pseudofunctor `P` on `(X_fl)ᵒᵖ = (∫ᶜ X)ᵒᵖ`, the total stack `∫P` sends `S`
to the category of pairs `(x, p)`, `x ∈ X(S)`, `p ∈ P(S, x)`; a morphism `(x, p) ⟶ (x', p')`
is a pair `(k : x ⟶ x', p ⟶ (ι k)^* p')` (Mathlib's `CoGrothendieck` of `P` restricted to the
fibre `X(S)` along `ι`). Restriction along `g : S' ⟶ S` sends `(x, p)` to `(g^* x, c_x^* p)`,
where `c_x : (S', g^*x) ⟶ (S, x)` is the cartesian lift of `g` (Mathlib `cartesianLift`).
-/


open CategoryTheory Opposite Bicategory
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (ι cartesianLift)

namespace HodgeAtoms.Stack

universe v₀ u₀ v u vP uP

variable {C : Type u₀} [Category.{v₀} C]
  (X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v, u})
  (P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{vP, uP})

variable {X P}

/-- The composition isomorphism `(f ≫ g)^* ≅ f^* ∘ g^*` of `P`. -/
abbrev pbComp {a c d : Pseudofunctor.CoGrothendieck X} (f : a ⟶ c) (g : c ⟶ d)
    (p : P.obj ⟨op d⟩) : (P.map (f ≫ g).op.toLoc).toFunctor.obj p ≅
      (P.map f.op.toLoc).toFunctor.obj ((P.map g.op.toLoc).toFunctor.obj p) :=
  (Cat.Hom.toNatIso (P.mapComp g.op.toLoc f.op.toLoc)).app p

/-- The unit isomorphism `𝟙^* ≅ id` of `P`. -/
abbrev pbId (a : Pseudofunctor.CoGrothendieck X) (p : P.obj ⟨op a⟩) :
    (P.map (𝟙 a).op.toLoc).toFunctor.obj p ≅ p :=
  (Cat.Hom.toNatIso (P.mapId ⟨op a⟩)).app p

/-- Transport along an equality of morphisms of `X_fl`. -/
abbrev pbEq {a c : Pseudofunctor.CoGrothendieck X} {f f' : a ⟶ c} (h : f = f')
    (p : P.obj ⟨op c⟩) : (P.map f.op.toLoc).toFunctor.obj p ⟶ (P.map f'.op.toLoc).toFunctor.obj p :=
  eqToHom (by rw [h])

attribute [local simp] PrelaxFunctor.map₂_eqToHom Strict.leftUnitor_eqToIso
  Strict.rightUnitor_eqToIso Strict.associator_eqToIso



lemma cart_id (S : C) (x : X.obj ⟨op S⟩) :
    cartesianLift (F := X) x (𝟙 S) =
      (ι X S).map ((Cat.Hom.toNatIso (X.mapId ⟨op S⟩)).hom.app x) := by
  dsimp only [cartesianLift, ι]
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ (by simp) ?_
  simp [← Cat.Hom₂.comp_app]

lemma ι_mapId_inv_cart (S : C) (x : X.obj ⟨op S⟩) :
    (ι X S).map ((Cat.Hom.toNatIso (X.mapId ⟨op S⟩)).inv.app x) ≫
      cartesianLift (F := X) x (𝟙 S) = 𝟙 _ := by
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ (Category.comp_id _) ?_
  change ((X.mapId ⟨op S⟩).inv.toNatTrans.app x ≫ (X.mapId ⟨op S⟩).inv.toNatTrans.app _) ≫
    (X.map (𝟙 S).op.toLoc).toFunctor.map (𝟙 _) ≫
    (X.mapComp (𝟙 S).op.toLoc (𝟙 S).op.toLoc).inv.toNatTrans.app x = _
  simp [X.mapComp_id_left_inv_app]
  erw [← (X.mapId ⟨op S⟩).inv.toNatTrans.naturality_assoc]
  simp
  rfl

lemma cart_comp {S₂ S₁ S₀ : C} (g : S₁ ⟶ S₀) (h : S₂ ⟶ S₁) (x : X.obj ⟨op S₀⟩) :
    cartesianLift (F := X) x (h ≫ g) = (ι X S₂).map
      ((Cat.Hom.toNatIso (X.mapComp g.op.toLoc h.op.toLoc)).hom.app x) ≫
        cartesianLift (F := X) ((X.map g.op.toLoc).toFunctor.obj x) h ≫
          cartesianLift (F := X) x g := by
  dsimp only [cartesianLift, ι]
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ (by simp) ?_
  simp [X.mapComp_id_right_inv_app, ← Cat.Hom₂.comp_app]

variable (P)

set_option hygiene false in
local notation "Fibre(" T ")" => Pseudofunctor.CoGrothendieck ((ι X T).op.toPseudofunctor.comp P)

@[blueprint "HodgeAtoms.Stack.totalStackMapObj"]
def totalStackMapObj {S' S : C} (g : S' ⟶ S) (e : Fibre(S)) : Fibre(S') :=
  ⟨(X.map g.op.toLoc).toFunctor.obj e.base,
    (P.map (cartesianLift (F := X) e.base g).op.toLoc).toFunctor.obj e.fiber⟩

def totalStackMapHom {S' S : C} (g : S' ⟶ S) {e e' : Fibre(S)} (k : e ⟶ e') :
    totalStackMapObj P g e ⟶ totalStackMapObj P g e' where
  base := (X.map g.op.toLoc).toFunctor.map k.base
  fiber :=
    (P.map (cartesianLift (F := X) e.base g).op.toLoc).toFunctor.map k.fiber ≫
      (pbComp (cartesianLift (F := X) e.base g) ((ι X S).map k.base) e'.fiber).inv ≫
      pbEq (cartesianLift_comp_ι_map g k.base) e'.fiber ≫
      (pbComp ((ι X S').map ((X.map g.op.toLoc).toFunctor.map k.base))
        (cartesianLift (F := X) e'.base g)
        e'.fiber).hom

end HodgeAtoms.Stack
