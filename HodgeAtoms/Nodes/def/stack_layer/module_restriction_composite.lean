module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pushforward

public noncomputable section

open CategoryTheory Opposite

universe u

namespace HodgeAtoms.Stack

/-- Restricting a module twice is restricting it along an isomorphic composite, when the
ring maps agree. -/
@[blueprint "module_restriction_composite_iso"]
def modulePushforwardCompIso {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {F : C ⥤ D} {G : D ⥤ E} {H : C ⥤ E} (α : H ≅ F ⋙ G) {R : Eᵒᵖ ⥤ RingCat.{u}}
    {S : Dᵒᵖ ⥤ RingCat.{u}} {U : Cᵒᵖ ⥤ RingCat.{u}} (φ : S ⟶ G.op ⋙ R) (ψ : U ⟶ F.op ⋙ S)
    (χ : U ⟶ H.op ⋙ R)
    (hhom : ∀ (W : Cᵒᵖ) (r : U.obj W),
      R.map (α.hom.app W.unop).op (φ.app (op (F.obj W.unop)) (ψ.app W r)) = χ.app W r)
    (hinv : ∀ (W : Cᵒᵖ) (r : U.obj W),
      R.map (α.inv.app W.unop).op (χ.app W r) = φ.app (op (F.obj W.unop)) (ψ.app W r))
    (N : PresheafOfModules.{u} R) :
    (PresheafOfModules.pushforward ψ).obj ((PresheafOfModules.pushforward φ).obj N) ≅
      (PresheafOfModules.pushforward χ).obj N where
  hom := PresheafOfModules.homMk (Functor.whiskerRight (NatTrans.op α.hom) N.presheaf)
    (fun W r x => by
      refine (N.map_smul (α.hom.app W.unop).op _ _).trans ?_
      exact congrArg (fun t => t • N.map (α.hom.app W.unop).op _) (hhom W r))
  inv := PresheafOfModules.homMk (Functor.whiskerRight (NatTrans.op α.inv) N.presheaf)
    (fun W r x => by
      refine (N.map_smul (α.inv.app W.unop).op _ _).trans ?_
      exact congrArg (fun t => t • N.map (α.inv.app W.unop).op _) (hinv W r))
  hom_inv_id := by
    apply (PresheafOfModules.toPresheaf _).map_injective
    change Functor.whiskerRight (NatTrans.op α.hom) N.presheaf ≫
      Functor.whiskerRight (NatTrans.op α.inv) N.presheaf = 𝟙 _
    rw [← Functor.whiskerRight_comp, ← NatTrans.op_comp, α.inv_hom_id]
    ext W x
    simp
  inv_hom_id := by
    apply (PresheafOfModules.toPresheaf _).map_injective
    change Functor.whiskerRight (NatTrans.op α.inv) N.presheaf ≫
      Functor.whiskerRight (NatTrans.op α.hom) N.presheaf = 𝟙 _
    rw [← Functor.whiskerRight_comp, ← NatTrans.op_comp, α.hom_inv_id]
    ext W x
    simp

/-- The comparison of the two restrictions acts on sections by restriction along the natural
isomorphism of functors. -/
@[blueprint "module_restriction_composite_iso_hom_app"]
lemma modulePushforwardCompIso_hom_app_apply {C D E : Type*} [Category* C] [Category* D]
    [Category* E] {F : C ⥤ D} {G : D ⥤ E} {H : C ⥤ E} (α : H ≅ F ⋙ G) {R : Eᵒᵖ ⥤ RingCat.{u}}
    {S : Dᵒᵖ ⥤ RingCat.{u}} {U : Cᵒᵖ ⥤ RingCat.{u}} (φ : S ⟶ G.op ⋙ R) (ψ : U ⟶ F.op ⋙ S)
    (χ : U ⟶ H.op ⋙ R)
    (hhom : ∀ (W : Cᵒᵖ) (r : U.obj W),
      R.map (α.hom.app W.unop).op (φ.app (op (F.obj W.unop)) (ψ.app W r)) = χ.app W r)
    (hinv : ∀ (W : Cᵒᵖ) (r : U.obj W),
      R.map (α.inv.app W.unop).op (χ.app W r) = φ.app (op (F.obj W.unop)) (ψ.app W r))
    (N : PresheafOfModules.{u} R) (W : Cᵒᵖ) (x : N.obj (op (G.obj (F.obj W.unop)))) :
    (modulePushforwardCompIso α φ ψ χ hhom hinv N).hom.app W x =
      N.presheaf.map (α.hom.app W.unop).op x :=
  (rfl)

/-- Restriction of a presheaf of modules along a functor, as restriction along the identity map
of rings. -/
@[blueprint "module_restriction_functor_iso"]
def modulePushforwardZeroIso {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    (R : Dᵒᵖ ⥤ RingCat.{u}) (P : PresheafOfModules.{u} R) :
    (PresheafOfModules.pushforward₀ F R).obj P ≅
      (PresheafOfModules.pushforward (F := F) (𝟙 (F.op ⋙ R))).obj P :=
  Iso.refl _

/-- Restriction of a presheaf of modules along the identity functor changes nothing. -/
@[blueprint "module_restriction_identity_iso"]
def modulePushforwardIdIso {C : Type*} [Category* C] (R : Cᵒᵖ ⥤ RingCat.{u})
    (P : PresheafOfModules.{u} R) :
    (PresheafOfModules.pushforward (F := 𝟭 C) (S := R) (𝟙 R)).obj P ≅ P :=
  Iso.refl _

end HodgeAtoms.Stack
