module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Stack.Basic
public import Mathlib.CategoryTheory.Core
public import Mathlib.CategoryTheory.Bicategory.Functor.Cat.ObjectProperty
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families

/-!
# The pseudofunctor of genus-zero marked prestable curve families

For a natural number `n`, the pseudofunctor on all schemes (over `ℤ`, no base field) sending a
scheme `T` to the groupoid of genus-zero `n`-marked prestable curve families over `T` with
algebraic-space total spaces (`Stack.MarkedCurveFamily`, the owner's middle form) and their
isomorphisms; restriction along `h : T' ⟶ T` is base change (`MarkedCurveFamily.pullback`), with
the canonical comparison isomorphisms of fibre products of presheaves.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms

namespace Stack

universe u

/-- The functor of points of a morphism of schemes, as a morphism of presheaves. -/
local notation "Y⟪" f "⟫" => InducedCategory.Hom.hom (AlgSpace.ofScheme.map f)









set_option maxHeartbeats 400000 in
/-- The pseudofunctor on all schemes sending `T` to the groupoid of `n`-marked prestable curve
families over `T` (any genus) and their isomorphisms, with restriction by base change. -/
def markedCurveFamiliesAnyGenus (n : ℕ) :
    Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat.{u + 1, u + 1} := by
  have hE : ∀ {A B : Scheme.{u}} (k₁ k₂ : B ⟶ A) (e : k₁ = k₂) (X : Core (MarkedCurveFamily A n))
      (h' : ((MarkedCurveFamily.pullbackFunctor k₁ n).core).obj X =
        ((MarkedCurveFamily.pullbackFunctor k₂ n).core).obj X),
      (eqToHom h').iso.hom.1.left.hom = pullback.lift (pullback.fst X.of.space.hom.hom Y⟪k₁⟫)
        (pullback.snd X.of.space.hom.hom Y⟪k₁⟫) (by subst e; exact pullback.condition) := by
    intro A B k₁ k₂ e X h'
    subst e
    simp only [eqToHom_refl]
    exact (pullback.lift_fst_snd _ _).symm
  have keyA : ∀ {C Z A B D : SchemePresheaf.{u}} (π : C ⟶ Z) (ka : A ⟶ Z) (kb : B ⟶ A)
      (kc : D ⟶ B) (kba : B ⟶ Z) (kcb : D ⟶ A) (k₁ k₂ : D ⟶ Z) (hba : kba = kb ≫ ka)
      (hcb : kcb = kc ≫ kb) (h₁ : k₁ = kc ≫ kba) (h₂ : k₂ = kcb ≫ ka),
      pullback.lift (pullback.lift (pullback.fst π k₁) (pullback.snd π k₁ ≫ kc)
          (by rw [pullback.condition, h₁, Category.assoc])) (pullback.snd π k₁)
          (pullback.lift_snd _ _ _) ≫
        pullback.map (pullback.snd π kba) kc (pullback.snd (pullback.snd π ka) kb) kc
          (pullback.lift (pullback.lift (pullback.fst π kba) (pullback.snd π kba ≫ kb)
            (by rw [pullback.condition, hba, Category.assoc])) (pullback.snd π kba)
            (pullback.lift_snd _ _ _)) (𝟙 _) (𝟙 _)
          (by rw [Category.comp_id, pullback.lift_snd]) (by simp) ≫
        pullback.lift (pullback.fst (pullback.snd (pullback.snd π ka) kb) kc ≫
            pullback.fst (pullback.snd π ka) kb) (pullback.snd (pullback.snd (pullback.snd π ka) kb) kc)
          (by rw [Category.assoc, pullback.condition, ← Category.assoc, pullback.condition,
            hcb, Category.assoc]) ≫
        pullback.lift (pullback.fst (pullback.snd π ka) kcb ≫ pullback.fst π ka)
          (pullback.snd (pullback.snd π ka) kcb)
          (by rw [Category.assoc, pullback.condition, ← Category.assoc, pullback.condition,
            h₂, Category.assoc]) =
        pullback.lift (f := π) (g := k₂) (pullback.fst π k₁) (pullback.snd π k₁)
          (by rw [pullback.condition, h₁, h₂, hba, hcb]; simp) := by
    intro C Z A B D π ka kb kc kba kcb k₁ k₂ hba hcb h₁ h₂
    apply pullback.hom_ext <;> simp
  have assoc : ∀ {b₀ b₁ b₂ b₃ : Scheme.{u}ᵒᵖ} (f : b₀ ⟶ b₁) (g : b₁ ⟶ b₂) (h : b₂ ⟶ b₃)
      (X : Core (MarkedCurveFamily b₀.unop n)) (e : _),
      (Core.isoMk ((MarkedCurveFamily.pullbackCompIso (f ≫ g).unop h.unop n).app X.of)).hom ≫
        (MarkedCurveFamily.pullbackFunctor h.unop n).core.map
          (Core.isoMk ((MarkedCurveFamily.pullbackCompIso f.unop g.unop n).app X.of)).hom ≫
        (Core.isoMk ((MarkedCurveFamily.pullbackCompIso g.unop h.unop n).app
          ((MarkedCurveFamily.pullbackFunctor f.unop n).core.obj X).of)).inv ≫
        (Core.isoMk ((MarkedCurveFamily.pullbackCompIso f.unop (g ≫ h).unop n).app X.of)).inv =
        eqToHom e := by
    intro b₀ b₁ b₂ b₃ f g h X e
    apply Core.hom_ext
    simp only [CategoryTheory.coreCategory_comp_iso, Iso.trans_hom, Core.isoMk_hom_iso,
      Iso.app_hom]
    apply MarkedCurveFamily.hom_ext
    simp only [MarkedCurveFamily.comp_left_hom]
    have hk : (f ≫ g ≫ h).unop = ((f ≫ g) ≫ h).unop := by simp
    rw [hE _ _ hk.symm X e]
    exact keyA X.of.space.hom.hom Y⟪f.unop⟫ Y⟪g.unop⟫ Y⟪h.unop⟫ Y⟪(f ≫ g).unop⟫ Y⟪(g ≫ h).unop⟫
      Y⟪((f ≫ g) ≫ h).unop⟫ Y⟪(f ≫ g ≫ h).unop⟫ (ofScheme_map_comp_hom _ _)
      (ofScheme_map_comp_hom _ _) (ofScheme_map_comp_hom _ _) (ofScheme_map_comp_hom _ _)
  have keyL : ∀ {C Z B : SchemePresheaf.{u}} (π : C ⟶ Z) (kid : Z ⟶ Z) (ka k : B ⟶ Z)
      (hid : kid = 𝟙 Z) (hk : k = ka ≫ kid),
      pullback.lift (pullback.lift (pullback.fst π k) (pullback.snd π k ≫ ka)
          (by rw [pullback.condition, hk, Category.assoc])) (pullback.snd π k)
          (pullback.lift_snd _ _ _) ≫
        pullback.map (pullback.snd π kid) ka π ka (pullback.fst π kid) (𝟙 _) (𝟙 _)
          (by subst hid; exact pullback.condition.symm)
          (by simp) =
        pullback.lift (f := π) (g := ka) (pullback.fst π k) (pullback.snd π k)
          (by rw [pullback.condition, hk, hid, Category.comp_id]) := by
    intro C Z B π kid ka k hid hk
    apply pullback.hom_ext <;> simp
  have keyR : ∀ {C Z B : SchemePresheaf.{u}} (π : C ⟶ Z) (ka k : B ⟶ Z) (kid : B ⟶ B)
      (hid : kid = 𝟙 B) (hk : k = kid ≫ ka),
      pullback.lift (pullback.lift (pullback.fst π k) (pullback.snd π k ≫ kid)
          (by rw [pullback.condition, hk, Category.assoc])) (pullback.snd π k)
          (pullback.lift_snd _ _ _) ≫ pullback.fst (pullback.snd π ka) kid =
        pullback.lift (f := π) (g := ka) (pullback.fst π k) (pullback.snd π k)
          (by rw [pullback.condition, hk, hid, Category.id_comp]) := by
    intro C Z B π ka k kid hid hk
    subst hid
    apply pullback.hom_ext <;> simp
  have leftU : ∀ {b₀ b₁ : Scheme.{u}ᵒᵖ} (f : b₀ ⟶ b₁) (X : Core (MarkedCurveFamily b₀.unop n))
      (e : _),
      (Core.isoMk ((MarkedCurveFamily.pullbackCompIso (𝟙 b₀).unop f.unop n).app X.of)).hom ≫
        (MarkedCurveFamily.pullbackFunctor f.unop n).core.map
          (Core.isoMk ((MarkedCurveFamily.pullbackIdIso b₀.unop n).app X.of)).hom =
        eqToHom e := by
    intro b₀ b₁ f X e
    apply Core.hom_ext
    apply MarkedCurveFamily.hom_ext
    have hk : (𝟙 b₀ ≫ f).unop = f.unop := by simp
    rw [hE _ _ hk X e]
    exact keyL X.of.space.hom.hom Y⟪(𝟙 b₀).unop⟫ Y⟪f.unop⟫ Y⟪(𝟙 b₀ ≫ f).unop⟫
      (by rw [unop_id, CategoryTheory.Functor.map_id]; rfl) (ofScheme_map_comp_hom _ _)
  have rightU : ∀ {b₀ b₁ : Scheme.{u}ᵒᵖ} (f : b₀ ⟶ b₁) (X : Core (MarkedCurveFamily b₀.unop n))
      (e : _),
      (Core.isoMk ((MarkedCurveFamily.pullbackCompIso f.unop (𝟙 b₁).unop n).app X.of)).hom ≫
        (Core.isoMk ((MarkedCurveFamily.pullbackIdIso b₁.unop n).app
          ((MarkedCurveFamily.pullbackFunctor f.unop n).core.obj X).of)).hom =
        eqToHom e := by
    intro b₀ b₁ f X e
    apply Core.hom_ext
    simp only [CategoryTheory.coreCategory_comp_iso, Iso.trans_hom, Core.isoMk_hom_iso,
      Iso.app_hom]
    apply MarkedCurveFamily.hom_ext
    simp only [MarkedCurveFamily.comp_left_hom]
    have hk : (f ≫ 𝟙 b₁).unop = f.unop := by simp
    rw [hE _ _ hk X e]
    exact keyR X.of.space.hom.hom Y⟪f.unop⟫ Y⟪(f ≫ 𝟙 b₁).unop⟫ Y⟪(𝟙 b₁).unop⟫
      (by rw [unop_id, CategoryTheory.Functor.map_id]; rfl) (ofScheme_map_comp_hom _ _)
  exact LocallyDiscrete.mkPseudofunctor
    (fun T => Cat.of (Core (MarkedCurveFamily T.unop n)))
    (fun a => (MarkedCurveFamily.pullbackFunctor a.unop n).core.toCatHom)
    (fun T => Cat.Hom.isoMk (NatIso.ofComponents
      (fun X => Core.isoMk ((MarkedCurveFamily.pullbackIdIso T.unop n).app X.of))
      (fun f => Core.hom_ext (by simp))))
    (fun f g => Cat.Hom.isoMk (NatIso.ofComponents
      (fun X => Core.isoMk ((MarkedCurveFamily.pullbackCompIso f.unop g.unop n).app X.of))
      (fun φ => Core.hom_ext (by simp))))
    (by
      intro _ _ _ _ f g h
      apply Cat.Hom₂.ext
      ext X
      simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app, Cat.eqToHom_app,
        Cat.associator_hom_app, Cat.Hom.isoMk_hom, Cat.Hom.isoMk_inv,
        NatTrans.toCatHom₂_toNatTrans, Functor.toCatHom_toFunctor, eqToHom_refl,
        Category.id_comp]
      simp only [NatIso.ofComponents_hom_app, NatIso.ofComponents_inv_app]
      exact assoc f g h X _)
    (by
      intro _ _ f
      apply Cat.Hom₂.ext
      ext X
      simp only [Cat.Hom₂.comp_app, Cat.whiskerRight_app, Cat.eqToHom_app,
        Cat.leftUnitor_hom_app, Cat.Hom.isoMk_hom, NatTrans.toCatHom₂_toNatTrans,
        Functor.toCatHom_toFunctor, eqToHom_refl, Category.comp_id]
      simp only [NatIso.ofComponents_hom_app]
      exact leftU f X _)
    (by
      intro _ _ f
      apply Cat.Hom₂.ext
      ext X
      simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.eqToHom_app,
        Cat.rightUnitor_hom_app, Cat.Hom.isoMk_hom, NatTrans.toCatHom₂_toNatTrans,
        Functor.toCatHom_toFunctor, eqToHom_refl, Category.comp_id]
      simp only [NatIso.ofComponents_hom_app]
      exact rightU f X _)



end Stack

end HodgeAtoms
