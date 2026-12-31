module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift
public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

/-!
# The strong-transformation laws for the universe lift of a strong transformation

For pseudofunctors `F G : B ⥤ᵖ Cat.{v, u}` from any bicategory `B` and a strong transformation
`η : F ⟶ G`, the components `catULift.map (η.app a)` and the naturality isomorphisms
`catULift.mapComp⁻¹ ≪≫ catULift.map₂Iso (η.naturality f) ≪≫ catULift.mapComp` satisfy the three laws
of a strong transformation `F.comp catULift ⟶ G.comp catULift`.
-/

@[expose] public section

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w v u w₁ v₁ u₁

/-- The whiskered components `catULift.map (η.app a)` and naturality isomorphisms
`catULift.mapComp⁻¹ ≪≫ catULift.map₂Iso (η.naturality f) ≪≫ catULift.mapComp` of a strong
transformation `η : F ⟶ G` of pseudofunctors `B ⥤ᵖ Cat.{v, u}` satisfy the three laws of a strong
transformation `F.comp catULift ⟶ G.comp catULift`. -/
@[blueprint "def.stack_layer.cat_universe_lift_strong_trans_laws"]
theorem catULift_strongTrans_laws {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {F G : B ⥤ᵖ Cat.{v, u}} (η : F ⟶ G) :
    (∀ {a b : B} {f g : a ⟶ b} (θ : f ⟶ g),
      (F.comp catULift.{w}).map₂ θ ▷ catULift.{w}.map (η.app b) ≫
          ((catULift.{w}.mapComp (F.map g) (η.app b)).symm ≪≫ catULift.{w}.map₂Iso (η.naturality g) ≪≫
            catULift.{w}.mapComp (η.app a) (G.map g)).hom =
        ((catULift.{w}.mapComp (F.map f) (η.app b)).symm ≪≫ catULift.{w}.map₂Iso (η.naturality f) ≪≫
            catULift.{w}.mapComp (η.app a) (G.map f)).hom ≫
          catULift.{w}.map (η.app a) ◁ (G.comp catULift.{w}).map₂ θ) ∧
    (∀ a : B,
      ((catULift.{w}.mapComp (F.map (𝟙 a)) (η.app a)).symm ≪≫
          catULift.{w}.map₂Iso (η.naturality (𝟙 a)) ≪≫ catULift.{w}.mapComp (η.app a) (G.map (𝟙 a))).hom ≫
          catULift.{w}.map (η.app a) ◁ ((G.comp catULift.{w}).mapId a).hom =
        ((F.comp catULift.{w}).mapId a).hom ▷ catULift.{w}.map (η.app a) ≫
          (λ_ (catULift.{w}.map (η.app a))).hom ≫ (ρ_ (catULift.{w}.map (η.app a))).inv) ∧
    (∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c),
      ((catULift.{w}.mapComp (F.map (f ≫ g)) (η.app c)).symm ≪≫
          catULift.{w}.map₂Iso (η.naturality (f ≫ g)) ≪≫
            catULift.{w}.mapComp (η.app a) (G.map (f ≫ g))).hom ≫
          catULift.{w}.map (η.app a) ◁ ((G.comp catULift.{w}).mapComp f g).hom =
        ((F.comp catULift.{w}).mapComp f g).hom ▷ catULift.{w}.map (η.app c) ≫ (α_ _ _ _).hom ≫
          (F.comp catULift.{w}).map f ◁
            ((catULift.{w}.mapComp (F.map g) (η.app c)).symm ≪≫ catULift.{w}.map₂Iso (η.naturality g) ≪≫
              catULift.{w}.mapComp (η.app b) (G.map g)).hom ≫ (α_ _ _ _).inv ≫
          ((catULift.{w}.mapComp (F.map f) (η.app b)).symm ≪≫ catULift.{w}.map₂Iso (η.naturality f) ≪≫
              catULift.{w}.mapComp (η.app a) (G.map f)).hom ▷ (G.comp catULift.{w}).map g ≫
            (α_ _ _ _).hom) := by
  set_option backward.isDefEq.respectTransparency false in
    refine ⟨?_, ?_, ?_⟩
    · intro a b f g θ
      ext x
      have h := congrArg (fun τ => τ.toNatTrans.app x) (η.naturality_naturality θ)
      simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app] at h
      simp (config := { instances := true }) [catULift, Pseudofunctor.comp, PrelaxFunctor.comp, PrelaxFunctorStruct.comp,
        Prefunctor.comp, StrictPseudofunctor.mk'', ULiftHom.up,
        ULiftHom.down, ULiftHom.objUp, ULiftHom.objDown, ULiftHom.category, Cat.str, Cat.of]
      apply ULift.ext
      change (η.app b).toFunctor.map ((F.map₂ θ).toNatTrans.app x) ≫ 𝟙 _ ≫
          (η.naturality g).hom.toNatTrans.app x =
        𝟙 _ ≫ (η.naturality f).hom.toNatTrans.app x ≫
          (G.map₂ θ).toNatTrans.app ((η.app a).toFunctor.obj x)
      simpa using h
    · intro a
      ext x
      have h := congrArg (fun τ => τ.toNatTrans.app x) (η.naturality_id a)
      simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
        Cat.leftUnitor_hom_app, Cat.rightUnitor_inv_app] at h
      simp (config := { instances := true }) [catULift, Pseudofunctor.comp, PrelaxFunctor.comp, PrelaxFunctorStruct.comp,
        Prefunctor.comp, StrictPseudofunctor.mk'', ULiftHom.up,
        ULiftHom.down, ULiftHom.objUp, ULiftHom.objDown, ULiftHom.category, Cat.str, Cat.of]
      apply ULift.ext
      change 𝟙 _ ≫ (η.naturality (𝟙 a)).hom.toNatTrans.app x ≫
          (G.mapId a).hom.toNatTrans.app ((η.app a).toFunctor.obj x) =
        (η.app a).toFunctor.map ((F.mapId a).hom.toNatTrans.app x)
      simpa using h
    · intro a b c f g
      ext x
      have h := congrArg (fun τ => τ.toNatTrans.app x) (η.naturality_comp f g)
      simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
        Cat.associator_hom_app, Cat.associator_inv_app] at h
      simp (config := { instances := true }) [catULift, Pseudofunctor.comp, PrelaxFunctor.comp, PrelaxFunctorStruct.comp,
        Prefunctor.comp, StrictPseudofunctor.mk'', ULiftHom.up,
        ULiftHom.down, ULiftHom.objUp, ULiftHom.objDown, ULiftHom.category, Cat.str, Cat.of]
      apply ULift.ext
      change 𝟙 _ ≫ (η.naturality (f ≫ g)).hom.toNatTrans.app x ≫
          (G.mapComp f g).hom.toNatTrans.app ((η.app a).toFunctor.obj x) =
        (η.app c).toFunctor.map ((F.mapComp f g).hom.toNatTrans.app x) ≫ 𝟙 _ ≫
          (η.naturality g).hom.toNatTrans.app ((F.map f).toFunctor.obj x) ≫ 𝟙 _ ≫
            (G.map g).toFunctor.map ((η.naturality f).hom.toNatTrans.app x)
      simpa using h

end HodgeAtoms.Stack
