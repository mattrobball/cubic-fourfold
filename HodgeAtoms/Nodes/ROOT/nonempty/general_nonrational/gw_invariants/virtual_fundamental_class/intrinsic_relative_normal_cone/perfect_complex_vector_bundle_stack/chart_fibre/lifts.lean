module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor
public import Mathlib.CategoryTheory.Category.ULift
public import Mathlib.CategoryTheory.Category.Cat
public import HodgeAtoms.Nodes.«def».stack_layer.cat_object_universe_lift
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift.api
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift.catULift_map_api
public import HodgeAtoms.Nodes.«def».stack_layer.lift_strong_trans_iso

/-!
# The universe double lift of a total category

The functor `coGrothendieckDoubleULift` on the total category of a `Cat.{0,1}`-valued
pseudofunctor `F` induced by lifting the objects of the fibres into `Type (max l 1)`
(`catObjectULift`) and the morphisms into `Type (max 0 w)` (`catULift`). It is the
identity on bases and on the underlying objects and morphisms of the fibres, and it is
an equivalence of categories compatible with the forgetful functors; the existential
`chartFibreProduct_universalLift` packages it for the chart-fibre comparison.
-/

public section

open CategoryTheory Opposite Bicategory

namespace HodgeAtoms.Stack

universe u v

attribute [local instance] CategoryTheory.uliftCategory

/-- The hom underlying the image of a functor under the object lift is the image of its
underlying hom. -/
theorem catObjectULift_map_map {C D : Cat.{v, u}} (F : C ⟶ D)
    {x y : ULift.{2} C} (f : x ⟶ y) :
    ((catObjectULift.{2, v, u}.map F).toFunctor).map f = F.toFunctor.map f := rfl

/-- The component of the image of a natural transformation under the object lift is the
component of the underlying natural transformation at the down object. -/
theorem catObjectULift_map₂_app {C D : Cat.{v, u}} {F G : C ⟶ D} (α : F ⟶ G)
    (x : ULift.{2} C) :
    (catObjectULift.{2, v, u}.map₂ α).toNatTrans.app x = α.toNatTrans.app x.down := rfl

attribute [local instance] CategoryTheory.uliftCategory in
/-- The inverse unit constraint of the strict object lift has identity components. -/
theorem catObjectULift_mapId_inv_app {C : Cat.{v, u}} (y : ULift.{2} C) :
    (catObjectULift.{2, v, u}.mapId C).inv.toNatTrans.app y = 𝟙 y := by
  set_option backward.isDefEq.respectTransparency false in
  have eqToHom_self : ∀ {C : Type (max 2 u)} [Category.{v} C] {X : C} (h : X = X),
      eqToHom h = 𝟙 X := by
    intro C _ X h
    cases h
    rfl
  change ((eqToIso _ : catObjectULift.{2, v, u}.map (𝟙 C) ≅ 𝟙 (catObjectULift.{2, v, u}.obj C)).inv.toNatTrans.app y =
    𝟙 y)
  simp only [eqToIso.inv, Cat.eqToHom_app]
  exact eqToHom_self _

attribute [local instance] CategoryTheory.uliftCategory in
/-- The inverse composition constraint of the strict object lift has identity components. -/
theorem catObjectULift_mapComp_inv_app {C D E : Cat.{v, u}} (F : C ⟶ D) (G : D ⟶ E)
    (x : ULift.{2} C) :
    (catObjectULift.{2, v, u}.mapComp F G).inv.toNatTrans.app x = 𝟙 _ := by
  set_option backward.isDefEq.respectTransparency false in
  have eqToHom_self : ∀ {C : Type (max 2 u)} [Category.{v} C] {X : C} (h : X = X),
      eqToHom h = 𝟙 X := by
    intro C _ X h
    cases h
    rfl
  change ((eqToIso _ : catObjectULift.{2, v, u}.map (F ≫ G) ≅
    catObjectULift.{2, v, u}.map F ≫ catObjectULift.{2, v, u}.map G).inv.toNatTrans.app x = 𝟙 _)
  simp only [eqToIso.inv, Cat.eqToHom_app]
  exact eqToHom_self _

/-- Lowering preserves composition in a hom-type-lifted `Cat` fiber, at any universe. -/
lemma catULift_comp_down' {B : Type*} [Bicategory B]
    {F : B ⥤ᵖ Cat.{v, u}} {a : B} {x y z : (F.comp catULift.{1}).obj a}
    (f : x ⟶ y) (g : y ⟶ z) :
    (f ≫ g).down = f.down ≫ g.down := rfl

/-- The functor on total categories induced by the object and hom universe lifts:
identity on bases, `ULift.up` on fibre objects and `ULift.up` on fibre morphisms. -/
def coGrothendieckDoubleULift {𝒮 : Type u} [Category.{v} 𝒮]
    (F : LocallyDiscrete 𝒮ᵒᵖ ⥤ᵖ Cat.{0, 1}) :
    F.CoGrothendieck ⥤ ((F.comp catObjectULift.{2, 0, 1}).comp catULift.{1, 0, 2}).CoGrothendieck where
  obj X := ⟨X.base, ULift.up X.fiber⟩
  map φ := ⟨φ.base, ULift.up φ.fiber⟩
  map_id X := by
    ext1
    · rfl
    · simp only [Pseudofunctor.CoGrothendieck.categoryStruct_id_fiber,
        Pseudofunctor.comp_mapId, eqToHom_refl]
      set_option backward.isDefEq.respectTransparency false in
      change ULift.up _ = ULift.up _
      rw [ULift.up_inj]
      simp only [Iso.trans_inv, Cat.Hom₂.comp_app, Functor.mapIso_inv,
        PrelaxFunctor.mapFunctor_map, catULift_map₂_app, catObjectULift_map₂_app,
        catObjectULift_mapId_inv_app, catULift_mapId_inv_app, ULiftHom.objDown]
      change _ = _ ≫ 𝟙 _
      simp
  map_comp {X Y Z} φ ψ := by
    ext1
    · rfl
    · simp only [Pseudofunctor.CoGrothendieck.categoryStruct_comp_fiber,
        Pseudofunctor.comp_mapComp, eqToHom_refl]
      set_option backward.isDefEq.respectTransparency false in
      change ULift.up _ = ULift.up _
      rw [ULift.up_inj]
      set_option backward.isDefEq.respectTransparency false in
      simp only [ULift.down_up,
        Iso.trans_inv, Cat.Hom₂.comp_app, Functor.mapIso_inv,
        PrelaxFunctor.mapFunctor_map, catULift_map₂_app, catObjectULift_map₂_app,
        catULift_mapComp_inv_app, catObjectULift_mapComp_inv_app,
        ULiftHom.objDown]
      set_option backward.isDefEq.respectTransparency false in
      conv =>
        rhs
        lhs
        change φ.fiber ≫ (F.map φ.base.op.toLoc).toFunctor.map ψ.fiber ≫
          𝟙 ((F.map φ.base.op.toLoc).toFunctor.obj
            ((F.map ψ.base.op.toLoc).toFunctor.obj Z.fiber)) ≫
          (𝟙 ((catObjectULift.map (F.map ψ.base.op.toLoc) ≫
                catObjectULift.map (F.map φ.base.op.toLoc)).toFunctor.obj
              { down := Z.fiber }) ≫
            (F.mapComp ψ.base.op.toLoc φ.base.op.toLoc).inv.toNatTrans.app Z.fiber)
      set_option backward.isDefEq.respectTransparency false in
      conv =>
        rhs
        rhs
        change 𝟙 ((F.map (ψ.base.op.toLoc ≫ φ.base.op.toLoc)).toFunctor.obj Z.fiber)
      erw [CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp,
        CategoryTheory.Category.id_comp]
      rfl

/-- The object and arrow computations for `coGrothendieckDoubleULift`, bundled. -/
theorem coGrothendieckDoubleULift_obj_map {𝒮 : Type u} [Category.{v} 𝒮]
    (F : LocallyDiscrete 𝒮ᵒᵖ ⥤ᵖ Cat.{0, 1}) :
    ∃ hObj : ∀ X : F.CoGrothendieck,
        (coGrothendieckDoubleULift F).obj X = ⟨X.base, ULift.up X.fiber⟩,
      ∀ {X Y : F.CoGrothendieck} (φ : X ⟶ Y),
        (coGrothendieckDoubleULift F).map φ ≫ eqToHom (hObj Y) =
          eqToHom (hObj X) ≫ (⟨φ.base, ULift.up φ.fiber⟩ :
            (⟨X.base, ULift.up X.fiber⟩ :
              ((F.comp catObjectULift.{2, 0, 1}).comp catULift.{1, 0, 2}).CoGrothendieck) ⟶
              ⟨Y.base, ULift.up Y.fiber⟩) := by
  refine ⟨fun X => rfl, fun {X Y} φ => ?_⟩
  unfold coGrothendieckDoubleULift
  simp

/-- The total functor of the double lift is an equivalence of categories. -/
theorem coGrothendieckDoubleULift_isEquivalence {𝒮 : Type u} [Category.{v} 𝒮]
    (F : LocallyDiscrete 𝒮ᵒᵖ ⥤ᵖ Cat.{0, 1}) :
    (coGrothendieckDoubleULift F).IsEquivalence := by
  obtain ⟨hObj, hMap⟩ := coGrothendieckDoubleULift_obj_map F
  haveI : (coGrothendieckDoubleULift F).Faithful := ⟨fun {x y φ ψ} h => by
    have h' := (cancel_epi _).1 ((hMap φ).symm.trans ((congrArg (· ≫ _) h).trans (hMap ψ)))
    obtain ⟨b, f⟩ := φ
    obtain ⟨b', f'⟩ := ψ
    obtain rfl : b = b' := congrArg Pseudofunctor.CoGrothendieck.Hom.base h'
    have h2 := eq_of_heq (Pseudofunctor.CoGrothendieck.Hom.mk.inj h').2
    obtain rfl : f = f' := congrArg ULift.down h2
    rfl⟩
  haveI : (coGrothendieckDoubleULift F).Full := ⟨fun {x y} m => by
    let m' : (⟨x.base, ULift.up x.fiber⟩ :
        ((F.comp catObjectULift.{2, 0, 1}).comp catULift.{1, 0, 2}).CoGrothendieck) ⟶
        ⟨y.base, ULift.up y.fiber⟩ :=
      eqToHom (hObj x).symm ≫ m ≫ eqToHom (hObj y)
    let φ : x ⟶ y := ⟨m'.base, m'.fiber.down⟩
    refine ⟨φ, (cancel_mono (eqToHom (hObj y))).1 ((hMap φ).trans ?_)⟩
    have hm : (⟨φ.base, ULift.up φ.fiber⟩ :
        (⟨x.base, ULift.up x.fiber⟩ :
          ((F.comp catObjectULift.{2, 0, 1}).comp catULift.{1, 0, 2}).CoGrothendieck) ⟶
          ⟨y.base, ULift.up y.fiber⟩) = m' := rfl
    rw [hm]
    simp [m']⟩
  haveI : (coGrothendieckDoubleULift F).EssSurj :=
    ⟨fun x => ⟨⟨x.base, ULift.down x.fiber⟩,
      ⟨eqToIso (hObj ⟨x.base, ULift.down x.fiber⟩)⟩⟩⟩
  exact {}

/-- Universe lift of the total category of `F`: there is an equivalence from the total
category of `F` to the total category of the object-and-hom universe lift of `F`,
compatible with the forgetful functors. -/
theorem chartFibreProduct_universalLift {𝒮 : Type u} [Category.{v} 𝒮]
    (F : LocallyDiscrete 𝒮ᵒᵖ ⥤ᵖ Cat.{0, 1}) :
    ∃ H : F.CoGrothendieck ⥤
        ((F.comp catObjectULift.{2, 0, 1}).comp catULift.{1, 0, 2}).CoGrothendieck,
      H.IsEquivalence ∧
        Nonempty (H ⋙ Pseudofunctor.CoGrothendieck.forget _ ≅
          Pseudofunctor.CoGrothendieck.forget F) := by
  refine ⟨coGrothendieckDoubleULift F, coGrothendieckDoubleULift_isEquivalence F, ?_⟩
  refine ⟨eqToIso (rfl : (coGrothendieckDoubleULift F ⋙
    Pseudofunctor.CoGrothendieck.forget _) =
      Pseudofunctor.CoGrothendieck.forget F)⟩

end HodgeAtoms.Stack

