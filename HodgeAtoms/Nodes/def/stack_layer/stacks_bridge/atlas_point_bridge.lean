module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.api
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.atlas_str
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import StacksFrontier.AlgebraicGeometry.Stacks.RepresentableDiagonal
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
import Mathlib.CategoryTheory.Functor.ReflectsIso.Basic
import StacksFrontier.CategoryTheory.TwoFibreProduct.OverBase
import StacksFrontier.CategoryTheory.FiberedCategory.SliceAsElements
import StacksFrontier.CategoryTheory.TwoFibreProduct.OverFunctoriality
import StacksFrontier.CategoryTheory.FiberedInGroupoids.Representability.EquivalenceOverComp
import StacksFrontier.AlgebraicGeometry.Stacks.RepresentabilityPostcomp
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.morphism_representable
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_nat_hom

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack.StacksBridge

universe u u' v'

/-- The functor from the big fppf site of a scheme `Z` of `B` to the contravariant Grothendieck
construction of the stack of `Z`, sending `h : T ⟶ Z` to the point `h` over `T`. -/
noncomputable def siteToSchemeStack (B : Stacks.AlgebraicGeometry.BigFppfSite.{u})
    {Z : AlgebraicGeometry.Scheme.{u}} (hZ : B.Contains Z) :
    Stacks.AlgebraicGeometry.BigFppfOver B Z hZ ⥤
      CategoryTheory.Pseudofunctor.CoGrothendieck
        (HodgeAtoms.Stack.schemeStack Z).toSchPseudofunctor where
  obj W := ⟨W.left.obj, show ULift.{u + 1} (Discrete (W.left.obj ⟶ Z)) from ⟨⟨W.hom.hom⟩⟩⟩
  map {W W'} g := ⟨g.left.hom, homOfEq (yoneda.obj Z) (by
    change W.hom.hom = g.left.hom ≫ W'.hom.hom
    rw [← Over.w g]; rfl)⟩
  map_id W := Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl
    ((instSubsingletonHomαCategoryObjLocallyDiscreteOppositeCatPresheafPseudofunctorMkOp
      (yoneda.obj Z) _ _).elim _ _)
  map_comp f g := Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl
    ((instSubsingletonHomαCategoryObjLocallyDiscreteOppositeCatPresheafPseudofunctorMkOp
      (yoneda.obj Z) _ _).elim _ _)

/-- For a scheme `Z` of `B` over `S` (through `z`) and a morphism `τ : h_Z ⟶ 𝒳` preserving
structure maps, the functor from the big fppf site of `Z` to `ToBigFppfObj B S hS 𝒳` sending
`h : T ⟶ Z` to `τ_T(h)` over `T`. -/
noncomputable def pointFunctor (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (𝒳 : StackOver S) {Z : Scheme.{u}} (hZ : B.Contains Z) (z : Z ⟶ S)
    (τ : (schemeStack Z).toSchPseudofunctor.StrongTrans 𝒳.X.toSchPseudofunctor)
    (hτ : ∀ (T : Scheme.{u}) (h : T ⟶ Z), 𝒳.str ((τ.app (.mk (op T))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (T ⟶ Z)) from ⟨⟨h⟩⟩)) = h ≫ z) :
    Stacks.AlgebraicGeometry.BigFppfOver B Z hZ ⥤ ToBigFppfObj B S hS 𝒳 where
  obj W :=
    { base := (Over.map (ObjectProperty.homMk z : B.obj hZ ⟶ B.obj hS)).obj W
      fiber := (τ.app (.mk (op W.left.obj))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (W.left.obj ⟶ Z)) from ⟨⟨W.hom.hom⟩⟩)
      str_eq := hτ _ _ }
  map {W W'} g :=
    show ToBigFppfHom _ _ from
    { base := (Over.map (ObjectProperty.homMk z : B.obj hZ ⟶ B.obj hS)).map g
      fiber := ((Pseudofunctor.CoGrothendieck.map τ).map
        ((siteToSchemeStack B hZ).map g)).fiber }
  map_id W := by
    let F := siteToSchemeStack B hZ ⋙ Pseudofunctor.CoGrothendieck.map τ
    have hfib : ∀ {a b : F.obj W ⟶ F.obj W} (h : a = b),
        a.fiber = b.fiber ≫ eqToHom (by rw [h]) := fun h => by subst h; simp
    refine ToBigFppfHom.ext
      ((Over.map (ObjectProperty.homMk z : B.obj hZ ⟶ B.obj hS)).map_id W) ?_
    dsimp only
    rw [toBigFppfObj_id_fiber]
    exact hfib (F.map_id W)
  map_comp {W₁ W₂ W₃} f g := by
    let F := siteToSchemeStack B hZ ⋙ Pseudofunctor.CoGrothendieck.map τ
    have hfib : ∀ {a b : F.obj W₁ ⟶ F.obj W₃} (h : a = b),
        a.fiber = b.fiber ≫ eqToHom (by rw [h]) := fun h => by subst h; simp
    refine ToBigFppfHom.ext
      ((Over.map (ObjectProperty.homMk z : B.obj hZ ⟶ B.obj hS)).map_comp f g) ?_
    dsimp only
    rw [toBigFppfObj_comp_fiber]
    exact hfib (F.map_comp f g)

/-- `pointFunctor` on objects: `h : T ⟶ Z` goes to `τ_T(h)` over `T`, viewed over `S`. -/
theorem pointFunctor_obj (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (𝒳 : StackOver S) {Z : Scheme.{u}} (hZ : B.Contains Z) (z : Z ⟶ S)
    (τ : (schemeStack Z).toSchPseudofunctor.StrongTrans 𝒳.X.toSchPseudofunctor)
    (hτ : ∀ (T : Scheme.{u}) (h : T ⟶ Z), 𝒳.str ((τ.app (.mk (op T))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (T ⟶ Z)) from ⟨⟨h⟩⟩)) = h ≫ z)
    (W : Stacks.AlgebraicGeometry.BigFppfOver B Z hZ) :
    (pointFunctor B S hS 𝒳 hZ z τ hτ).obj W =
      { base := (Over.map (ObjectProperty.homMk z : B.obj hZ ⟶ B.obj hS)).obj W
        fiber := (τ.app (.mk (op W.left.obj))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (W.left.obj ⟶ Z)) from ⟨⟨W.hom.hom⟩⟩)
        str_eq := hτ _ _ } := by
  rfl

/-- `pointFunctor` lies over `Over.map z`. -/
theorem pointFunctor_comp_proj (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (𝒳 : StackOver S) {Z : Scheme.{u}} (hZ : B.Contains Z) (z : Z ⟶ S)
    (τ : (schemeStack Z).toSchPseudofunctor.StrongTrans 𝒳.X.toSchPseudofunctor)
    (hτ : ∀ (T : Scheme.{u}) (h : T ⟶ Z), 𝒳.str ((τ.app (.mk (op T))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (T ⟶ Z)) from ⟨⟨h⟩⟩)) = h ≫ z) :
    pointFunctor B S hS 𝒳 hZ z τ hτ ⋙ toBigFppfProj B S hS 𝒳 =
      Over.map (ObjectProperty.homMk z : B.obj hZ ⟶ B.obj hS) :=
  CategoryTheory.Functor.ext (fun W => toBigFppfProj_obj B S hS 𝒳 _) (fun W W' g => by
    simp only [Functor.comp_map, toBigFppfProj_map]
    rfl)

/-- `siteToSchemeStack` on objects and on the base of a morphism: the object at `W` is the
point `W.hom.hom` over `W.left.obj`, and the base of the morphism at `g` is heterogeneously
the underlying scheme morphism of `g`. -/
theorem siteToSchemeStack_map (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) {Z : Scheme.{u}} (hZ : B.Contains Z)
    {W W' : Stacks.AlgebraicGeometry.BigFppfOver B Z hZ} (g : W ⟶ W') :
    (siteToSchemeStack B hZ).obj W =
      ⟨W.left.obj, show ULift.{u + 1} (Discrete (W.left.obj ⟶ Z)) from ⟨⟨W.hom.hom⟩⟩⟩ ∧
    HEq ((siteToSchemeStack B hZ).map g).base g.left.hom ∧
    (siteToSchemeStack B hZ).obj W' =
      ⟨W'.left.obj, show ULift.{u + 1} (Discrete (W'.left.obj ⟶ Z)) from ⟨⟨W'.hom.hom⟩⟩⟩ :=
  ⟨rfl, HEq.rfl, rfl⟩

/-- The base of `pointFunctor` on a morphism is heterogeneously the underlying scheme morphism
of `g`. -/
theorem pointFunctor_map_base_heq (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (𝒳 : StackOver S) {Z : Scheme.{u}} (hZ : B.Contains Z) (z : Z ⟶ S)
    (τ : (schemeStack Z).toSchPseudofunctor.StrongTrans 𝒳.X.toSchPseudofunctor)
    (hτ : ∀ (T : Scheme.{u}) (h : T ⟶ Z), 𝒳.str ((τ.app (.mk (op T))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (T ⟶ Z)) from ⟨⟨h⟩⟩)) = h ≫ z)
    {W W' : Stacks.AlgebraicGeometry.BigFppfOver B Z hZ} (g : W ⟶ W') :
    HEq ((pointFunctor B S hS 𝒳 hZ z τ hτ).map g).base.left.hom g.left.hom :=
  HEq.rfl

/-- The fibre of `pointFunctor` on a morphism is heterogeneously the fibre of the image
under `τ` of the corresponding scheme-stack point morphism. -/
theorem pointFunctor_map_fiber_heq (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (𝒳 : StackOver S) {Z : Scheme.{u}} (hZ : B.Contains Z) (z : Z ⟶ S)
    (τ : (schemeStack Z).toSchPseudofunctor.StrongTrans 𝒳.X.toSchPseudofunctor)
    (hτ : ∀ (T : Scheme.{u}) (h : T ⟶ Z), 𝒳.str ((τ.app (.mk (op T))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (T ⟶ Z)) from ⟨⟨h⟩⟩)) = h ≫ z)
    {W W' : Stacks.AlgebraicGeometry.BigFppfOver B Z hZ} (g : W ⟶ W') :
    HEq ((pointFunctor B S hS 𝒳 hZ z τ hτ).map g).fiber
      (((Pseudofunctor.CoGrothendieck.map τ).map ((siteToSchemeStack B hZ).map g)).fiber) :=
  HEq.rfl

/-- The structure map of an object of a stack over `S` does not change along a morphism of its
fibre. -/
theorem str_eq_of_hom {S : Scheme.{u}} (𝒳 : StackOver S) {T : Scheme.{u}}
    {x x' : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))} (φ : x ⟶ x') : 𝒳.str x = 𝒳.str x' :=
  hom_eq (yoneda.obj S) ((𝒳.toBase.app (.mk (op T))).toFunctor.map φ)

/-- The atlas map preserves structure maps: the structure map of `A.map_T(h)` is
`h ≫ atlasStr`. -/
theorem str_atlasMap {S : Scheme.{u}} (𝒳 : StackOver S) (A : SmoothAtlas 𝒳.X.toSchPseudofunctor)
    (T : Scheme.{u}) (h : T ⟶ A.U) :
    𝒳.str ((A.map.app (.mk (op T))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h⟩⟩)) = h ≫ 𝒳.atlasStr A := by
  let x : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T)) :=
    show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h⟩⟩
  let x₀ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op A.U)) :=
    show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩
  have e : x ⟶ ((schemeStack A.U).toSchPseudofunctor.map h.op.toLoc).toFunctor.obj x₀ :=
    homOfEq (yoneda.obj A.U) (Category.comp_id h).symm
  refine (str_eq_of_hom 𝒳 ((A.map.app (.mk (op T))).toFunctor.map e)).trans ?_
  refine (str_eq_of_hom 𝒳 ((Cat.Hom.toNatIso (A.map.naturality h.op.toLoc)).hom.app _)).trans ?_
  exact str_pullback 𝒳 h _

/-- For a point `r` of an algebraic space representing `A.map ×_𝒳 τ` (with `τ : h_V ⟶ 𝒳`
preserving structure maps), the two components `a : T ⟶ A.U` and `b : T ⟶ V` of the object of
the categorical pullback named by `r` satisfy `a ≫ atlasStr = b ≫ (V ⟶ S)`. -/
theorem spaceRep_fst_comp_atlasStr {S : Scheme.{u}} (𝒳 : StackOver S)
    (A : SmoothAtlas 𝒳.X.toSchPseudofunctor) {V : Scheme.{u}} (v : V ⟶ S)
    (τ : (schemeStack V).toSchPseudofunctor.StrongTrans 𝒳.X.toSchPseudofunctor)
    (hτ : ∀ (T : Scheme.{u}) (h : T ⟶ V), 𝒳.str ((τ.app (.mk (op T))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (T ⟶ V)) from ⟨⟨h⟩⟩)) = h ≫ v)
    (R : SpaceRep A.map τ) (T : Scheme.{u}) (r : R.space.obj (op T)) :
    pt (yoneda.obj A.U) ((R.equiv (op T)).obj
        (show ULift.{u + 1} (Discrete (R.space.obj (op T))) from ⟨⟨r⟩⟩)).fst ≫ 𝒳.atlasStr A =
      pt (yoneda.obj V) ((R.equiv (op T)).obj
        (show ULift.{u + 1} (Discrete (R.space.obj (op T))) from ⟨⟨r⟩⟩)).snd ≫ v :=
  (str_atlasMap 𝒳 A T _).symm.trans
    ((str_eq_of_hom 𝒳 ((R.equiv (op T)).obj
      (show ULift.{u + 1} (Discrete (R.space.obj (op T))) from ⟨⟨r⟩⟩)).iso.hom).trans (hτ T _))

/-- Two morphisms of the Grothendieck construction of the stack of a scheme with the same base
are equal. -/
private theorem schemeStack_hom_ext {Z : Scheme.{u}}
    {a b : Pseudofunctor.CoGrothendieck (schemeStack Z).toSchPseudofunctor} {f g : a ⟶ b}
    (h : f.base = g.base) : f = g :=
  Pseudofunctor.CoGrothendieck.Hom.ext _ _ h
    ((instSubsingletonHomαCategoryObjLocallyDiscreteOppositeCatPresheafPseudofunctorMkOp
      (yoneda.obj Z) _ _).elim _ _)

section TwoFibreCoGroth

open scoped Pseudofunctor.StrongTrans

variable {C : Type*} [Category C]
  {F G H : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', max u' v'}} (α : F ⟶ H) (β : G ⟶ H)

set_option backward.isDefEq.respectTransparency false in
/-- A vertical morphism followed by a morphism over `u` in the Grothendieck construction. -/
private theorem cg_vert_comp_cart {X Y : C} (u : X ⟶ Y) {a b : H.obj ⟨op X⟩}
    {z : H.obj ⟨op Y⟩} (k : a ⟶ b) (m : b ⟶ (H.map u.op.toLoc).toFunctor.obj z) :
    (show (⟨X, a⟩ : Pseudofunctor.CoGrothendieck H) ⟶ ⟨X, b⟩ from
        ⟨𝟙 X, k ≫ (H.mapId ⟨op X⟩).inv.toNatTrans.app b⟩) ≫
      (show (⟨X, b⟩ : Pseudofunctor.CoGrothendieck H) ⟶ ⟨Y, z⟩ from ⟨u, m⟩) =
    show (⟨X, a⟩ : Pseudofunctor.CoGrothendieck H) ⟶ ⟨Y, z⟩ from ⟨u, k ≫ m⟩ := by
  have h := Pseudofunctor.CoGrothendieck.Hom.congr (Category.id_comp
    (show (⟨X, b⟩ : Pseudofunctor.CoGrothendieck H) ⟶ ⟨Y, z⟩ from ⟨u, m⟩))
  simp only [Pseudofunctor.CoGrothendieck.categoryStruct_comp_fiber,
    Pseudofunctor.CoGrothendieck.categoryStruct_id_fiber] at h
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ (Category.id_comp u) ?_
  simp only [Pseudofunctor.CoGrothendieck.categoryStruct_comp_fiber, Category.assoc]
  exact congrArg (fun t => k ≫ t) h

set_option backward.isDefEq.respectTransparency false in
/-- A morphism over `u` followed by a vertical morphism in the Grothendieck construction. -/
private theorem cg_cart_comp_vert {X Y : C} (u : X ⟶ Y) {a : H.obj ⟨op X⟩}
    {z z' : H.obj ⟨op Y⟩} (m : a ⟶ (H.map u.op.toLoc).toFunctor.obj z) (k : z ⟶ z') :
    (show (⟨X, a⟩ : Pseudofunctor.CoGrothendieck H) ⟶ ⟨Y, z⟩ from ⟨u, m⟩) ≫
      (show (⟨Y, z⟩ : Pseudofunctor.CoGrothendieck H) ⟶ ⟨Y, z'⟩ from
        ⟨𝟙 Y, k ≫ (H.mapId ⟨op Y⟩).inv.toNatTrans.app z'⟩) =
    show (⟨X, a⟩ : Pseudofunctor.CoGrothendieck H) ⟶ ⟨Y, z'⟩ from
      ⟨u, m ≫ (H.map u.op.toLoc).toFunctor.map k⟩ := by
  have h := Pseudofunctor.CoGrothendieck.Hom.congr (Category.comp_id
    (show (⟨X, a⟩ : Pseudofunctor.CoGrothendieck H) ⟶ ⟨Y, z'⟩ from
      ⟨u, m ≫ (H.map u.op.toLoc).toFunctor.map k⟩))
  simp only [Pseudofunctor.CoGrothendieck.categoryStruct_comp_fiber,
    Pseudofunctor.CoGrothendieck.categoryStruct_id_fiber] at h
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ (Category.comp_id u) ?_
  simp only [Pseudofunctor.CoGrothendieck.categoryStruct_comp_fiber, Category.assoc,
    Functor.map_comp] at h ⊢
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- The square of the Grothendieck construction of `H` formed by the vertical morphisms given by
the structure isomorphisms of two objects of the 2-fibre product and the images under `α` and `β`
of two morphisms over `u` of their components commutes exactly when the two components form a
morphism into the pullback along `u`. -/
private theorem fibreVert_comm_iff {X Y : C} (u : X ⟶ Y)
    (c : TauCeti.Stack.twoFiberProduct.Fiber α β (op X))
    (c' : TauCeti.Stack.twoFiberProduct.Fiber α β (op Y))
    (n₁ : c.fst ⟶ (F.map u.op.toLoc).toFunctor.obj c'.fst)
    (n₂ : c.snd ⟶ (G.map u.op.toLoc).toFunctor.obj c'.snd) :
    (show (⟨X, (α.app ⟨op X⟩).toFunctor.obj c.fst⟩ : Pseudofunctor.CoGrothendieck H) ⟶
          ⟨Y, (α.app ⟨op Y⟩).toFunctor.obj c'.fst⟩ from
        ⟨u, (α.app ⟨op X⟩).toFunctor.map n₁ ≫ (α.naturality u.op.toLoc).hom.toNatTrans.app c'.fst⟩) ≫
        (show (⟨Y, (α.app ⟨op Y⟩).toFunctor.obj c'.fst⟩ : Pseudofunctor.CoGrothendieck H) ⟶
            ⟨Y, (β.app ⟨op Y⟩).toFunctor.obj c'.snd⟩ from
          ⟨𝟙 Y, c'.iso.hom ≫ (H.mapId ⟨op Y⟩).inv.toNatTrans.app ((β.app ⟨op Y⟩).toFunctor.obj c'.snd)⟩) =
      (show (⟨X, (α.app ⟨op X⟩).toFunctor.obj c.fst⟩ : Pseudofunctor.CoGrothendieck H) ⟶
            ⟨X, (β.app ⟨op X⟩).toFunctor.obj c.snd⟩ from
          ⟨𝟙 X, c.iso.hom ≫ (H.mapId ⟨op X⟩).inv.toNatTrans.app ((β.app ⟨op X⟩).toFunctor.obj c.snd)⟩) ≫
        (show (⟨X, (β.app ⟨op X⟩).toFunctor.obj c.snd⟩ : Pseudofunctor.CoGrothendieck H) ⟶
            ⟨Y, (β.app ⟨op Y⟩).toFunctor.obj c'.snd⟩ from
          ⟨u, (β.app ⟨op X⟩).toFunctor.map n₂ ≫
            (β.naturality u.op.toLoc).hom.toNatTrans.app c'.snd⟩) ↔
    (α.app ⟨op X⟩).toFunctor.map n₁ ≫ (TauCeti.Stack.twoFiberProduct.mapIso α β u.op c').hom =
      c.iso.hom ≫ (β.app ⟨op X⟩).toFunctor.map n₂ := by
  rw [cg_cart_comp_vert, cg_vert_comp_cart]
  have key : ((α.app ⟨op X⟩).toFunctor.map n₁ ≫
        (α.naturality u.op.toLoc).hom.toNatTrans.app c'.fst) ≫
        (H.map u.op.toLoc).toFunctor.map c'.iso.hom =
      (c.iso.hom ≫ (β.app ⟨op X⟩).toFunctor.map n₂) ≫
        (β.naturality u.op.toLoc).hom.toNatTrans.app c'.snd ↔
      (α.app ⟨op X⟩).toFunctor.map n₁ ≫
        (TauCeti.Stack.twoFiberProduct.mapIso α β u.op c').hom =
      c.iso.hom ≫ (β.app ⟨op X⟩).toFunctor.map n₂ := by
    rw [TauCeti.Stack.twoFiberProduct.mapIso_hom]
    constructor
    · intro h
      simp only [Category.assoc] at h ⊢
      rw [reassoc_of% h]
      simp
    · intro h
      rw [← cancel_mono ((β.naturality u.op.toLoc).inv.toNatTrans.app c'.snd)]
      simp only [Category.assoc] at h ⊢
      rw [h]
      simp
  rw [← key]
  constructor
  · intro h
    exact (eq_of_heq (Pseudofunctor.CoGrothendieck.Hom.mk.inj h).2).trans
      (Category.assoc _ _ _).symm
  · intro h
    rw [h, Category.assoc]

end TwoFibreCoGroth

open scoped Pseudofunctor.StrongTrans in
set_option backward.isDefEq.respectTransparency false in
/-- The functor induced by `α` on Grothendieck constructions sends the vertical morphism given by
a morphism `f` of a fibre of `F` to the vertical morphism given by its image under `α`. -/
private theorem cg_map_ι {C : Type*} [Category C]
    {F H : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', u'}} (α : F ⟶ H) (X : C)
    {a b : F.obj ⟨op X⟩} (f : a ⟶ b) :
    (Pseudofunctor.CoGrothendieck.map α).map ((Pseudofunctor.CoGrothendieck.ι F X).map f) =
      (Pseudofunctor.CoGrothendieck.ι H X).map ((α.app ⟨op X⟩).toFunctor.map f) := by
  have h := Pseudofunctor.CoGrothendieck.Hom.congr
    ((Pseudofunctor.CoGrothendieck.map α).map_id (⟨X, b⟩ : Pseudofunctor.CoGrothendieck F))
  simp only [Pseudofunctor.CoGrothendieck.map_map_fiber,
    Pseudofunctor.CoGrothendieck.categoryStruct_id_fiber, eqToHom_refl, Category.comp_id] at h
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
  simp only [Pseudofunctor.CoGrothendieck.map_map_fiber, Pseudofunctor.CoGrothendieck.ι_map_fiber,
    Functor.map_comp, Category.assoc, eqToHom_refl, Category.comp_id]
  exact congrArg (fun t => (α.app ⟨op X⟩).toFunctor.map f ≫ t) h

section Bridge

variable {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {𝒳 : StackOver S}
  {A : SmoothAtlas 𝒳.X.toSchPseudofunctor} {V : Stacks.AlgebraicGeometry.BigFppfOver B S hS}
  {τ : (schemeStack V.left.obj).toSchPseudofunctor.StrongTrans 𝒳.X.toSchPseudofunctor}
  {R : SpaceRep A.map τ}

/-- The point of `R` named by an object of the category of elements of the restriction of `R`. -/
private noncomputable def brPt
    (e : (Stacks.CategoryTheory.presheafOfCategories ((spaceRestriction B V.left.obj V.left.property R.space
      R.toBase).toFunctor ⋙ typeToCat)).obj) : R.space.obj (op e.base.left.obj) :=
  e.fiber.as.1

/-- The object of the 2-fibre product named by an object of the category of elements. -/
private noncomputable def brC
    (e : (Stacks.CategoryTheory.presheafOfCategories ((spaceRestriction B V.left.obj V.left.property R.space
      R.toBase).toFunctor ⋙ typeToCat)).obj) :
    TauCeti.Stack.twoFiberProduct.Fiber.{u + 1, u} A.map τ (op e.base.left.obj) :=
  (R.equiv (op e.base.left.obj)).obj
    (show ULift.{u + 1} (Discrete (R.space.obj (op e.base.left.obj))) from ⟨⟨brPt e⟩⟩)

/-- The second component of `brC e` is the structure map of the base of `e`. -/
private theorem brC_snd
    (e : (Stacks.CategoryTheory.presheafOfCategories ((spaceRestriction B V.left.obj V.left.property R.space
      R.toBase).toFunctor ⋙ typeToCat)).obj) :
    pt (yoneda.obj V.left.obj) (brC e).snd = e.base.hom.hom :=
  (mem_spaceRestriction_iff _ _ _ _ _ _ _).1 e.fiber.as.2

/-- The point named by the source of a morphism of the category of elements is the restriction
of the point named by its target. -/
private theorem brPt_map
    {e e' : (Stacks.CategoryTheory.presheafOfCategories ((spaceRestriction B V.left.obj V.left.property R.space
      R.toBase).toFunctor ⋙ typeToCat)).obj} (g : e ⟶ e') :
    brPt e = R.space.map g.base.left.hom.op (brPt e') :=
  congrArg Subtype.val (Discrete.eq_of_hom g.fiber)

/-- The first component of `brC e`, a morphism to the atlas. -/
private noncomputable def brA
    (e : (Stacks.CategoryTheory.presheafOfCategories ((spaceRestriction B V.left.obj V.left.property R.space
      R.toBase).toFunctor ⋙ typeToCat)).obj) : e.base.left.obj ⟶ A.U :=
  pt (yoneda.obj A.U) (brC e).fst

/-- The first components of the objects named by the two ends of a morphism of the category of
elements are compatible. -/
private theorem brA_map
    {e e' : (Stacks.CategoryTheory.presheafOfCategories ((spaceRestriction B V.left.obj V.left.property R.space
      R.toBase).toFunctor ⋙ typeToCat)).obj} (g : e ⟶ e') :
    brA e = g.base.left.hom ≫ brA e' :=
  (hom_eq (yoneda.obj A.U) (R.natHom g.base.left.hom (brPt_map g)).fst).trans
    (Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj (P := yoneda.obj A.U)
      g.base.left.hom.op.toLoc (brC e').fst)

/-- The first component of `brC e` followed by the atlas structure map is the structure map of
the base of `e` over `S`. -/
private theorem brA_comp
    (hτ : ∀ (T : Scheme.{u}) (h : T ⟶ V.left.obj), 𝒳.str ((τ.app (.mk (op T))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (T ⟶ V.left.obj)) from ⟨⟨h⟩⟩)) = h ≫ V.hom.hom)
    (e : (Stacks.CategoryTheory.presheafOfCategories ((spaceRestriction B V.left.obj V.left.property R.space
      R.toBase).toFunctor ⋙ typeToCat)).obj) :
    brA e ≫ 𝒳.atlasStr A = e.base.hom.hom ≫ V.hom.hom := by
  rw [← brC_snd e]
  exact spaceRep_fst_comp_atlasStr 𝒳 A V.hom.hom τ hτ R _ (brPt e)

/-- The object of the slice over the atlas named by an object of the category of elements. -/
private noncomputable def brY (hAU : B.Contains A.U)
    (hτ : ∀ (T : Scheme.{u}) (h : T ⟶ V.left.obj), 𝒳.str ((τ.app (.mk (op T))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (T ⟶ V.left.obj)) from ⟨⟨h⟩⟩)) = h ≫ V.hom.hom)
    (e : (Stacks.CategoryTheory.presheafOfCategories ((spaceRestriction B V.left.obj V.left.property R.space
      R.toBase).toFunctor ⋙ typeToCat)).obj) :
    Over (Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)) :=
  Over.mk (Over.homMk (ObjectProperty.homMk (brA e)) (by
    ext
    exact brA_comp hτ e) : (Over.map V.hom).obj e.base ⟶ Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A))

/-- The functor from the category of elements to the slice over the atlas. -/
private noncomputable def brK (hAU : B.Contains A.U)
    (hτ : ∀ (T : Scheme.{u}) (h : T ⟶ V.left.obj), 𝒳.str ((τ.app (.mk (op T))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (T ⟶ V.left.obj)) from ⟨⟨h⟩⟩)) = h ≫ V.hom.hom) :
    (Stacks.CategoryTheory.presheafOfCategories ((spaceRestriction B V.left.obj V.left.property R.space
      R.toBase).toFunctor ⋙ typeToCat)).obj ⥤ Over (Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)) where
  obj := brY hAU hτ
  map {e e'} g := Over.homMk ((Over.map V.hom).map g.base) (by
    ext
    exact (brA_map g).symm)
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

/-- `brK` lies over `Over.map V.hom`. -/
private theorem brK_comp_forget (hAU : B.Contains A.U)
    (hτ : ∀ (T : Scheme.{u}) (h : T ⟶ V.left.obj), 𝒳.str ((τ.app (.mk (op T))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (T ⟶ V.left.obj)) from ⟨⟨h⟩⟩)) = h ≫ V.hom.hom) :
    brK (R := R) hAU hτ ⋙ Over.forget _ =
      (Stacks.CategoryTheory.presheafOfCategories ((spaceRestriction B V.left.obj V.left.property R.space
        R.toBase).toFunctor ⋙ typeToCat)).p ⋙ Over.map V.hom :=
  rfl

end Bridge

/-- `toCoGroth` is faithful. -/
private theorem toCoGroth_map_injective {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}}
    {hS : B.Contains S} {𝒳 : StackOver S} {a b : ToBigFppfObj B S hS 𝒳} {f g : a ⟶ b}
    (h : (toCoGroth B S hS 𝒳).map f = (toCoGroth B S hS 𝒳).map g) : f = g := by
  rw [toCoGroth_def] at h
  have hb : (show ToBigFppfHom a b from f).base = (show ToBigFppfHom a b from g).base := by
    ext
    exact congrArg Pseudofunctor.CoGrothendieck.Hom.base h
  refine ToBigFppfHom.ext hb ?_
  exact Pseudofunctor.CoGrothendieck.Hom.congr h


/-- Inverting the vertical sides of a commutative square of isomorphisms. -/
private theorem inv_comm_of_comm {𝒞 : Type*} [Category 𝒞] {a b c d : 𝒞} (θ : a ⟶ b)
    (θ' : c ⟶ d) (hθ : IsIso θ) (hθ' : IsIso θ') (f : a ⟶ c) (g : b ⟶ d)
    (h : f ≫ θ' = θ ≫ g) : g ≫ inv θ' = inv θ ≫ f := by
  rw [IsIso.eq_inv_comp, ← Category.assoc, IsIso.comp_inv_eq, h]

/-- Conjugating by `eqToHom` of self-equalities does nothing. -/
private theorem eqToHom_comp_comp_eqToHom_self {𝒞 : Type*} [Category 𝒞] {X Y : 𝒞} (p : X = X)
    (q : Y = Y) (f : X ⟶ Y) : eqToHom p ≫ f ≫ eqToHom q = f := by
  simp

section Bridge2

variable {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {𝒳 : StackOver S}
  {A : SmoothAtlas 𝒳.X.toSchPseudofunctor} {V : Stacks.AlgebraicGeometry.BigFppfOver B S hS}
  {τ : (schemeStack V.left.obj).toSchPseudofunctor.StrongTrans 𝒳.X.toSchPseudofunctor}
  {R : SpaceRep A.map τ}

/-- The vertical morphism of the Grothendieck construction of `h_V` from the second component of
`brC e` to the point of `h_V` given by the structure map of the base of `e`. -/
private noncomputable def brσ
    (e : (Stacks.CategoryTheory.presheafOfCategories ((spaceRestriction B V.left.obj V.left.property R.space
      R.toBase).toFunctor ⋙ typeToCat)).obj) :
    (⟨e.base.left.obj, (brC e).snd⟩ :
        Pseudofunctor.CoGrothendieck (schemeStack V.left.obj).toSchPseudofunctor) ⟶
      (siteToSchemeStack B V.left.property).obj e.base :=
  ⟨𝟙 _, homOfEq (yoneda.obj V.left.obj) ((brC_snd e).trans
    ((Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj (P := yoneda.obj V.left.obj)
      (𝟙 e.base.left.obj).op.toLoc
      (show ULift.{u + 1} (Discrete (e.base.left.obj ⟶ V.left.obj)) from
        ⟨⟨e.base.hom.hom⟩⟩)).trans (Category.id_comp e.base.hom.hom)).symm)⟩

/-- The vertical morphism of the Grothendieck construction of `𝒳` given by the structure
isomorphism of `brC e`. -/
private noncomputable def brV
    (e : (Stacks.CategoryTheory.presheafOfCategories ((spaceRestriction B V.left.obj V.left.property R.space
      R.toBase).toFunctor ⋙ typeToCat)).obj) :
    (Pseudofunctor.CoGrothendieck.map A.map).obj
        (⟨e.base.left.obj, (brC e).fst⟩ :
          Pseudofunctor.CoGrothendieck (schemeStack A.U).toSchPseudofunctor) ⟶
      (Pseudofunctor.CoGrothendieck.map τ).obj
        (⟨e.base.left.obj, (brC e).snd⟩ :
          Pseudofunctor.CoGrothendieck (schemeStack V.left.obj).toSchPseudofunctor) :=
  ⟨𝟙 _, (brC e).iso.hom ≫ (𝒳.X.toSchPseudofunctor.mapId ⟨op e.base.left.obj⟩).inv.toNatTrans.app
    ((τ.app ⟨op e.base.left.obj⟩).toFunctor.obj (brC e).snd)⟩

/-- The comparison morphism, at an object `e` of the category of elements, from the atlas point
to the point of `τ`. -/
private noncomputable def brθ (hAU : B.Contains A.U)
    (hτ : ∀ (T : Scheme.{u}) (h : T ⟶ V.left.obj), 𝒳.str ((τ.app (.mk (op T))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (T ⟶ V.left.obj)) from ⟨⟨h⟩⟩)) = h ≫ V.hom.hom)
    (e : (Stacks.CategoryTheory.presheafOfCategories ((spaceRestriction B V.left.obj V.left.property R.space
      R.toBase).toFunctor ⋙ typeToCat)).obj) :
    (pointFunctor B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A)).obj
        ((Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)).iteratedSliceForward.obj (brY hAU hτ e)) ⟶
      (pointFunctor B S hS 𝒳 V.left.property V.hom.hom τ hτ).obj e.base :=
  show ToBigFppfHom _ _ from
  { base := Over.homMk (𝟙 _ ≫ 𝟙 _) (by
      ext
      change 𝟙 e.base.left.obj ≫ 𝟙 e.base.left.obj ≫ (e.base.hom.hom ≫ V.hom.hom) =
        brA e ≫ 𝒳.atlasStr A
      rw [brA_comp hτ e]
      simp)
    fiber := (brV e ≫ (Pseudofunctor.CoGrothendieck.map τ).map (brσ e)).fiber }

/-- `brθ` is natural. -/
private theorem brθ_naturality (hAU : B.Contains A.U)
    (hτ : ∀ (T : Scheme.{u}) (h : T ⟶ V.left.obj), 𝒳.str ((τ.app (.mk (op T))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (T ⟶ V.left.obj)) from ⟨⟨h⟩⟩)) = h ≫ V.hom.hom)
    {e e' : (Stacks.CategoryTheory.presheafOfCategories ((spaceRestriction B V.left.obj V.left.property R.space
      R.toBase).toFunctor ⋙ typeToCat)).obj} (g : e ⟶ e') :
    (pointFunctor B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A)).map
        ((Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)).iteratedSliceForward.map
          ((brK hAU hτ).map g)) ≫ brθ hAU hτ e' =
      brθ hAU hτ e ≫ (pointFunctor B S hS 𝒳 V.left.property V.hom.hom τ hτ).map g.base := by
  apply toCoGroth_map_injective
  let n : brC e ⟶ (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A.map τ g.base.left.hom.op).obj
      (brC e') := R.natHom g.base.left.hom (brPt_map g)
  have h1 : (siteToSchemeStack B hAU).map ((Stacks.AlgebraicGeometry.siteObject B S hS hAU
      (𝒳.atlasStr A)).iteratedSliceForward.map ((brK hAU hτ).map g)) =
      (show (⟨e.base.left.obj, (brC e).fst⟩ :
          Pseudofunctor.CoGrothendieck (schemeStack A.U).toSchPseudofunctor) ⟶
          ⟨e'.base.left.obj, (brC e').fst⟩ from ⟨g.base.left.hom, n.fst⟩) :=
    schemeStack_hom_ext rfl
  have h2 : (Pseudofunctor.CoGrothendieck.map A.map).map
      (show (⟨e.base.left.obj, (brC e).fst⟩ :
          Pseudofunctor.CoGrothendieck (schemeStack A.U).toSchPseudofunctor) ⟶
          ⟨e'.base.left.obj, (brC e').fst⟩ from ⟨g.base.left.hom, n.fst⟩) ≫ brV e' =
      brV e ≫ (Pseudofunctor.CoGrothendieck.map τ).map
      (show (⟨e.base.left.obj, (brC e).snd⟩ :
          Pseudofunctor.CoGrothendieck (schemeStack V.left.obj).toSchPseudofunctor) ⟶
          ⟨e'.base.left.obj, (brC e').snd⟩ from ⟨g.base.left.hom, n.snd⟩) :=
    (fibreVert_comm_iff A.map τ g.base.left.hom (brC e) (brC e') n.fst n.snd).2 n.w
  have h3 : (show (⟨e.base.left.obj, (brC e).snd⟩ :
          Pseudofunctor.CoGrothendieck (schemeStack V.left.obj).toSchPseudofunctor) ⟶
          ⟨e'.base.left.obj, (brC e').snd⟩ from ⟨g.base.left.hom, n.snd⟩) ≫ brσ e' =
      brσ e ≫ (siteToSchemeStack B V.left.property).map g.base :=
    schemeStack_hom_ext (by
      change g.base.left.hom ≫ 𝟙 _ = 𝟙 _ ≫ g.base.left.hom
      simp)
  have key : (Pseudofunctor.CoGrothendieck.map A.map).map ((siteToSchemeStack B hAU).map
      ((Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)).iteratedSliceForward.map ((brK hAU hτ).map g))) ≫
      brV e' ≫ (Pseudofunctor.CoGrothendieck.map τ).map (brσ e') =
      (brV e ≫ (Pseudofunctor.CoGrothendieck.map τ).map (brσ e)) ≫
        (Pseudofunctor.CoGrothendieck.map τ).map ((siteToSchemeStack B V.left.property).map g.base) := by
    refine (congrArg (fun x => (Pseudofunctor.CoGrothendieck.map A.map).map x ≫
      brV e' ≫ (Pseudofunctor.CoGrothendieck.map τ).map (brσ e')) h1).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (fun x => x ≫ (Pseudofunctor.CoGrothendieck.map τ).map (brσ e')) h2).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine congrArg (fun x => brV e ≫ x) ?_
    exact ((Pseudofunctor.CoGrothendieck.map τ).map_comp _ _).symm.trans
      ((congrArg (Pseudofunctor.CoGrothendieck.map τ).map h3).trans
        ((Pseudofunctor.CoGrothendieck.map τ).map_comp _ _))
  have hl := (toCoGroth B S hS 𝒳).map_comp
    ((pointFunctor B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A)).map
      ((Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)).iteratedSliceForward.map ((brK hAU hτ).map g)))
    (brθ hAU hτ e')
  have hr := (toCoGroth B S hS 𝒳).map_comp (brθ hAU hτ e)
    ((pointFunctor B S hS 𝒳 V.left.property V.hom.hom τ hτ).map g.base)
  rw [toCoGroth_def] at hl hr ⊢
  exact hl.trans (key.trans hr.symm)
/-- `brθ e` lies over the identity of `W` over `S`. -/
private theorem brθ_isHomLift (hAU : B.Contains A.U)
    (hτ : ∀ (T : Scheme.{u}) (h : T ⟶ V.left.obj), 𝒳.str ((τ.app (.mk (op T))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (T ⟶ V.left.obj)) from ⟨⟨h⟩⟩)) = h ≫ V.hom.hom)
    (e : (Stacks.CategoryTheory.presheafOfCategories ((spaceRestriction B V.left.obj V.left.property R.space
      R.toBase).toFunctor ⋙ typeToCat)).obj) :
    (toBigFppfProj B S hS 𝒳).IsHomLift (𝟙 ((Over.map V.hom).obj e.base)) (brθ hAU hτ e) := by
  have ha : (toBigFppfProj B S hS 𝒳).obj ((pointFunctor B S hS 𝒳 hAU (𝒳.atlasStr A) A.map
      (str_atlasMap 𝒳 A)).obj ((Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)).iteratedSliceForward.obj
        (brY hAU hτ e))) = (Over.map V.hom).obj e.base := by
    rw [toBigFppfProj_obj]
    refine congrArg Over.mk ?_
    ext
    exact brA_comp hτ e
  refine IsHomLift.of_fac' _ _ _ ha (toBigFppfProj_obj B S hS 𝒳 _) ?_
  rw [toBigFppfProj_map]
  ext
  simp
  rw [show (brθ hAU hτ e).base.left.hom = 𝟙 _ ≫ 𝟙 _ from rfl]
  simp
  erw [Category.id_comp, eqToHom_trans]

/-- `brθ e` is an isomorphism. -/
private theorem brθ_isIso (hAU : B.Contains A.U)
    (hτ : ∀ (T : Scheme.{u}) (h : T ⟶ V.left.obj), 𝒳.str ((τ.app (.mk (op T))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (T ⟶ V.left.obj)) from ⟨⟨h⟩⟩)) = h ≫ V.hom.hom)
    (e : (Stacks.CategoryTheory.presheafOfCategories ((spaceRestriction B V.left.obj V.left.property R.space
      R.toBase).toFunctor ⋙ typeToCat)).obj) : IsIso (brθ hAU hτ e) := by
  have := brθ_isHomLift hAU hτ e
  have := (toBigFppfProj_isFiberedInGroupoids B S hS 𝒳).isStronglyCartesian_homLift
    (𝟙 ((Over.map V.hom).obj e.base)) (brθ hAU hτ e)
  exact Functor.IsStronglyCartesian.isIso_of_base_isIso (toBigFppfProj B S hS 𝒳)
    (𝟙 ((Over.map V.hom).obj e.base)) (brθ hAU hτ e)

/-- The 2-cell filling the square of the comparison functor: the inverse of `brθ`. -/
private noncomputable def brt (hAU : B.Contains A.U)
    (hτ : ∀ (T : Scheme.{u}) (h : T ⟶ V.left.obj), 𝒳.str ((τ.app (.mk (op T))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (T ⟶ V.left.obj)) from ⟨⟨h⟩⟩)) = h ≫ V.hom.hom) :
    (Stacks.CategoryTheory.presheafOfCategories ((spaceRestriction B V.left.obj V.left.property R.space
      R.toBase).toFunctor ⋙ typeToCat)).p ⋙ pointFunctor B S hS 𝒳 V.left.property V.hom.hom τ hτ ≅
      brK hAU hτ ⋙ ((Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)).iteratedSliceForward ⋙
        pointFunctor B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A)) :=
  NatIso.ofComponents (fun e => (@asIso _ _ _ _ (brθ hAU hτ e) (brθ_isIso hAU hτ e)).symm)
    (fun {e e'} g => inv_comm_of_comm _ _ (brθ_isIso hAU hτ e) (brθ_isIso hAU hτ e') _ _
      (brθ_naturality hAU hτ g))

/-- The comparison functor from the category of elements to the 2-fibre product. -/
private noncomputable def brKK (hAU : B.Contains A.U)
    (hτ : ∀ (T : Scheme.{u}) (h : T ⟶ V.left.obj), 𝒳.str ((τ.app (.mk (op T))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (T ⟶ V.left.obj)) from ⟨⟨h⟩⟩)) = h ≫ V.hom.hom) :
    (Stacks.CategoryTheory.presheafOfCategories ((spaceRestriction B V.left.obj V.left.property R.space
      R.toBase).toFunctor ⋙ typeToCat)).obj ⥤ Stacks.CategoryTheory.TwoFibreProductOver (Over.map V.hom)
      (Over.forget (Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A))) (toBigFppfProj B S hS 𝒳)
      (pointFunctor B S hS 𝒳 V.left.property V.hom.hom τ hτ)
      ((Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)).iteratedSliceForward ⋙
        pointFunctor B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A)) :=
  Stacks.CategoryTheory.TwoFibreProductOver.lift _ _ _ _ _ ((Stacks.CategoryTheory.presheafOfCategories ((spaceRestriction B V.left.obj V.left.property R.space
      R.toBase).toFunctor ⋙ typeToCat)).p ⋙ Over.map V.hom) (Stacks.CategoryTheory.presheafOfCategories ((spaceRestriction B V.left.obj V.left.property R.space
      R.toBase).toFunctor ⋙ typeToCat)).p (brK hAU hτ) rfl
    (brK_comp_forget hAU hτ) (brt hAU hτ) (fun e => by
      have := brθ_isHomLift (R := R) hAU hτ e
      have := brθ_isIso (R := R) hAU hτ e
      change (toBigFppfProj B S hS 𝒳).IsHomLift (𝟙 ((Over.map V.hom).obj e.base))
        (inv (brθ hAU hτ e))
      infer_instance)

/-- The comparison functor is faithful. -/
private theorem brKK_faithful (hAU : B.Contains A.U)
    (hτ : ∀ (T : Scheme.{u}) (h : T ⟶ V.left.obj), 𝒳.str ((τ.app (.mk (op T))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (T ⟶ V.left.obj)) from ⟨⟨h⟩⟩)) = h ≫ V.hom.hom) : (brKK (R := R) hAU hτ).Faithful where
  map_injective {e e'} {g g'} h := by
    have hb : g.base = g'.base := congrArg Stacks.CategoryTheory.TwoFibreProductOver.Hom.a h
    exact Stacks.CategoryTheory.PresheafOfCategories.elements_hom_ext g g' hb

/-- The two components of a morphism of the 2-fibre product between images of the comparison
functor lie over the same morphism of schemes. -/
private theorem brKK_hbl (hAU : B.Contains A.U)
    (hτ : ∀ (T : Scheme.{u}) (h : T ⟶ V.left.obj), 𝒳.str ((τ.app (.mk (op T))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (T ⟶ V.left.obj)) from ⟨⟨h⟩⟩)) = h ≫ V.hom.hom)
    {e e' : (Stacks.CategoryTheory.presheafOfCategories ((spaceRestriction B V.left.obj V.left.property R.space
      R.toBase).toFunctor ⋙ typeToCat)).obj} (Φ : (brKK (R := R) hAU hτ).obj e ⟶ (brKK hAU hτ).obj e') :
    Φ.b.left.left.hom = (show e.base ⟶ e'.base from Φ.a).left.hom := by
  have e1 := congrArg (fun f => f.left.hom) Φ.hbase_eq
  have e2 := Φ.hb
  have e3 := congrArg (fun f => f.left.hom)
    (IsHomLift.fac' (Over.forget (Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A))) Φ.hbase Φ.b)
  simp at e1 e3
  rw [e1] at e3
  exact e3.trans (eqToHom_comp_comp_eqToHom_self _ _ _)

/-- A morphism of the 2-fibre product between the images of `e` and `e'` under the comparison
functor forces the point named by `e` to be the restriction of the point named by `e'`. -/
private theorem brPt_eq_of_hom (hAU : B.Contains A.U)
    (hτ : ∀ (T : Scheme.{u}) (h : T ⟶ V.left.obj), 𝒳.str ((τ.app (.mk (op T))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (T ⟶ V.left.obj)) from ⟨⟨h⟩⟩)) = h ≫ V.hom.hom)
    {e e' : (Stacks.CategoryTheory.presheafOfCategories ((spaceRestriction B V.left.obj V.left.property R.space
      R.toBase).toFunctor ⋙ typeToCat)).obj} (Φ : (brKK (R := R) hAU hτ).obj e ⟶ (brKK hAU hτ).obj e') :
    brPt e = R.space.map (show e.base ⟶ e'.base from Φ.a).left.hom.op (brPt e') := by
  let a : e.base ⟶ e'.base := Φ.a
  let u := a.left.hom
  have hbl : Φ.b.left.left.hom = u := brKK_hbl hAU hτ Φ
  have hA : brA e = u ≫ brA e' := by
    have h := congrArg (fun f => f.left.hom) (Over.w Φ.b)
    change Φ.b.left.left.hom ≫ brA e' = brA e at h
    rw [hbl] at h
    exact h.symm
  have hW : e.base.hom.hom = u ≫ e'.base.hom.hom :=
    (congrArg (fun f => f.hom) (Over.w a)).symm
  let n₁ : (brC e).fst ⟶ ((schemeStack A.U).toSchPseudofunctor.map u.op.toLoc).toFunctor.obj
      (brC e').fst :=
    homOfEq (yoneda.obj A.U) (hA.trans (Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj
      (P := yoneda.obj A.U) u.op.toLoc (brC e').fst).symm)
  let n₂ : (brC e).snd ⟶ ((schemeStack V.left.obj).toSchPseudofunctor.map
      u.op.toLoc).toFunctor.obj (brC e').snd :=
    homOfEq (yoneda.obj V.left.obj) ((brC_snd e).trans (hW.trans
      ((congrArg (fun k => u ≫ k) (brC_snd e').symm).trans
        (Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj
          (P := yoneda.obj V.left.obj) u.op.toLoc (brC e').snd).symm)))
  have hsq : (Pseudofunctor.CoGrothendieck.map A.map).map
      (show (⟨e.base.left.obj, (brC e).fst⟩ :
          Pseudofunctor.CoGrothendieck (schemeStack A.U).toSchPseudofunctor) ⟶
          ⟨e'.base.left.obj, (brC e').fst⟩ from ⟨u, n₁⟩) ≫ brV e' =
      brV e ≫ (Pseudofunctor.CoGrothendieck.map τ).map
      (show (⟨e.base.left.obj, (brC e).snd⟩ :
          Pseudofunctor.CoGrothendieck (schemeStack V.left.obj).toSchPseudofunctor) ⟶
          ⟨e'.base.left.obj, (brC e').snd⟩ from ⟨u, n₂⟩) := by
    have := brθ_isIso (R := R) hAU hτ e
    have := brθ_isIso (R := R) hAU hτ e'
    have hw0 : (pointFunctor B S hS 𝒳 V.left.property V.hom.hom τ hτ).map a ≫
        inv (brθ hAU hτ e') = inv (brθ hAU hτ e) ≫
        ((Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)).iteratedSliceForward ⋙
          pointFunctor B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A)).map Φ.b := Φ.w
    have hw1 := inv_comm_of_comm _ _ inferInstance inferInstance _ _ hw0
    have hw2 : ((Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)).iteratedSliceForward ⋙
          pointFunctor B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A)).map Φ.b ≫
        brθ hAU hτ e' =
        brθ hAU hτ e ≫ (pointFunctor B S hS 𝒳 V.left.property V.hom.hom τ hτ).map a := by
      simp only [IsIso.inv_inv] at hw1
      exact hw1
    have hc := congrArg (toCoGroth B S hS 𝒳).map hw2
    have h4 := ((toCoGroth B S hS 𝒳).map_comp _ _).symm.trans
      (hc.trans ((toCoGroth B S hS 𝒳).map_comp _ _))
    rw [toCoGroth_def] at h4
    have h5 : (Pseudofunctor.CoGrothendieck.map A.map).map ((siteToSchemeStack B hAU).map
        ((Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)).iteratedSliceForward.map Φ.b)) ≫
        (brV e' ≫ (Pseudofunctor.CoGrothendieck.map τ).map (brσ e')) =
        (brV e ≫ (Pseudofunctor.CoGrothendieck.map τ).map (brσ e)) ≫
        (Pseudofunctor.CoGrothendieck.map τ).map ((siteToSchemeStack B V.left.property).map a) :=
      h4
    have h1 : (siteToSchemeStack B hAU).map
        ((Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)).iteratedSliceForward.map Φ.b) =
        (show (⟨e.base.left.obj, (brC e).fst⟩ :
          Pseudofunctor.CoGrothendieck (schemeStack A.U).toSchPseudofunctor) ⟶
          ⟨e'.base.left.obj, (brC e').fst⟩ from ⟨u, n₁⟩) :=
      schemeStack_hom_ext hbl
    have h3 : (show (⟨e.base.left.obj, (brC e).snd⟩ :
          Pseudofunctor.CoGrothendieck (schemeStack V.left.obj).toSchPseudofunctor) ⟶
          ⟨e'.base.left.obj, (brC e').snd⟩ from ⟨u, n₂⟩) ≫ brσ e' =
        brσ e ≫ (siteToSchemeStack B V.left.property).map a :=
      schemeStack_hom_ext (by
        change u ≫ 𝟙 _ = 𝟙 _ ≫ u
        simp)
    have hσ : IsIso (brσ e') :=
      ⟨⟨⟨𝟙 _, homOfEq (yoneda.obj V.left.obj) ((Category.id_comp _).symm.trans
          ((congrArg (fun k => 𝟙 _ ≫ k) (brC_snd e').symm).trans
          (Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj (P := yoneda.obj V.left.obj)
            (𝟙 e'.base.left.obj).op.toLoc (brC e').snd).symm))⟩,
        schemeStack_hom_ext (Category.id_comp _), schemeStack_hom_ext (Category.id_comp _)⟩⟩
    refine (cancel_mono ((Pseudofunctor.CoGrothendieck.map τ).map (brσ e'))).1 ?_
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (fun x => (Pseudofunctor.CoGrothendieck.map A.map).map x ≫
      brV e' ≫ (Pseudofunctor.CoGrothendieck.map τ).map (brσ e')) h1.symm).trans ?_
    refine h5.trans ?_
    refine (Category.assoc _ _ _).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine congrArg (fun x => brV e ≫ x) ?_
    exact ((Pseudofunctor.CoGrothendieck.map τ).map_comp _ _).symm.trans
      ((congrArg (Pseudofunctor.CoGrothendieck.map τ).map h3.symm).trans
        ((Pseudofunctor.CoGrothendieck.map τ).map_comp _ _))
  have hw : (A.map.app ⟨op e.base.left.obj⟩).toFunctor.map n₁ ≫
      (TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} A.map τ u.op (brC e')).hom =
      (brC e).iso.hom ≫ (τ.app ⟨op e.base.left.obj⟩).toFunctor.map n₂ :=
    (fibreVert_comm_iff A.map τ u (brC e) (brC e') n₁ n₂).1 hsq
  let N : brC e ⟶ (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A.map τ u.op).obj (brC e') :=
    ⟨n₁, n₂, hw⟩
  have := R.isEquivalence (op e.base.left.obj)
  let M := (R.equiv (op e.base.left.obj)).preimage
    (N ≫ (R.naturality u.op).inv.app
      (show ULift.{u + 1} (Discrete (R.space.obj (op e'.base.left.obj))) from ⟨⟨brPt e'⟩⟩))
  exact (hom_eq R.space M).trans (Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj
    (P := R.space) u.op.toLoc
    (show ULift.{u + 1} (Discrete (R.space.obj (op e'.base.left.obj))) from ⟨⟨brPt e'⟩⟩))

/-- The comparison functor is full: a morphism of the 2-fibre product between two objects in its
image comes from a morphism of the category of elements. -/
private theorem brKK_full (hAU : B.Contains A.U)
    (hτ : ∀ (T : Scheme.{u}) (h : T ⟶ V.left.obj), 𝒳.str ((τ.app (.mk (op T))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (T ⟶ V.left.obj)) from ⟨⟨h⟩⟩)) = h ≫ V.hom.hom) : (brKK (R := R) hAU hτ).Full := by
  refine ⟨fun {e e'} Φ => ?_⟩
  have key := brPt_eq_of_hom hAU hτ Φ
  refine ⟨⟨Φ.a, Discrete.eqToHom (Subtype.ext key)⟩, ?_⟩
  apply Stacks.CategoryTheory.TwoFibreProductOver.Hom.ext'
  · rfl
  · ext
    exact (brKK_hbl hAU hτ Φ).symm

/-- The comparison functor is essentially surjective: every object of the 2-fibre product is
isomorphic to the image of a point of `R`. -/
private theorem brKK_essSurj (hAU : B.Contains A.U)
    (hτ : ∀ (T : Scheme.{u}) (h : T ⟶ V.left.obj), 𝒳.str ((τ.app (.mk (op T))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (T ⟶ V.left.obj)) from ⟨⟨h⟩⟩)) = h ≫ V.hom.hom) : (brKK (R := R) hAU hτ).EssSurj := by
  refine ⟨fun P => ?_⟩
  obtain ⟨base, x, ⟨yl, yr, yh⟩, hx, hy, iso, vert⟩ := P
  change (Over.map V.hom).obj x = base at hx
  subst hx
  change yl = (Over.map V.hom).obj x at hy
  subst hy
  have hβh : (show ToBigFppfHom _ _ from iso.hom).base.left.hom = 𝟙 _ := by
    have h0 := IsHomLift.fac' (toBigFppfProj B S hS 𝒳) (𝟙 ((Over.map V.hom).obj x)) iso.hom
    rw [toBigFppfProj_map] at h0
    have hf := congrArg (fun f => f.left.hom) h0
    simp only [Over.comp_left, ObjectProperty.FullSubcategory.comp_hom, Over.eqToHom_left,
      ObjectProperty.eqToHom_hom, Category.id_comp] at hf
    simp only [eqToHom_comp_iff, comp_eqToHom_iff, eqToHom_trans] at hf
    exact hf.trans (eqToHom_refl _ _)
  have hβ : (show ToBigFppfHom _ _ from iso.inv).base.left.hom = 𝟙 _ := by
    have h := congrArg (fun f => (show ToBigFppfHom _ _ from f).base.left.hom) iso.hom_inv_id
    change (show ToBigFppfHom _ _ from iso.hom).base.left.hom ≫
      (show ToBigFppfHom _ _ from iso.inv).base.left.hom = 𝟙 _ at h
    exact (Category.id_comp _).symm.trans ((congrArg (fun k => k ≫ _) hβh.symm).trans h)
  have := 𝒳.X.isGroupoid x.left.obj
  let ci : (A.map.app ⟨op x.left.obj⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (x.left.obj ⟶ A.U)) from ⟨⟨yh.left.hom⟩⟩) ⟶
      (τ.app ⟨op x.left.obj⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (x.left.obj ⟶ V.left.obj)) from ⟨⟨x.hom.hom⟩⟩) :=
    (show ToBigFppfHom _ _ from iso.inv).fiber ≫
      eqToHom (congrArg (fun k => (𝒳.X.toSchPseudofunctor.map k.op.toLoc).toFunctor.obj
        ((τ.app ⟨op x.left.obj⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (x.left.obj ⟶ V.left.obj)) from ⟨⟨x.hom.hom⟩⟩))) hβ) ≫
      (𝒳.X.toSchPseudofunctor.mapId ⟨op x.left.obj⟩).hom.toNatTrans.app _
  let c : TauCeti.Stack.twoFiberProduct.Fiber.{u + 1, u} A.map τ (op x.left.obj) :=
    ⟨_, _, asIso ci⟩
  have := R.isEquivalence (op x.left.obj)
  let r0 := (R.equiv (op x.left.obj)).objPreimage c
  let ι := (R.equiv (op x.left.obj)).objObjPreimageIso c
  have hmem : r0.down.as ∈ (spaceRestriction B V.left.obj V.left.property R.space
      R.toBase).obj (op x) :=
    (mem_spaceRestriction_iff _ _ _ _ _ _ _).2 (hom_eq (yoneda.obj V.left.obj) ι.hom.snd)
  let e : (Stacks.CategoryTheory.presheafOfCategories ((spaceRestriction B V.left.obj V.left.property R.space
      R.toBase).toFunctor ⋙ typeToCat)).obj := ⟨x, Discrete.mk ⟨r0.down.as, hmem⟩⟩
  have hA : brA e = yh.left.hom := hom_eq (yoneda.obj A.U) ι.hom.fst
  let Φb : brY hAU hτ e ⟶
      (⟨(Over.map V.hom).obj x, yr, yh⟩ : Over (Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A))) :=
    (Over.isoMk (f := brY hAU hτ e)
      (g := (⟨(Over.map V.hom).obj x, yr, yh⟩ : Over (Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A))))
      (Iso.refl _) (by
      change (𝟙 _ ≫ yh : (Over.map V.hom).obj x ⟶ Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)) =
        (brY hAU hτ e).hom
      ext
      exact (congrArg (fun k => k.left.hom) (Category.id_comp yh)).trans hA.symm)).hom
  refine ⟨e, ⟨@asIso _ _ _ _ (Stacks.CategoryTheory.TwoFibreProductOver.Hom.mk' (P := (brKK hAU hτ).obj e)
    (𝟙 x) Φb ?_ ?_) ?_⟩⟩
  · simp only [Φb]
    rfl
  · have := brθ_isIso (R := R) hAU hτ e
    refine (congrArg (fun k => k ≫ iso.hom) (CategoryTheory.Functor.map_id _ _)).trans
      ((Category.id_comp _).trans ?_)
    change iso.hom = inv (brθ hAU hτ e) ≫ _
    refine (IsIso.eq_inv_comp _).2 ?_
    have hmain : ((Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)).iteratedSliceForward ⋙
        pointFunctor B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A)).map Φb ≫ iso.inv =
        brθ hAU hτ e := by
      apply toCoGroth_map_injective
      rw [(toCoGroth B S hS 𝒳).map_comp, toCoGroth_def]
      have s1 : (siteToSchemeStack B hAU).map
          ((Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)).iteratedSliceForward.map Φb) =
          (Pseudofunctor.CoGrothendieck.ι (schemeStack A.U).toSchPseudofunctor
            x.left.obj).map ι.hom.fst :=
        schemeStack_hom_ext rfl
      have s3 : (⟨(show ToBigFppfHom _ _ from iso.inv).base.left.hom,
            (show ToBigFppfHom _ _ from iso.inv).fiber⟩ :
            (Pseudofunctor.CoGrothendieck.ι 𝒳.X.toSchPseudofunctor x.left.obj).obj _ ⟶
            (Pseudofunctor.CoGrothendieck.ι 𝒳.X.toSchPseudofunctor x.left.obj).obj _) =
          (Pseudofunctor.CoGrothendieck.ι 𝒳.X.toSchPseudofunctor x.left.obj).map ci := by
        refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ hβ ?_
        have hid : (𝒳.X.toSchPseudofunctor.mapId ⟨op x.left.obj⟩).hom.toNatTrans.app
              ((τ.app ⟨op x.left.obj⟩).toFunctor.obj
                (show ULift.{u + 1} (Discrete (x.left.obj ⟶ V.left.obj)) from ⟨⟨x.hom.hom⟩⟩)) ≫
            (𝒳.X.toSchPseudofunctor.mapId ⟨op x.left.obj⟩).inv.toNatTrans.app
              ((τ.app ⟨op x.left.obj⟩).toFunctor.obj
                (show ULift.{u + 1} (Discrete (x.left.obj ⟶ V.left.obj)) from ⟨⟨x.hom.hom⟩⟩)) =
            𝟙 _ :=
          Iso.hom_inv_id_app (Cat.Hom.toNatIso _) _
        change (show ToBigFppfHom _ _ from iso.inv).fiber = _
        simp only [Pseudofunctor.CoGrothendieck.ι_map_fiber, ci]
        refine Eq.symm ((congrArg (fun k => k ≫ eqToHom _) ((Category.assoc _ _ _).trans
          (congrArg (fun k => (show ToBigFppfHom _ _ from iso.inv).fiber ≫ k)
            ((Category.assoc _ _ _).trans ((congrArg (fun k => eqToHom _ ≫ k) hid).trans
              (Category.comp_id _)))))).trans ?_)
        exact (Category.assoc _ _ _).trans ((congrArg (fun k => _ ≫ k) (eqToHom_trans _ _)).trans
          ((congrArg (fun k => _ ≫ k) (eqToHom_refl _ _)).trans (Category.comp_id _)))
      have s4 : brσ e = (Pseudofunctor.CoGrothendieck.ι (schemeStack V.left.obj).toSchPseudofunctor
          x.left.obj).map ι.hom.snd :=
        schemeStack_hom_ext rfl
      have h7 := ((Pseudofunctor.CoGrothendieck.ι 𝒳.X.toSchPseudofunctor x.left.obj).map_comp
        _ _).symm.trans ((congrArg (Pseudofunctor.CoGrothendieck.ι 𝒳.X.toSchPseudofunctor
          x.left.obj).map ι.hom.w).trans
          ((Pseudofunctor.CoGrothendieck.ι 𝒳.X.toSchPseudofunctor x.left.obj).map_comp _ _))
      refine (congrArg₂ (fun f g => f ≫ g)
        ((congrArg (Pseudofunctor.CoGrothendieck.map A.map).map s1).trans
          (cg_map_ι A.map x.left.obj ι.hom.fst)) s3).trans ?_
      refine h7.trans ?_
      exact congrArg (fun k => brV e ≫ k) ((cg_map_ι τ x.left.obj ι.hom.snd).symm.trans
        (congrArg (Pseudofunctor.CoGrothendieck.map τ).map s4.symm))
    exact (congrArg (fun k => k ≫ iso.hom) hmain.symm).trans ((Category.assoc _ _ _).trans
      ((congrArg (fun k => _ ≫ k) iso.inv_hom_id).trans (Category.comp_id _)))
  · exact Stacks.CategoryTheory.TwoFibreProductOver.isIso_of_isIso_components (h₁ := show IsIso (𝟙 x) from inferInstance)
      (h₂ := show IsIso Φb from inferInstance) ..

end Bridge2

/-- **The 2-fibre product of two point functors.** Let `A` be a smooth atlas of `𝒳` with `A.U`
in `B`, `V` a scheme of `B` over `S`, `τ : h_V ⟶ 𝒳` a morphism preserving structure maps, and
`R` an algebraic space representing `A.map ×_𝒳 τ`. The first projection of the 2-fibre product
of the point functor of `τ` (on the site of `V`) with the point functor of `A.map` (on the
slice over `A.U`) is equivalent over the site of `V` to the category of elements of the
restriction of `R` to that site. -/
@[blueprint "def.stack_layer.stacks_bridge.atlas_point_bridge"]
theorem nonempty_equivalenceOver_pointFunctor
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (𝒳 : StackOver S)
    (A : SmoothAtlas 𝒳.X.toSchPseudofunctor) (hAU : B.Contains A.U)
    (V : Stacks.AlgebraicGeometry.BigFppfOver B S hS)
    (τ : (schemeStack V.left.obj).toSchPseudofunctor.StrongTrans 𝒳.X.toSchPseudofunctor)
    (hτ : ∀ (T : Scheme.{u}) (h : T ⟶ V.left.obj), 𝒳.str ((τ.app (.mk (op T))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (T ⟶ V.left.obj)) from ⟨⟨h⟩⟩)) = h ≫ V.hom.hom)
    (R : SpaceRep A.map τ) :
    Nonempty (Stacks.StacksRepresentableCFG.EquivalenceOver
      (Stacks.CategoryTheory.TwoFibreProductOver.fst (Over.map V.hom)
        (Over.forget (Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)))
        (toBigFppfProj B S hS 𝒳)
        (pointFunctor B S hS 𝒳 V.left.property V.hom.hom τ hτ)
        ((Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)).iteratedSliceForward ⋙
          pointFunctor B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A)))
      (Stacks.CategoryTheory.presheafOfCategories ((spaceRestriction B V.left.obj V.left.property R.space
        R.toBase).toFunctor ⋙ typeToCat)).p) := by
  let E := Stacks.CategoryTheory.presheafOfCategories ((spaceRestriction B V.left.obj V.left.property R.space
    R.toBase).toFunctor ⋙ typeToCat)
  let U' := Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)
  let Pτ := pointFunctor B S hS 𝒳 V.left.property V.hom.hom τ hτ
  let fA : Over U' ⥤ ToBigFppfObj B S hS 𝒳 :=
    U'.iteratedSliceForward ⋙ pointFunctor B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A)
  let K := brKK (R := R) hAU hτ
  have hp₁ : (Stacks.CategoryTheory.Functor.IsFiberedInGroupoids E.p) := by
    apply Stacks.CategoryTheory.Functor.IsFiberedInGroupoids.mk'
    intro U
    have hG : IsGroupoid (((spaceRestriction B V.left.obj V.left.property R.space
        R.toBase).toFunctor ⋙ typeToCat).toPseudofunctor'.obj ⟨Opposite.op U⟩) :=
      inferInstanceAs (IsGroupoid (Discrete ((spaceRestriction B V.left.obj V.left.property
        R.space R.toBase).toFunctor.obj (Opposite.op U))))
    let eqv := (Functor.Fiber.inducedFunctor
        (Pseudofunctor.CoGrothendieck.comp_const
          (((spaceRestriction B V.left.obj V.left.property R.space
            R.toBase).toFunctor ⋙ typeToCat)).toPseudofunctor' U)).asEquivalence
    exact @isGroupoid_of_reflects_iso _ _ _ _ eqv.inverse
      eqv.fullyFaithfulInverse.reflectsIsomorphisms hG
  have hfA : fA ⋙ toBigFppfProj B S hS 𝒳 = Over.forget U' :=
    CategoryTheory.Functor.ext (fun s => (toBigFppfProj_obj B S hS 𝒳 _).trans
      (congrArg Over.mk (Over.w s.hom))) (fun s s' k => by
        rw [Functor.comp_map, toBigFppfProj_map]
        ext
        simp
        rfl)
  have hp₂ := Stacks.AlgebraicGeometry.Stack.fst_isFiberedInGroupoids_overMap V.hom (Over.forget U')
    (toBigFppfProj B S hS 𝒳) Pτ fA (Stacks.CategoryTheory.Functor.IsFiberedInGroupoids.over_forget U')
    (toBigFppfProj_isFiberedInGroupoids B S hS 𝒳)
    (pointFunctor_comp_proj B S hS 𝒳 V.left.property V.hom.hom τ hτ) hfA
  have hKe : K.IsEquivalence :=
    { faithful := brKK_faithful hAU hτ, full := brKK_full hAU hτ,
      essSurj := brKK_essSurj hAU hτ }
  exact ⟨(Stacks.StacksRepresentableCFG.equivalenceOverOfIsEquivalence hp₁ hp₂ K rfl hKe).symm⟩

end HodgeAtoms.Stack.StacksBridge



