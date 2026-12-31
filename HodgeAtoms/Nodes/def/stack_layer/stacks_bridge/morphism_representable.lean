module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_map
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
public import StacksFrontier.AlgebraicGeometry.Stacks.RepresentableDiagonal
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.exists_vertical_iso_of_terminal
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_proj_is_hom_lift
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
import Mathlib.CategoryTheory.Functor.ReflectsIso.Basic
import StacksFrontier.CategoryTheory.TwoFibreProduct.OverBase
import StacksFrontier.CategoryTheory.FiberedCategory.SliceAsElements
import StacksFrontier.CategoryTheory.TwoFibreProduct.OverFunctoriality
import StacksFrontier.CategoryTheory.FiberedInGroupoids.Representability.EquivalenceOverComp
import StacksFrontier.AlgebraicGeometry.Stacks.RepresentabilityPostcomp
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
import StacksFrontier.CategoryTheory.TwoFibreProduct.OverPointIso
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.api
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_map.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_is_algebraic
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_nat_hom
import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp.api
import StacksFrontier.CategoryTheory.FibredOneMorphism

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack.StacksBridge

universe u

-- Read the object and morphism formulas supplied by the bridge API.
local notation:max "formula% " h:arg => (fun {a b : _} (_ : a = b) => b) h

local notation "totalProjection" => (fun B S hS 𝒳 => formula% (toBigFppfProj_def B S hS 𝒳))
local notation "totalFunctor" => (fun B S hS {𝒳 𝒴} (p : StackOver.Hom 𝒳 𝒴) =>
  formula% (toBigFppfFunctor_def B S hS p))

/-- The functor from the big fppf site of a scheme `Z` of `B` to the contravariant Grothendieck
construction of the stack of `Z`, sending `h : T ⟶ Z` to the point `h` over `T`. -/
noncomputable def mrSiteToSchemeStack (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) {Z : Scheme.{u}}
    (hZ : B.Contains Z) :
    Stacks.AlgebraicGeometry.BigFppfOver B Z hZ ⥤ Pseudofunctor.CoGrothendieck (schemeStack Z).toSchPseudofunctor where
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
noncomputable def mrPointFunctor (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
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
        ((mrSiteToSchemeStack B hZ).map g)).fiber }
  map_id W := by
    let F := mrSiteToSchemeStack B hZ ⋙ Pseudofunctor.CoGrothendieck.map τ
    have hfib : ∀ {a b : F.obj W ⟶ F.obj W} (h : a = b),
        a.fiber = b.fiber ≫ eqToHom (by rw [h]) := fun h => by subst h; simp
    refine ToBigFppfHom.ext
      ((Over.map (ObjectProperty.homMk z : B.obj hZ ⟶ B.obj hS)).map_id W) ?_
    dsimp only
    rw [toBigFppfObj_id_fiber]
    exact hfib (F.map_id W)
  map_comp {W₁ W₂ W₃} f g := by
    let F := mrSiteToSchemeStack B hZ ⋙ Pseudofunctor.CoGrothendieck.map τ
    have hfib : ∀ {a b : F.obj W₁ ⟶ F.obj W₃} (h : a = b),
        a.fiber = b.fiber ≫ eqToHom (by rw [h]) := fun h => by subst h; simp
    refine ToBigFppfHom.ext
      ((Over.map (ObjectProperty.homMk z : B.obj hZ ⟶ B.obj hS)).map_comp f g) ?_
    dsimp only
    rw [toBigFppfObj_comp_fiber]
    exact hfib (F.map_comp f g)

/-- `mrPointFunctor` on objects: `h : T ⟶ Z` goes to `τ_T(h)` over `T`, viewed over `S`. -/
theorem mrPointFunctor_obj (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (𝒳 : StackOver S) {Z : Scheme.{u}} (hZ : B.Contains Z) (z : Z ⟶ S)
    (τ : (schemeStack Z).toSchPseudofunctor.StrongTrans 𝒳.X.toSchPseudofunctor)
    (hτ : ∀ (T : Scheme.{u}) (h : T ⟶ Z), 𝒳.str ((τ.app (.mk (op T))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (T ⟶ Z)) from ⟨⟨h⟩⟩)) = h ≫ z)
    (W : Stacks.AlgebraicGeometry.BigFppfOver B Z hZ) :
    (mrPointFunctor B S hS 𝒳 hZ z τ hτ).obj W =
      { base := (Over.map (ObjectProperty.homMk z : B.obj hZ ⟶ B.obj hS)).obj W
        fiber := (τ.app (.mk (op W.left.obj))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (W.left.obj ⟶ Z)) from ⟨⟨W.hom.hom⟩⟩)
        str_eq := hτ _ _ } := by
  rfl

/-- `mrPointFunctor` lies over `Over.map z`. -/
theorem mrPointFunctor_comp_proj (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (𝒳 : StackOver S) {Z : Scheme.{u}} (hZ : B.Contains Z) (z : Z ⟶ S)
    (τ : (schemeStack Z).toSchPseudofunctor.StrongTrans 𝒳.X.toSchPseudofunctor)
    (hτ : ∀ (T : Scheme.{u}) (h : T ⟶ Z), 𝒳.str ((τ.app (.mk (op T))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (T ⟶ Z)) from ⟨⟨h⟩⟩)) = h ≫ z) :
    mrPointFunctor B S hS 𝒳 hZ z τ hτ ⋙ toBigFppfProj B S hS 𝒳 =
      Over.map (ObjectProperty.homMk z : B.obj hZ ⟶ B.obj hS) :=
  CategoryTheory.Functor.ext (fun W => toBigFppfProj_obj B S hS 𝒳 _) (fun W W' g => by
    simp only [Functor.comp_map, toBigFppfProj_map]
    rfl)

/-- `mrSiteToSchemeStack` on objects and on the base of a morphism: the object at `W` is the
point `W.hom.hom` over `W.left.obj`, and the base of the morphism at `g` is heterogeneously
the underlying scheme morphism of `g`. -/
theorem mrSiteToSchemeStack_map (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) {Z : Scheme.{u}} (hZ : B.Contains Z)
    {W W' : Stacks.AlgebraicGeometry.BigFppfOver B Z hZ} (g : W ⟶ W') :
    (mrSiteToSchemeStack B hZ).obj W =
      ⟨W.left.obj, show ULift.{u + 1} (Discrete (W.left.obj ⟶ Z)) from ⟨⟨W.hom.hom⟩⟩⟩ ∧
    HEq ((mrSiteToSchemeStack B hZ).map g).base g.left.hom ∧
    (mrSiteToSchemeStack B hZ).obj W' =
      ⟨W'.left.obj, show ULift.{u + 1} (Discrete (W'.left.obj ⟶ Z)) from ⟨⟨W'.hom.hom⟩⟩⟩ :=
  ⟨rfl, HEq.rfl, rfl⟩

/-- The fibre of `mrPointFunctor` on a morphism is heterogeneously the fibre of the image
under `τ` of the corresponding scheme-stack point morphism. -/
theorem mrPointFunctor_map_fiber_heq (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (𝒳 : StackOver S) {Z : Scheme.{u}} (hZ : B.Contains Z) (z : Z ⟶ S)
    (τ : (schemeStack Z).toSchPseudofunctor.StrongTrans 𝒳.X.toSchPseudofunctor)
    (hτ : ∀ (T : Scheme.{u}) (h : T ⟶ Z), 𝒳.str ((τ.app (.mk (op T))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (T ⟶ Z)) from ⟨⟨h⟩⟩)) = h ≫ z)
    {W W' : Stacks.AlgebraicGeometry.BigFppfOver B Z hZ} (g : W ⟶ W') :
    HEq ((mrPointFunctor B S hS 𝒳 hZ z τ hτ).map g).fiber
      (((Pseudofunctor.CoGrothendieck.map τ).map ((mrSiteToSchemeStack B hZ).map g)).fiber) :=
  HEq.rfl

/-- The structure map of an object of a stack over `S` does not change along a morphism of its
fibre. -/
theorem mrStr_eq_of_hom {S : Scheme.{u}} (𝒳 : StackOver S) {T : Scheme.{u}}
    {x x' : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))} (φ : x ⟶ x') : 𝒳.str x = 𝒳.str x' :=
  hom_eq (yoneda.obj S) ((𝒳.toBase.app (.mk (op T))).toFunctor.map φ)

/-- The functor from `ToBigFppfObj B S hS 𝒳` to the contravariant Grothendieck construction of
`𝒳`, forgetting that the base lies in the site over `S`. -/
noncomputable def toCoGroth (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (𝒳 : StackOver S) :
    ToBigFppfObj B S hS 𝒳 ⥤ Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor :=
  { obj := ToBigFppfObj.toCoGrothendieck
    map := fun f => f } ⋙
    coGrothendieckPrecomp (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS) 𝒳.X.toSchPseudofunctor

/-- Unfolding equation for `toCoGroth`. -/
theorem toCoGroth_def (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (𝒳 : StackOver S) :
    toCoGroth B S hS 𝒳 =
      { obj := fun a => ⟨a.base.left.obj, a.fiber⟩
        map := fun {a b} f => ⟨(show ToBigFppfHom a b from f).base.left.hom,
          (show ToBigFppfHom a b from f).fiber⟩
        map_id := by
          intro a
          exact Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl
            ((toBigFppfObj_id_fiber B S hS a).trans (Category.comp_id _).symm)
        map_comp := by
          intro a b c f g
          exact Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl
            ((toBigFppfObj_comp_fiber B S hS f g).trans (Category.comp_id _).symm) } := by
  unfold toCoGroth
  refine CategoryTheory.Functor.hext (fun a => coGrothendieckPrecomp_obj
    (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS) 𝒳.X.toSchPseudofunctor a.toCoGrothendieck) ?_
  intro a b f
  exact heq_of_eq (coGrothendieckPrecomp_map (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS) 𝒳.X.toSchPseudofunctor
    (show a.toCoGrothendieck ⟶ b.toCoGrothendieck from f))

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
/-- Let `C` be a category, `H` a pseudofunctor from the locally discrete category on `Cᵒᵖ` to
`Cat`, `X Y : C`, `u : X ⟶ Y`, `a b : H.obj ⟨op X⟩`, `z : H.obj ⟨op Y⟩`, `k : a ⟶ b` and
`m : b ⟶ (H.map u.op.toLoc).toFunctor.obj z`. Then in `Pseudofunctor.CoGrothendieck H`, the
vertical morphism from `⟨X, a⟩` to `⟨X, b⟩` with base `𝟙 X` and fibre
`k ≫ (H.mapId ⟨op X⟩).inv.toNatTrans.app b`, followed by the morphism from `⟨X, b⟩` to `⟨Y, z⟩`
with base `u` and fibre `m`, equals the morphism from `⟨X, a⟩` to `⟨Y, z⟩` with base `u` and
fibre `k ≫ m`. -/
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
/-- Let `C` be a category, `H` a pseudofunctor from the locally discrete category on `Cᵒᵖ` to
`Cat`, `X Y : C`, `u : X ⟶ Y`, `a : H.obj ⟨op X⟩`, `z z' : H.obj ⟨op Y⟩`,
`m : a ⟶ (H.map u.op.toLoc).toFunctor.obj z` and `k : z ⟶ z'`. Then in
`Pseudofunctor.CoGrothendieck H`, the morphism from `⟨X, a⟩` to `⟨Y, z⟩` with base `u` and fibre
`m`, followed by the vertical morphism from `⟨Y, z⟩` to `⟨Y, z'⟩` with base `𝟙 Y` and fibre
`k ≫ (H.mapId ⟨op Y⟩).inv.toNatTrans.app z'`, equals the morphism from `⟨X, a⟩` to `⟨Y, z'⟩` with
base `u` and fibre `m ≫ (H.map u.op.toLoc).toFunctor.map k`. -/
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

/-- `toCoGroth` is faithful. -/
private theorem toCoGroth_map_injective {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}}
    {hS : B.Contains S} {𝒳 : StackOver S} {a b : ToBigFppfObj B S hS 𝒳} {f g : a ⟶ b}
    (h : (toCoGroth B S hS 𝒳).map f = (toCoGroth B S hS 𝒳).map g) : f = g := by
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

section MrBridge

variable {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {𝒳 𝒴 : StackOver S}
  {p : StackOver.Hom 𝒳 𝒴} {U : Stacks.AlgebraicGeometry.BigFppfOver B S hS}
  {τ : (schemeStack U.left.obj).toSchPseudofunctor.StrongTrans 𝒴.X.toSchPseudofunctor}
  {R : SpaceRep p.left τ}
  (hτ : ∀ (T : Scheme.{u}) (h : T ⟶ U.left.obj), 𝒴.str ((τ.app (.mk (op T))).toFunctor.obj
    (show ULift.{u + 1} (Discrete (T ⟶ U.left.obj)) from ⟨⟨h⟩⟩)) = h ≫ U.hom.hom)

/-- The point of `R` named by an object of the category of elements of the restriction of `R`. -/
private noncomputable def mrPt
    (e : (Stacks.CategoryTheory.presheafOfCategories ((spaceRestriction B U.left.obj U.left.property R.space
      R.toBase).toFunctor ⋙ typeToCat)).obj) : R.space.obj (op e.base.left.obj) :=
  e.fiber.as.1

/-- For an object `e` of the category of elements of the restriction of `R.space` to `U`, with
underlying scheme `T = e.base.left.obj` and `x = mrPt e`, the point of `R.space.obj (op T)` named
by `e`, `mrC e` is the image of `x`, viewed as an object of
`ULift (Discrete (R.space.obj (op T)))`, under the equivalence `R.equiv (op T)` from that discrete
category to the fibre over `op T` of the 2-fibre product of `p.left` and `τ`,
`TauCeti.Stack.twoFiberProduct.Fiber p.left τ (op T)`. -/
private noncomputable def mrC
    (e : (Stacks.CategoryTheory.presheafOfCategories ((spaceRestriction B U.left.obj U.left.property R.space
      R.toBase).toFunctor ⋙ typeToCat)).obj) :
    TauCeti.Stack.twoFiberProduct.Fiber.{u + 1, u} p.left τ (op e.base.left.obj) :=
  (R.equiv (op e.base.left.obj)).obj
    (show ULift.{u + 1} (Discrete (R.space.obj (op e.base.left.obj))) from ⟨⟨mrPt e⟩⟩)

/-- The second component of `mrC e` is the structure map of the base of `e`. -/
private theorem mrC_snd
    (e : (Stacks.CategoryTheory.presheafOfCategories ((spaceRestriction B U.left.obj U.left.property R.space
      R.toBase).toFunctor ⋙ typeToCat)).obj) :
    pt (yoneda.obj U.left.obj) (mrC e).snd = e.base.hom.hom :=
  (mem_spaceRestriction_iff _ _ _ _ _ _ _).1 e.fiber.as.2

/-- The point named by the source of a morphism of the category of elements is the restriction
of the point named by its target. -/
private theorem mrPt_map
    {e e' : (Stacks.CategoryTheory.presheafOfCategories ((spaceRestriction B U.left.obj U.left.property R.space
      R.toBase).toFunctor ⋙ typeToCat)).obj} (g : e ⟶ e') :
    mrPt e = R.space.map g.base.left.hom.op (mrPt e') :=
  congrArg Subtype.val (Discrete.eq_of_hom g.fiber)

/-- Let `R : SpaceRep p.left τ`, a representation of the 2-fibre product by an algebraic space.
Then for every `b : Schemeᵒᵖ` and every `x y` in
`TauCeti.Stack.twoFiberProduct.Fiber p.left τ b`, morphisms `x ⟶ y` are unique. This holds because
`R.equiv b` is an equivalence from the discrete category on `R.space.obj b` to that fibre. -/
private theorem mrFiberHom_subsingleton (R : SpaceRep p.left τ) (b : Scheme.{u}ᵒᵖ)
    (x y : TauCeti.Stack.twoFiberProduct.Fiber.{u + 1, u} p.left τ b) :
    Subsingleton (x ⟶ y) := by
  haveI := R.isEquivalence b
  let ea := (R.equiv b).objObjPreimageIso x
  let eb := (R.equiv b).objObjPreimageIso y
  have e1 : ((R.equiv b).objPreimage x ⟶ (R.equiv b).objPreimage y) ≃
      ((R.equiv b).obj ((R.equiv b).objPreimage x) ⟶
        (R.equiv b).obj ((R.equiv b).objPreimage y)) :=
    ((R.equiv b).asEquivalence.fullyFaithfulFunctor).homEquiv
  refine ⟨fun f g => ?_⟩
  have hdis : ea.hom ≫ f ≫ eb.inv = ea.hom ≫ g ≫ eb.inv := by
    have h2 : e1.symm (ea.hom ≫ f ≫ eb.inv) = e1.symm (ea.hom ≫ g ≫ eb.inv) :=
      Subsingleton.elim _ _
    exact (Equiv.apply_symm_apply e1 _).symm.trans
      ((congrArg e1 h2).trans (Equiv.apply_symm_apply e1 _))
  calc f = ea.inv ≫ (ea.hom ≫ f ≫ eb.inv) ≫ eb.hom := by simp [Category.assoc]
    _ = ea.inv ≫ (ea.hom ≫ g ≫ eb.inv) ≫ eb.hom := by rw [hdis]
    _ = g := by simp [Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The first component of `SpaceRep.natHom` at `𝟙 e` is the fibre component of the identity. -/
private theorem mrN_id_fst (e : (Stacks.CategoryTheory.presheafOfCategories ((spaceRestriction B U.left.obj U.left.property R.space
      R.toBase).toFunctor ⋙ typeToCat)).obj) :
    (R.natHom (𝟙 e.base.left.obj) (mrPt_map (𝟙 e))).fst =
      𝟙 (mrC e).fst ≫ (𝒳.X.toSchPseudofunctor.mapId ⟨op e.base.left.obj⟩).inv.toNatTrans.app
        (mrC e).fst := by
  haveI : ∀ (x y : TauCeti.Stack.twoFiberProduct.Fiber.{u + 1, u} p.left τ
      (op e.base.left.obj)), Subsingleton (x ⟶ y) :=
    fun x y => mrFiberHom_subsingleton R _ x y
  have key : R.natHom (𝟙 e.base.left.obj) (mrPt_map (𝟙 e)) =
      ((Pseudofunctor.CoGrothendieck.ι (TauCeti.Stack.twoFiberProduct p.left τ)
        e.base.left.obj).map (𝟙 (mrC e))).fiber := Subsingleton.elim _ _
  have h := congrArg (fun m => m.fst) key
  rw [h]
  show ((𝟙 (mrC e) ≫ ((TauCeti.Stack.twoFiberProduct p.left τ).mapId
      ⟨op e.base.left.obj⟩).inv.toNatTrans.app (mrC e))).fst = _
  refine (TauCeti.Stack.twoFiberProduct.comp_fst'.{u + 1, u} p.left τ (𝟙 (mrC e))
    (((TauCeti.Stack.twoFiberProduct p.left τ).mapId ⟨op e.base.left.obj⟩).inv.toNatTrans.app
      (mrC e))).trans ?_
  refine congrArg₂ (· ≫ ·) (TauCeti.Stack.twoFiberProduct.id_fst'.{u + 1, u} p.left τ (mrC e)) ?_
  rw [← Pseudofunctor.mapId'_eq_mapId (TauCeti.Stack.twoFiberProduct p.left τ),
    ← Pseudofunctor.mapId'_eq_mapId 𝒳.X.toSchPseudofunctor]
  exact TauCeti.Stack.twoFiberProduct.mapId'_inv_app_fst.{u + 1, u} p.left τ (𝟙 _) rfl (mrC e)

set_option backward.isDefEq.respectTransparency false in
/-- The first component of `SpaceRep.natHom` at `g ≫ h` is the composite of the first components. -/
private theorem mrN_comp_fst {e e' e'' : (Stacks.CategoryTheory.presheafOfCategories ((spaceRestriction B U.left.obj U.left.property R.space
      R.toBase).toFunctor ⋙ typeToCat)).obj} (g : e ⟶ e') (h : e' ⟶ e'') :
    (R.natHom (g ≫ h).base.left.hom (mrPt_map (g ≫ h))).fst =
      (R.natHom g.base.left.hom (mrPt_map g)).fst ≫
      (𝒳.toOver.left.toSchPseudofunctor.map g.base.left.hom.op.toLoc).toFunctor.map
        (R.natHom h.base.left.hom (mrPt_map h)).fst ≫
        (Pseudofunctor.mapComp' 𝒳.toOver.left.toSchPseudofunctor h.base.left.hom.op.toLoc
          g.base.left.hom.op.toLoc (h.base.left.hom.op.toLoc ≫ g.base.left.hom.op.toLoc)
          rfl).inv.toNatTrans.app (mrC e'').fst := by
  haveI : ∀ (x y : TauCeti.Stack.twoFiberProduct.Fiber.{u + 1, u} p.left τ
      (op e.base.left.obj)), Subsingleton (x ⟶ y) :=
    fun x y => mrFiberHom_subsingleton R _ x y
  have key : R.natHom (g ≫ h).base.left.hom (mrPt_map (g ≫ h)) =
      R.natHom g.base.left.hom (mrPt_map g) ≫
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p.left τ g.base.left.hom.op).map
        (R.natHom h.base.left.hom (mrPt_map h)) ≫
        ((TauCeti.Stack.twoFiberProduct.{u + 1, u} p.left τ).mapComp h.base.left.hom.op.toLoc
          g.base.left.hom.op.toLoc).inv.toNatTrans.app (mrC e'') := Subsingleton.elim _ _
  have hfst := congrArg (fun m => m.fst) key
  simp only [TauCeti.Stack.twoFiberProduct.map,
    TauCeti.Stack.twoFiberProduct.comp_fst'.{u + 1, u} p.left τ,
    TauCeti.Stack.twoFiberProduct.map_map_fst'.{u + 1, u} p.left τ,
    ← Pseudofunctor.mapComp'_eq_mapComp (TauCeti.Stack.twoFiberProduct.{u + 1, u} p.left τ),
    ← Pseudofunctor.mapComp'_eq_mapComp 𝒳.X.toSchPseudofunctor,
    TauCeti.Stack.twoFiberProduct.mapComp'_inv_app_fst.{u + 1, u} p.left τ] at hfst
  exact hfst

set_option backward.isDefEq.respectTransparency false in
/-- The functor from the category of elements to the Grothendieck construction of `𝒳` given by
the first components of `SpaceRep.natHom`. -/
private noncomputable def mrF :
    (Stacks.CategoryTheory.presheafOfCategories ((spaceRestriction B U.left.obj U.left.property R.space
      R.toBase).toFunctor ⋙ typeToCat)).obj ⥤
      Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor where
  obj e := ⟨e.base.left.obj, (mrC e).fst⟩
  map g := ⟨g.base.left.hom, (R.natHom g.base.left.hom (mrPt_map g)).fst⟩
  map_id e := by
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
    simp only [Pseudofunctor.CoGrothendieck.categoryStruct_id_fiber, Category.id_comp]
    exact (mrN_id_fst (R := R) e).trans (by simp [show (𝟙 e).base.left.hom = 𝟙 e.base.left.obj from rfl])
  map_comp g h := by
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
    simp only [Pseudofunctor.CoGrothendieck.categoryStruct_comp_fiber]
    exact (mrN_comp_fst (R := R) g h).trans (by simp [StackOver.toOver,
        Pseudofunctor.mapComp'_eq_mapComp, show (g ≫ h).base.left.hom =
        g.base.left.hom ≫ h.base.left.hom from rfl])

/-- The structure map of the first component of `mrC e` is the structure map of its base. -/
private theorem mrStr (hτ : ∀ (T : Scheme.{u}) (h : T ⟶ U.left.obj), 𝒴.str ((τ.app (.mk (op T))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (T ⟶ U.left.obj)) from ⟨⟨h⟩⟩)) = h ≫ U.hom.hom) (e : (Stacks.CategoryTheory.presheafOfCategories ((spaceRestriction B U.left.obj U.left.property R.space
      R.toBase).toFunctor ⋙ typeToCat)).obj) :
    𝒳.str (mrC e).fst = ((Over.map U.hom).obj e.base).hom.hom := by
  rw [← p.str_app e.base.left.obj (mrC e).fst]
  refine (mrStr_eq_of_hom 𝒴 (mrC e).iso.hom).trans ?_
  have h2 : (mrC e).snd =
      (show ULift.{u + 1} (Discrete (e.base.left.obj ⟶ U.left.obj)) from ⟨⟨e.base.hom.hom⟩⟩) :=
    pt_injective (mrC_snd (R := R) e)
  rw [h2]
  exact hτ _ _

/-- For an object `e` of the category of elements of the restriction of `R.space` to `U`,
`mrBrY hτ e` is the object of `ToBigFppfObj B S hS 𝒳` whose base is `(Over.map U.hom).obj e.base`,
`e.base` pushed forward along `U.hom`, whose fibre is `(mrC e).fst`, the `𝒳`-component of the
2-fibre-product object `mrC e` attached by `R.equiv` to the point `mrPt e` of `R` named by `e`,
and whose structure compatibility `str_eq` is `mrStr hτ e`, supplied by `hτ`. -/
private noncomputable def mrBrY (e : (Stacks.CategoryTheory.presheafOfCategories ((spaceRestriction B U.left.obj U.left.property R.space
      R.toBase).toFunctor ⋙ typeToCat)).obj) : ToBigFppfObj B S hS 𝒳 :=
  ⟨⟨(Over.map U.hom).obj e.base, (mrC e).fst⟩, mrStr hτ e⟩

/-- `mrK hτ` is the functor from the category of elements of the restriction of `R.space` to the
big fppf site over `U` to `ToBigFppfObj B S hS 𝒳`. On objects it is `mrBrY hτ`: `e` goes to the
object with base `e.base.left.obj` over `S` via `U.hom` composed with `e.base` and `𝒳`-object
`(mrC e).fst`. On a morphism `g` it has base `(Over.map U.hom).map g.base` and fibre component
`((mrF (R := R)).map g).fiber`, where `mrF` sends `g` to the morphism with base `g.base.left.hom`
and fibre the first component of `R.natHom g.base.left.hom (mrPt_map g)`. -/
private noncomputable def mrK :
    (Stacks.CategoryTheory.presheafOfCategories ((spaceRestriction B U.left.obj U.left.property R.space
      R.toBase).toFunctor ⋙ typeToCat)).obj ⥤ ToBigFppfObj B S hS 𝒳 where
  obj := mrBrY hτ
  map {e e'} g := ⟨(Over.map U.hom).map g.base, (mrF (R := R)).map g |>.fiber⟩
  map_id e := by
    have hfib : ∀ {a b : (mrF (R := R)).obj e ⟶ (mrF (R := R)).obj e} (h : a = b),
        a.fiber = b.fiber ≫ eqToHom (by rw [h]) := fun h => by subst h; simp
    refine ToBigFppfHom.ext ((Over.map U.hom).map_id e.base) ?_
    dsimp only
    rw [toBigFppfObj_id_fiber]
    exact hfib ((mrF (R := R)).map_id e)
  map_comp {e e' e''} g h := by
    have hfib : ∀ {a b : (mrF (R := R)).obj e ⟶ (mrF (R := R)).obj e''} (h : a = b),
        a.fiber = b.fiber ≫ eqToHom (by rw [h]) := fun h => by subst h; simp
    refine ToBigFppfHom.ext ((Over.map U.hom).map_comp g.base h.base) ?_
    dsimp only
    rw [toBigFppfObj_comp_fiber]
    exact hfib ((mrF (R := R)).map_comp g h)

/-- `mrK` lies over `Over.map U.hom`. -/
private theorem mrK_comp_forget : mrK hτ ⋙ (totalProjection B S hS 𝒳) =
    (Stacks.CategoryTheory.presheafOfCategories ((spaceRestriction B U.left.obj U.left.property R.space
      R.toBase).toFunctor ⋙ typeToCat)).p ⋙ Over.map U.hom :=
  rfl

/-- `toCoGroth` intertwines `toBigFppfFunctor p` with `CoGrothendieck.map p.left`. -/
private theorem mrToCoGroth_map {a b : ToBigFppfObj B S hS 𝒳} (ψ : a ⟶ b) :
    (toCoGroth B S hS 𝒴).map ((totalFunctor B S hS p).map ψ) =
      (Pseudofunctor.CoGrothendieck.map p.left).map ((toCoGroth B S hS 𝒳).map ψ) := by
  rfl

/-- The vertical morphism of the Grothendieck construction of `h_V` from the second component of
`mrC e` to the point of `h_V` given by the structure map of the base of `e`. -/
private noncomputable def mrσ
    (e : (Stacks.CategoryTheory.presheafOfCategories ((spaceRestriction B U.left.obj U.left.property R.space
      R.toBase).toFunctor ⋙ typeToCat)).obj) :
    (⟨e.base.left.obj, (mrC e).snd⟩ :
        Pseudofunctor.CoGrothendieck (schemeStack U.left.obj).toSchPseudofunctor) ⟶
      (mrSiteToSchemeStack B U.left.property).obj e.base :=
  ⟨𝟙 _, homOfEq (yoneda.obj U.left.obj) ((mrC_snd e).trans
    ((Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj (P := yoneda.obj U.left.obj)
      (𝟙 e.base.left.obj).op.toLoc
      (show ULift.{u + 1} (Discrete (e.base.left.obj ⟶ U.left.obj)) from
        ⟨⟨e.base.hom.hom⟩⟩)).trans (Category.id_comp e.base.hom.hom)).symm)⟩

/-- For `e` as above, with `T = e.base.left.obj`, `mrV e` is the vertical morphism in the
Grothendieck construction of `𝒴`, `Pseudofunctor.CoGrothendieck 𝒴.X.toSchPseudofunctor`, from
`(Pseudofunctor.CoGrothendieck.map p.left).obj (⟨T, (mrC e).fst⟩ : Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor)`
to `(Pseudofunctor.CoGrothendieck.map τ).obj (⟨T, (mrC e).snd⟩ : Pseudofunctor.CoGrothendieck (schemeStack U.left.obj).toSchPseudofunctor)`.
Its base is `𝟙 T`, and its fibre is `(mrC e).iso.hom ≫ (𝒴.X.toSchPseudofunctor.mapId ⟨op T⟩).inv.toNatTrans.app
((τ.app ⟨op T⟩).toFunctor.obj (mrC e).snd)`, the forward structure isomorphism of `mrC e` composed
with the inverse of the identity constraint of `𝒴`. -/
private noncomputable def mrV
    (e : (Stacks.CategoryTheory.presheafOfCategories ((spaceRestriction B U.left.obj U.left.property R.space
      R.toBase).toFunctor ⋙ typeToCat)).obj) :
    (Pseudofunctor.CoGrothendieck.map p.left).obj
        (⟨e.base.left.obj, (mrC e).fst⟩ :
          Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
      (Pseudofunctor.CoGrothendieck.map τ).obj
        (⟨e.base.left.obj, (mrC e).snd⟩ :
          Pseudofunctor.CoGrothendieck (schemeStack U.left.obj).toSchPseudofunctor) :=
  ⟨𝟙 _, (mrC e).iso.hom ≫ (𝒴.X.toSchPseudofunctor.mapId ⟨op e.base.left.obj⟩).inv.toNatTrans.app
    ((τ.app ⟨op e.base.left.obj⟩).toFunctor.obj (mrC e).snd)⟩

/-- The comparison morphism, at an object `e` of the category of elements, from the image of
`mrK e` under `p` to the point of `τ`. -/
private noncomputable def mrθ (e : (Stacks.CategoryTheory.presheafOfCategories ((spaceRestriction B U.left.obj U.left.property R.space
      R.toBase).toFunctor ⋙ typeToCat)).obj) :
    (totalFunctor B S hS p).obj (mrBrY hτ e) ⟶
      (mrPointFunctor B S hS 𝒴 U.left.property U.hom.hom τ hτ).obj e.base :=
  show ToBigFppfHom _ _ from
  { base := Over.homMk (𝟙 _ ≫ 𝟙 _) (by ext; show (𝟙 _ ≫ 𝟙 _) ≫ (e.base.hom.hom ≫ U.hom.hom) = e.base.hom.hom ≫ U.hom.hom; simp)
    fiber := (mrV e ≫ (Pseudofunctor.CoGrothendieck.map τ).map (mrσ e)).fiber }

set_option backward.isDefEq.respectTransparency false in
/-- `mrθ` is natural. -/
private theorem mrθ_naturality {e e' : (Stacks.CategoryTheory.presheafOfCategories ((spaceRestriction B U.left.obj U.left.property R.space
      R.toBase).toFunctor ⋙ typeToCat)).obj} (g : e ⟶ e') :
    (totalFunctor B S hS p).map ((mrK hτ).map g) ≫
        mrθ hτ e' =
      mrθ hτ e ≫ (mrPointFunctor B S hS 𝒴 U.left.property U.hom.hom τ hτ).map g.base := by
  apply toCoGroth_map_injective
  let n : mrC e ⟶ (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p.left τ g.base.left.hom.op).obj
      (mrC e') := R.natHom g.base.left.hom (mrPt_map g)
  have h1 : (toCoGroth B S hS 𝒳).map ((mrK hτ).map g) =
      (show (⟨e.base.left.obj, (mrC e).fst⟩ :
          Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
          ⟨e'.base.left.obj, (mrC e').fst⟩ from ⟨g.base.left.hom, n.fst⟩) := rfl
  have h2 : (Pseudofunctor.CoGrothendieck.map p.left).map
      (show (⟨e.base.left.obj, (mrC e).fst⟩ :
          Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
          ⟨e'.base.left.obj, (mrC e').fst⟩ from ⟨g.base.left.hom, n.fst⟩) ≫ mrV e' =
      mrV e ≫ (Pseudofunctor.CoGrothendieck.map τ).map
      (show (⟨e.base.left.obj, (mrC e).snd⟩ :
          Pseudofunctor.CoGrothendieck (schemeStack U.left.obj).toSchPseudofunctor) ⟶
          ⟨e'.base.left.obj, (mrC e').snd⟩ from ⟨g.base.left.hom, n.snd⟩) :=
    (fibreVert_comm_iff p.left τ g.base.left.hom (mrC e) (mrC e') n.fst n.snd).2 n.w
  have h3 : (show (⟨e.base.left.obj, (mrC e).snd⟩ :
          Pseudofunctor.CoGrothendieck (schemeStack U.left.obj).toSchPseudofunctor) ⟶
          ⟨e'.base.left.obj, (mrC e').snd⟩ from ⟨g.base.left.hom, n.snd⟩) ≫ mrσ e' =
      mrσ e ≫ (mrSiteToSchemeStack B U.left.property).map g.base :=
    schemeStack_hom_ext (by
      change g.base.left.hom ≫ 𝟙 _ = 𝟙 _ ≫ g.base.left.hom
      simp)
  have key : (Pseudofunctor.CoGrothendieck.map p.left).map
      ((toCoGroth B S hS 𝒳).map ((mrK hτ).map g)) ≫ mrV e' ≫
        (Pseudofunctor.CoGrothendieck.map τ).map (mrσ e') =
      (mrV e ≫ (Pseudofunctor.CoGrothendieck.map τ).map (mrσ e)) ≫
        (Pseudofunctor.CoGrothendieck.map τ).map
          ((mrSiteToSchemeStack B U.left.property).map g.base) := by
    refine (congrArg (fun x => (Pseudofunctor.CoGrothendieck.map p.left).map x ≫
      mrV e' ≫ (Pseudofunctor.CoGrothendieck.map τ).map (mrσ e')) h1).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (fun x => x ≫ (Pseudofunctor.CoGrothendieck.map τ).map (mrσ e')) h2).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine congrArg (fun x => mrV e ≫ x) ?_
    exact ((Pseudofunctor.CoGrothendieck.map τ).map_comp _ _).symm.trans
      ((congrArg (Pseudofunctor.CoGrothendieck.map τ).map h3).trans
        ((Pseudofunctor.CoGrothendieck.map τ).map_comp _ _))
  rw [(toCoGroth B S hS 𝒴).map_comp, (toCoGroth B S hS 𝒴).map_comp, mrToCoGroth_map (p := p)]
  exact key

set_option backward.isDefEq.respectTransparency false in
/-- `mrθ e` lies over the identity of `W` over `S`. -/
private theorem mrθ_isHomLift (e : (Stacks.CategoryTheory.presheafOfCategories ((spaceRestriction B U.left.obj U.left.property R.space
      R.toBase).toFunctor ⋙ typeToCat)).obj) :
    (totalProjection B S hS 𝒴).IsHomLift (𝟙 ((Over.map U.hom).obj e.base)) (mrθ hτ e) := by
  refine IsHomLift.of_fac' _ _ _ rfl rfl ?_
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  ext
  simp only [mrθ, Over.homMk_left, ObjectProperty.FullSubcategory.comp_hom, Category.id_comp,
    Category.comp_id]
  exact rfl

/-- `mrθ e` is an isomorphism. -/
private theorem mrθ_isIso (e : (Stacks.CategoryTheory.presheafOfCategories ((spaceRestriction B U.left.obj U.left.property R.space
      R.toBase).toFunctor ⋙ typeToCat)).obj) : IsIso (mrθ hτ e) := by
  have := mrθ_isHomLift hτ e
  have hp₀ : (Stacks.CategoryTheory.Functor.IsFiberedInGroupoids (totalProjection B S hS 𝒴)) := by
    simpa only [toBigFppfProj_def] using toBigFppfProj_isFiberedInGroupoids B S hS 𝒴
  have := hp₀.isStronglyCartesian_homLift
    (𝟙 ((Over.map U.hom).obj e.base)) (mrθ hτ e)
  exact Functor.IsStronglyCartesian.isIso_of_base_isIso (totalProjection B S hS 𝒴)
    (𝟙 ((Over.map U.hom).obj e.base)) (mrθ hτ e)

/-- The 2-cell filling the square of the comparison functor: the inverse of `mrθ`. -/
private noncomputable def mrT :
    (Stacks.CategoryTheory.presheafOfCategories ((spaceRestriction B U.left.obj U.left.property R.space
      R.toBase).toFunctor ⋙ typeToCat)).p ⋙
        mrPointFunctor B S hS 𝒴 U.left.property U.hom.hom τ hτ ≅
      mrK hτ ⋙ (totalFunctor B S hS p) :=
  NatIso.ofComponents (fun e => (@asIso _ _ _ _ (mrθ hτ e) (mrθ_isIso hτ e)).symm)
    (fun {e e'} g => inv_comm_of_comm _ _ (mrθ_isIso hτ e) (mrθ_isIso hτ e') _ _
      (mrθ_naturality hτ g))

/-- `mrKK hτ` is the functor from the category of elements of the restriction of `R.space` over
`U` to the 2-fibre product `TwoFibreProductOver (Over.map U.hom) (totalProjection B S hS 𝒳)
(totalProjection B S hS 𝒴) (mrPointFunctor B S hS 𝒴 U.left.property U.hom.hom τ hτ)
(totalFunctor B S hS p)`, built by `TwoFibreProductOver.lift` from `(presheafOfCategories ...).p ⋙ Over.map U.hom`,
`(presheafOfCategories ...).p`, `mrK hτ`, `rfl`, `mrK_comp_forget hτ`, `mrT hτ` and the hom-lift
property of `inv (mrθ hτ e)`. On `e` it has first component `(Over.map U.hom).obj e.base`, second
component `e.base`, third component `mrK hτ e`, and 2-cell the inverse of `mrθ e`, via `mrT hτ`. -/
private noncomputable def mrKK :
    (Stacks.CategoryTheory.presheafOfCategories ((spaceRestriction B U.left.obj U.left.property R.space
      R.toBase).toFunctor ⋙ typeToCat)).obj ⥤ Stacks.CategoryTheory.TwoFibreProductOver (Over.map U.hom)
      (totalProjection B S hS 𝒳) (totalProjection B S hS 𝒴)
      (mrPointFunctor B S hS 𝒴 U.left.property U.hom.hom τ hτ)
      (totalFunctor B S hS p) :=
  Stacks.CategoryTheory.TwoFibreProductOver.lift _ _ _ _ _ ((Stacks.CategoryTheory.presheafOfCategories ((spaceRestriction B U.left.obj U.left.property R.space
      R.toBase).toFunctor ⋙ typeToCat)).p ⋙ Over.map U.hom) (Stacks.CategoryTheory.presheafOfCategories ((spaceRestriction B U.left.obj U.left.property R.space
      R.toBase).toFunctor ⋙ typeToCat)).p (mrK hτ) rfl
    (mrK_comp_forget hτ) (mrT hτ) (fun e => by
      have := mrθ_isHomLift hτ e
      have := mrθ_isIso hτ e
      change (totalProjection B S hS 𝒴).IsHomLift (𝟙 ((Over.map U.hom).obj e.base))
        (inv (mrθ hτ e))
      infer_instance)

/-- The comparison functor is faithful. -/
private theorem mrKK_faithful : (mrKK (𝒳 := 𝒳) (p := p) (R := R) hτ).Faithful where
  map_injective {e e'} {g g'} h := by
    have hb : g.base = g'.base := congrArg Stacks.CategoryTheory.TwoFibreProductOver.Hom.a h
    exact Stacks.CategoryTheory.PresheafOfCategories.elements_hom_ext g g' hb

/-- The two components of a morphism of the 2-fibre product between images of the comparison
functor lie over the same morphism of schemes. -/
private theorem mrKK_hbl {e e' : (Stacks.CategoryTheory.presheafOfCategories ((spaceRestriction B U.left.obj U.left.property R.space
      R.toBase).toFunctor ⋙ typeToCat)).obj} (Φ : (mrKK (𝒳 := 𝒳) (p := p) (R := R) hτ).obj e ⟶ (mrKK (𝒳 := 𝒳) (p := p) (R := R) hτ).obj e') :
    Φ.b.base.left.hom = Φ.a.left.hom := by
  have ha : Φ.hbase = (Over.map U.hom).map Φ.a :=
    Φ.hbase_eq.trans (eqToHom_comp_comp_eqToHom_self _ _ _)
  have := Φ.hb
  have hb : Φ.b.base = Φ.hbase :=
    (IsHomLift.fac' (totalProjection B S hS 𝒳) Φ.hbase Φ.b).trans
      (eqToHom_comp_comp_eqToHom_self _ _ _)
  exact congrArg (fun k => k.left.hom) (hb.trans ha)



/-- The second component of the fibre morphism associated to a morphism of the 2-fibre product. -/
private noncomputable def mrNSndOfHom {e e' : (Stacks.CategoryTheory.presheafOfCategories ((spaceRestriction B U.left.obj U.left.property R.space
      R.toBase).toFunctor ⋙ typeToCat)).obj} (Φ : (mrKK (𝒳 := 𝒳) (p := p) (R := R) hτ).obj e ⟶ (mrKK (𝒳 := 𝒳) (p := p) (R := R) hτ).obj e') :
    (mrC e).snd ⟶ ((schemeStack U.left.obj).toSchPseudofunctor.map
      Φ.b.base.left.hom.op.toLoc).toFunctor.obj (mrC e').snd :=
  homOfEq (yoneda.obj U.left.obj) ((mrC_snd (R := R) e).trans
    (((congrArg (fun f => f.hom) (Over.w Φ.a)).symm.trans
      (congrArg (fun k => k ≫ e'.base.hom.hom) (mrKK_hbl hτ Φ).symm)).trans
      ((congrArg (fun k => Φ.b.base.left.hom ≫ k) (mrC_snd (R := R) e').symm).trans
        (Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj
          (P := yoneda.obj U.left.obj) Φ.b.base.left.hom.op.toLoc (mrC e').snd).symm)))

set_option backward.isDefEq.respectTransparency false in
/-- The fibre morphism associated to a morphism of the 2-fibre product is compatible with the
structure isomorphisms. -/
private theorem mrHWOfHom {e e' : (Stacks.CategoryTheory.presheafOfCategories ((spaceRestriction B U.left.obj U.left.property R.space
      R.toBase).toFunctor ⋙ typeToCat)).obj} (Φ : (mrKK (𝒳 := 𝒳) (p := p) (R := R) hτ).obj e ⟶ (mrKK (𝒳 := 𝒳) (p := p) (R := R) hτ).obj e') :
    (p.left.app ⟨op e.base.left.obj⟩).toFunctor.map Φ.b.fiber ≫
      (TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} p.left τ Φ.b.base.left.hom.op (mrC e')).hom =
      (mrC e).iso.hom ≫ (τ.app ⟨op e.base.left.obj⟩).toFunctor.map (mrNSndOfHom hτ Φ) := by
  have hsq : (Pseudofunctor.CoGrothendieck.map p.left).map
      (show (⟨e.base.left.obj, (mrC e).fst⟩ :
          Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
          ⟨e'.base.left.obj, (mrC e').fst⟩ from ⟨Φ.b.base.left.hom, Φ.b.fiber⟩) ≫ mrV e' =
      mrV e ≫ (Pseudofunctor.CoGrothendieck.map τ).map
      (show (⟨e.base.left.obj, (mrC e).snd⟩ :
          Pseudofunctor.CoGrothendieck (schemeStack U.left.obj).toSchPseudofunctor) ⟶
          ⟨e'.base.left.obj, (mrC e').snd⟩ from ⟨Φ.b.base.left.hom, mrNSndOfHom hτ Φ⟩) := by
    haveI := mrθ_isIso hτ e
    haveI := mrθ_isIso hτ e'
    have hw0 : (mrPointFunctor B S hS 𝒴 U.left.property U.hom.hom τ hτ).map Φ.a ≫
        inv (mrθ hτ e') = inv (mrθ hτ e) ≫
        (totalFunctor B S hS p).map Φ.b := Φ.w
    have hw1 := inv_comm_of_comm _ _ inferInstance inferInstance _ _ hw0
    have hw2 : (totalFunctor B S hS p).map Φ.b ≫
        mrθ hτ e' =
        mrθ hτ e ≫ (mrPointFunctor B S hS 𝒴 U.left.property U.hom.hom τ hτ).map Φ.a := by
      simp only [IsIso.inv_inv] at hw1
      exact hw1
    have hc := congrArg (toCoGroth B S hS 𝒴).map hw2
    have h4 := ((toCoGroth B S hS 𝒴).map_comp _ _).symm.trans
      (hc.trans ((toCoGroth B S hS 𝒴).map_comp _ _))
    have h5 : (Pseudofunctor.CoGrothendieck.map p.left).map
        ((toCoGroth B S hS 𝒳).map Φ.b) ≫
        (mrV e' ≫ (Pseudofunctor.CoGrothendieck.map τ).map (mrσ e')) =
        (mrV e ≫ (Pseudofunctor.CoGrothendieck.map τ).map (mrσ e)) ≫
        (Pseudofunctor.CoGrothendieck.map τ).map
          ((mrSiteToSchemeStack B U.left.property).map Φ.a) := by
      rw [← mrToCoGroth_map (p := p) Φ.b]
      exact h4
    have h1 : (toCoGroth B S hS 𝒳).map Φ.b =
        (show (⟨e.base.left.obj, (mrC e).fst⟩ :
            Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
            ⟨e'.base.left.obj, (mrC e').fst⟩ from ⟨Φ.b.base.left.hom, Φ.b.fiber⟩) := rfl
    have h3 : (show (⟨e.base.left.obj, (mrC e).snd⟩ :
            Pseudofunctor.CoGrothendieck (schemeStack U.left.obj).toSchPseudofunctor) ⟶
            ⟨e'.base.left.obj, (mrC e').snd⟩ from ⟨Φ.b.base.left.hom, mrNSndOfHom hτ Φ⟩) ≫ mrσ e' =
        mrσ e ≫ (mrSiteToSchemeStack B U.left.property).map Φ.a :=
      schemeStack_hom_ext (by
        change Φ.b.base.left.hom ≫ 𝟙 _ = 𝟙 _ ≫ Φ.a.left.hom
        rw [Category.comp_id, Category.id_comp, mrKK_hbl hτ Φ])
    have hσ : IsIso (mrσ e') :=
      ⟨⟨⟨𝟙 _, homOfEq (yoneda.obj U.left.obj) ((Category.id_comp _).symm.trans
          ((congrArg (fun k => 𝟙 _ ≫ k) (mrC_snd (R := R) e').symm).trans
          (Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj (P := yoneda.obj U.left.obj)
            (𝟙 e'.base.left.obj).op.toLoc (mrC e').snd).symm))⟩,
        schemeStack_hom_ext (Category.id_comp _), schemeStack_hom_ext (Category.id_comp _)⟩⟩
    refine (cancel_mono ((Pseudofunctor.CoGrothendieck.map τ).map (mrσ e'))).1 ?_
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (fun x => (Pseudofunctor.CoGrothendieck.map p.left).map x ≫
      mrV e' ≫ (Pseudofunctor.CoGrothendieck.map τ).map (mrσ e')) h1.symm).trans ?_
    refine h5.trans ?_
    refine (Category.assoc _ _ _).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine congrArg (fun x => mrV e ≫ x) ?_
    exact ((Pseudofunctor.CoGrothendieck.map τ).map_comp _ _).symm.trans
      ((congrArg (Pseudofunctor.CoGrothendieck.map τ).map h3.symm).trans
        ((Pseudofunctor.CoGrothendieck.map τ).map_comp _ _))
  exact (fibreVert_comm_iff p.left τ Φ.b.base.left.hom (mrC e) (mrC e') Φ.b.fiber
    (mrNSndOfHom hτ Φ)).1 hsq

/-- The fibre morphism associated to a morphism of the 2-fibre product. -/
private noncomputable def mrNOfHom {e e' : (Stacks.CategoryTheory.presheafOfCategories ((spaceRestriction B U.left.obj U.left.property R.space
      R.toBase).toFunctor ⋙ typeToCat)).obj} (Φ : (mrKK (𝒳 := 𝒳) (p := p) (R := R) hτ).obj e ⟶ (mrKK (𝒳 := 𝒳) (p := p) (R := R) hτ).obj e') :
    mrC e ⟶ (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p.left τ
      Φ.b.base.left.hom.op).obj (mrC e') :=
  ⟨Φ.b.fiber, mrNSndOfHom hτ Φ, mrHWOfHom hτ Φ⟩

/-- For objects `e`, `e'` of the category of elements of the restriction of `R.space` and any
morphism `Φ : mrKK e ⟶ mrKK e'` of the 2-fibre product, the point of `e` is the restriction of the
point of `e'` along the first component `Φ.a`. -/
private theorem mrPt_eq_of_hom {e e' : (Stacks.CategoryTheory.presheafOfCategories ((spaceRestriction B U.left.obj U.left.property R.space
      R.toBase).toFunctor ⋙ typeToCat)).obj} (Φ : (mrKK (𝒳 := 𝒳) (p := p) (R := R) hτ).obj e ⟶ (mrKK (𝒳 := 𝒳) (p := p) (R := R) hτ).obj e') :
    mrPt e = R.space.map Φ.a.left.hom.op (mrPt e') := by
  have := R.isEquivalence (op e.base.left.obj)
  let M := (R.equiv (op e.base.left.obj)).preimage
    (mrNOfHom hτ Φ ≫ (R.naturality Φ.b.base.left.hom.op).inv.app
      (show ULift.{u + 1} (Discrete (R.space.obj (op e'.base.left.obj))) from ⟨⟨mrPt e'⟩⟩))
  exact ((hom_eq R.space M).trans (Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj
    (P := R.space) Φ.b.base.left.hom.op.toLoc
    (show ULift.{u + 1} (Discrete (R.space.obj (op e'.base.left.obj))) from ⟨⟨mrPt e'⟩⟩))).trans
    (congrArg (fun k => R.space.map k.op (mrPt e')) (mrKK_hbl hτ Φ))

set_option backward.isDefEq.respectTransparency false in
/-- The comparison functor is full: a morphism of the 2-fibre product between two objects in its
image comes from a morphism of the category of elements. -/
private theorem mrKK_full : (mrKK (𝒳 := 𝒳) (p := p) (R := R) hτ).Full := by
  refine ⟨fun {e e'} Φ => ?_⟩
  have key := mrPt_eq_of_hom hτ Φ
  refine ⟨⟨Φ.a, Discrete.eqToHom (Subtype.ext key)⟩, ?_⟩
  apply Stacks.CategoryTheory.TwoFibreProductOver.Hom.ext'
  · rfl
  · refine ToBigFppfHom.ext ?_ ?_
    · ext
      exact (mrKK_hbl hτ Φ).symm
    · haveI : ∀ (x y : TauCeti.Stack.twoFiberProduct.Fiber.{u + 1, u} p.left τ
          (op e.base.left.obj)), Subsingleton (x ⟶ y) :=
        fun x y => mrFiberHom_subsingleton R _ x y
      have hN : mrNOfHom hτ Φ =
          R.natHom Φ.a.left.hom (mrPt_map (show e ⟶ e' from
            ⟨Φ.a, Discrete.eqToHom (Subtype.ext key)⟩)) ≫
          eqToHom (congrArg (fun k => (TauCeti.Stack.twoFiberProduct.map.{u + 1, u}
            p.left τ k.op).obj (mrC e')) (mrKK_hbl hτ Φ).symm) := Subsingleton.elim _ _
      have hfst := congrArg (fun m => m.fst) hN
      simp only [mrNOfHom] at hfst
      show (R.natHom Φ.a.left.hom (mrPt_map (show e ⟶ e' from
        ⟨Φ.a, Discrete.eqToHom (Subtype.ext key)⟩))).fst = Φ.b.fiber ≫ eqToHom _
      have hc : ∀ {X Y : TauCeti.Stack.twoFiberProduct.Fiber.{u + 1, u} p.left τ
            (op e.base.left.obj)} (c : X = Y),
          (eqToHom c).fst = eqToHom (congrArg (fun x => x.fst) c) := fun c => by cases c; rfl
      rw [hfst, TauCeti.Stack.twoFiberProduct.comp_fst'.{u + 1, u} p.left τ _ _, Category.assoc]
      refine (Category.comp_id _).symm.trans (congrArg
        (fun t : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p.left τ
            Φ.a.left.hom.op).obj (mrC e')).fst ⟶
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p.left τ
            Φ.a.left.hom.op).obj (mrC e')).fst =>
          (R.natHom Φ.a.left.hom (mrPt_map (show e ⟶ e' from
            ⟨Φ.a, Discrete.eqToHom (Subtype.ext key)⟩))).fst ≫ t) ?_)
      rw [hc]
      exact ((eqToHom_trans (congrArg (fun x => x.fst) (congrArg
        (fun k => (TauCeti.Stack.twoFiberProduct.map p.left τ k.op).obj (mrC e'))
        (mrKK_hbl hτ Φ).symm)) (congrArg (fun k => (𝒳.X.toSchPseudofunctor.map
          k.op.toLoc).toFunctor.obj (mrC e').fst) (mrKK_hbl hτ Φ))).trans rfl).symm

set_option backward.isDefEq.respectTransparency false in
/-- The comparison functor is essentially surjective: every object of the 2-fibre product is
isomorphic to the image of a point of `R`. -/
private theorem mrKK_essSurj : (mrKK (𝒳 := 𝒳) (p := p) (R := R) hτ).EssSurj := by
  refine ⟨fun P => ?_⟩
  obtain ⟨base, xl, xr, hx, hy, iso, vert⟩ := P
  obtain ⟨⟨Ux, xfv⟩, hxf⟩ := xr
  change Ux = base at hy
  subst hx
  subst hy
  have hβh : (show ToBigFppfHom _ _ from iso.hom).base.left.hom = 𝟙 _ := by
    have h0 := IsHomLift.fac' (totalProjection B S hS 𝒴) (𝟙 ((Over.map U.hom).obj xl)) iso.hom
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
  have := 𝒳.X.isGroupoid xl.left.obj
  have := 𝒴.X.isGroupoid xl.left.obj
  let ci : (p.left.app ⟨op xl.left.obj⟩).toFunctor.obj xfv ⟶
        (τ.app ⟨op xl.left.obj⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (xl.left.obj ⟶ U.left.obj)) from ⟨⟨xl.hom.hom⟩⟩) :=
    (show ToBigFppfHom _ _ from iso.inv).fiber ≫
      eqToHom (congrArg (fun k => (𝒴.X.toSchPseudofunctor.map k.op.toLoc).toFunctor.obj
        ((τ.app ⟨op xl.left.obj⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (xl.left.obj ⟶ U.left.obj)) from ⟨⟨xl.hom.hom⟩⟩))) hβ) ≫
      (𝒴.X.toSchPseudofunctor.mapId ⟨op xl.left.obj⟩).hom.toNatTrans.app _
  let c : TauCeti.Stack.twoFiberProduct.Fiber.{u + 1, u} p.left τ (op xl.left.obj) :=
    ⟨xfv, _, asIso ci⟩
  have := R.isEquivalence (op xl.left.obj)
  let r0 := (R.equiv (op xl.left.obj)).objPreimage c
  let ι := (R.equiv (op xl.left.obj)).objObjPreimageIso c
  have hmem : r0.down.as ∈ (spaceRestriction B U.left.obj U.left.property R.space
      R.toBase).obj (op xl) :=
    (mem_spaceRestriction_iff _ _ _ _ _ _ _).2 (hom_eq (yoneda.obj U.left.obj) ι.hom.snd)
  let e : (Stacks.CategoryTheory.presheafOfCategories ((spaceRestriction B U.left.obj U.left.property R.space
      R.toBase).toFunctor ⋙ typeToCat)).obj := ⟨xl, Discrete.mk ⟨r0.down.as, hmem⟩⟩
  have hι : ι.hom.fst ≫ (asIso ι.hom.fst).inv = 𝟙 _ := by simp
  have hι' : (asIso ι.hom.fst).inv ≫ ι.hom.fst = 𝟙 _ := by simp
  let Φb : mrBrY hτ e ⟶ (⟨⟨(Over.map U.hom).obj xl, xfv⟩, hxf⟩ : ToBigFppfObj B S hS 𝒳) :=
    ⟨𝟙 _, ι.hom.fst ≫ (𝒳.X.toSchPseudofunctor.mapId ⟨op xl.left.obj⟩).inv.toNatTrans.app xfv⟩
  let ΦbInv : (⟨⟨(Over.map U.hom).obj xl, xfv⟩, hxf⟩ : ToBigFppfObj B S hS 𝒳) ⟶ mrBrY hτ e :=
    ⟨𝟙 _, (𝒳.X.toSchPseudofunctor.mapId ⟨op xl.left.obj⟩).inv.toNatTrans.app xfv ≫
      (𝒳.X.toSchPseudofunctor.map (𝟙 xl.left.obj).op.toLoc).toFunctor.map (asIso ι.hom.fst).inv⟩
  have hs1 : (toCoGroth B S hS 𝒳).map Φb =
      (Pseudofunctor.CoGrothendieck.ι 𝒳.X.toSchPseudofunctor xl.left.obj).map ι.hom.fst := by
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
    show Φb.fiber = (ι.hom.fst ≫ (𝒳.X.toSchPseudofunctor.mapId ⟨op xl.left.obj⟩).inv.toNatTrans.app
      xfv) ≫ eqToHom rfl
    simp [Φb]
  have hs2 : (toCoGroth B S hS 𝒳).map ΦbInv =
      (Pseudofunctor.CoGrothendieck.ι 𝒳.X.toSchPseudofunctor xl.left.obj).map
        (asIso ι.hom.fst).inv := by
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
    show ΦbInv.fiber = ((asIso ι.hom.fst).inv ≫
      (𝒳.X.toSchPseudofunctor.mapId ⟨op xl.left.obj⟩).inv.toNatTrans.app (mrC e).fst) ≫
        eqToHom rfl
    rw [eqToHom_refl, Category.comp_id]
    exact ((𝒳.X.toSchPseudofunctor.mapId ⟨op xl.left.obj⟩).inv.toNatTrans.naturality
      (asIso ι.hom.fst).inv).symm
  haveI : IsIso Φb := ⟨⟨ΦbInv, by
    apply toCoGroth_map_injective
    rw [(toCoGroth B S hS 𝒳).map_comp, hs1, hs2,
      ← (Pseudofunctor.CoGrothendieck.ι 𝒳.X.toSchPseudofunctor xl.left.obj).map_comp, hι,
      (Pseudofunctor.CoGrothendieck.ι 𝒳.X.toSchPseudofunctor xl.left.obj).map_id,
      (toCoGroth B S hS 𝒳).map_id]
    exact rfl, by
    apply toCoGroth_map_injective
    rw [(toCoGroth B S hS 𝒳).map_comp, hs2, hs1,
      ← (Pseudofunctor.CoGrothendieck.ι 𝒳.X.toSchPseudofunctor xl.left.obj).map_comp, hι',
      (Pseudofunctor.CoGrothendieck.ι 𝒳.X.toSchPseudofunctor xl.left.obj).map_id,
      (toCoGroth B S hS 𝒳).map_id]
    exact rfl⟩⟩
  refine ⟨e, ⟨@asIso _ _ _ _ (Stacks.CategoryTheory.TwoFibreProductOver.Hom.mk' (P := (mrKK (𝒳 := 𝒳) (p := p) (R := R) hτ).obj e)
    (𝟙 xl) Φb ?_ ?_) ?_⟩⟩
  · simp only [Φb]
    rfl
  · have := mrθ_isIso hτ e
    refine (congrArg (fun k => k ≫ iso.hom)
      ((CategoryTheory.Functor.map_id _ _))).trans
      ((Category.id_comp _).trans ?_)
    change iso.hom = inv (mrθ hτ e) ≫ _
    refine (IsIso.eq_inv_comp _).2 ?_
    have hmain : (totalFunctor B S hS p).map Φb ≫ iso.inv = mrθ hτ e := by
      apply toCoGroth_map_injective
      have s3 : (toCoGroth B S hS 𝒴).map iso.inv =
          (Pseudofunctor.CoGrothendieck.ι 𝒴.X.toSchPseudofunctor xl.left.obj).map ci := by
        refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ hβ ?_
        have hid : (𝒴.X.toSchPseudofunctor.mapId ⟨op xl.left.obj⟩).hom.toNatTrans.app
              ((τ.app ⟨op xl.left.obj⟩).toFunctor.obj
                (show ULift.{u + 1} (Discrete (xl.left.obj ⟶ U.left.obj)) from ⟨⟨xl.hom.hom⟩⟩)) ≫
            (𝒴.X.toSchPseudofunctor.mapId ⟨op xl.left.obj⟩).inv.toNatTrans.app
              ((τ.app ⟨op xl.left.obj⟩).toFunctor.obj
                (show ULift.{u + 1} (Discrete (xl.left.obj ⟶ U.left.obj)) from ⟨⟨xl.hom.hom⟩⟩)) =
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
      have s4 : mrσ e = (Pseudofunctor.CoGrothendieck.ι
          (schemeStack U.left.obj).toSchPseudofunctor xl.left.obj).map ι.hom.snd :=
        schemeStack_hom_ext rfl
      have h7 := ((Pseudofunctor.CoGrothendieck.ι 𝒴.X.toSchPseudofunctor
          xl.left.obj).map_comp _ _).symm.trans
        ((congrArg (Pseudofunctor.CoGrothendieck.ι 𝒴.X.toSchPseudofunctor
          xl.left.obj).map ι.hom.w).trans
          ((Pseudofunctor.CoGrothendieck.ι 𝒴.X.toSchPseudofunctor xl.left.obj).map_comp _ _))
      rw [(toCoGroth B S hS 𝒴).map_comp, mrToCoGroth_map (p := p)]
      refine (congrArg₂ (fun f g => f ≫ g)
        ((congrArg (Pseudofunctor.CoGrothendieck.map p.left).map hs1).trans
          (cg_map_ι p.left xl.left.obj ι.hom.fst)) s3).trans ?_
      refine h7.trans ?_
      exact congrArg (fun k => mrV e ≫ k) ((cg_map_ι τ xl.left.obj ι.hom.snd).symm.trans
        (congrArg (Pseudofunctor.CoGrothendieck.map τ).map s4.symm))
    exact (congrArg (fun k => k ≫ iso.hom) hmain.symm).trans ((Category.assoc _ _ _).trans
      ((congrArg (fun k => _ ≫ k) iso.inv_hom_id).trans (Category.comp_id _)))
  · exact Stacks.CategoryTheory.TwoFibreProductOver.isIso_of_isIso_components (h₁ := show IsIso (𝟙 xl) from inferInstance)
      (h₂ := show IsIso Φb from inferInstance) ..

/-- **The 2-fibre product of a point functor with `toBigFppfFunctor p`.** For `τ : h_U ⟶ 𝒴`
preserving structure maps and `R` representing `p ×_𝒴 τ`, the first projection of the 2-fibre
product of the point functor of `τ` with the induced functor on total categories is equivalent over the site
of `U.left.obj` to the category of elements of the restriction of `R` to that site. -/
private theorem mrNonemptyEquivalenceOver :
    Nonempty (Stacks.StacksRepresentableCFG.EquivalenceOver
      (Stacks.CategoryTheory.TwoFibreProductOver.fst (Over.map U.hom)
        (totalProjection B S hS 𝒳) (totalProjection B S hS 𝒴)
        (mrPointFunctor B S hS 𝒴 U.left.property U.hom.hom τ hτ)
        (totalFunctor B S hS p))
      (Stacks.CategoryTheory.presheafOfCategories ((spaceRestriction B U.left.obj U.left.property R.space
        R.toBase).toFunctor ⋙ typeToCat)).p) := by
  let E := Stacks.CategoryTheory.presheafOfCategories ((spaceRestriction B U.left.obj U.left.property R.space
    R.toBase).toFunctor ⋙ typeToCat)
  have hp₁ : (Stacks.CategoryTheory.Functor.IsFiberedInGroupoids E.p) := by
    apply Stacks.CategoryTheory.Functor.IsFiberedInGroupoids.mk'
    intro W
    have hG : IsGroupoid (((spaceRestriction B U.left.obj U.left.property R.space
        R.toBase).toFunctor ⋙ typeToCat).toPseudofunctor'.obj ⟨Opposite.op W⟩) :=
      inferInstanceAs (IsGroupoid (Discrete ((spaceRestriction B U.left.obj U.left.property
        R.space R.toBase).toFunctor.obj (Opposite.op W))))
    let eqv := (Functor.Fiber.inducedFunctor
        (Pseudofunctor.CoGrothendieck.comp_const
          (((spaceRestriction B U.left.obj U.left.property R.space
            R.toBase).toFunctor ⋙ typeToCat)).toPseudofunctor' W)).asEquivalence
    exact @isGroupoid_of_reflects_iso _ _ _ _ eqv.inverse
      eqv.fullyFaithfulInverse.reflectsIsomorphisms hG
  have hfA : (totalFunctor B S hS p) ⋙
      (totalProjection B S hS 𝒴) = (totalProjection B S hS 𝒳) := by
    simpa only [toBigFppfFunctor_def, toBigFppfProj_def] using
      toBigFppfFunctor_comp_proj B S hS p
  have hp₂ := Stacks.AlgebraicGeometry.Stack.fst_isFiberedInGroupoids_overMap U.hom
    (totalProjection B S hS 𝒳) (totalProjection B S hS 𝒴)
    (mrPointFunctor B S hS 𝒴 U.left.property U.hom.hom τ hτ)
    (totalFunctor B S hS p)
    (by simpa only [toBigFppfProj_def] using toBigFppfProj_isFiberedInGroupoids B S hS 𝒳)
    (by simpa only [toBigFppfProj_def] using toBigFppfProj_isFiberedInGroupoids B S hS 𝒴)
    ((congrArg (mrPointFunctor B S hS 𝒴 U.left.property U.hom.hom τ hτ ⋙ ·)
      (toBigFppfProj_def B S hS 𝒴).symm).trans
        (mrPointFunctor_comp_proj B S hS 𝒴 U.left.property U.hom.hom τ hτ)) hfA
  have hKe : (mrKK (𝒳 := 𝒳) (p := p) (R := R) hτ).IsEquivalence :=
    { faithful := mrKK_faithful hτ, full := mrKK_full hτ, essSurj := mrKK_essSurj hτ }
  exact ⟨(Stacks.StacksRepresentableCFG.equivalenceOverOfIsEquivalence hp₁ hp₂ (mrKK (𝒳 := 𝒳) (p := p) (R := R) hτ) rfl hKe).symm⟩

/-- **The 2-fibre product of a point functor, over the total categories.** For `τ : h_U ⟶ 𝒴`
preserving structure maps and `R` representing `p ×_𝒴 τ`, the first projection of the 2-fibre
product of the point functor of `τ` with the induced functor between the total categories
`ToBigFppfObj`, over the projections of those total categories, is equivalent over the site of
`U.left.obj` to the category of elements of the restriction of `R` to that site. -/
theorem mrNonemptyEquivalenceOver_mixed :
    Nonempty (Stacks.StacksRepresentableCFG.EquivalenceOver
      (Stacks.CategoryTheory.TwoFibreProductOver.fst (Over.map U.hom)
        (toBigFppfProj B S hS 𝒳) (toBigFppfProj B S hS 𝒴)
        (mrPointFunctor B S hS 𝒴 U.left.property U.hom.hom τ hτ)
        (toBigFppfFunctor B S hS p))
      (Stacks.CategoryTheory.presheafOfCategories ((spaceRestriction B U.left.obj U.left.property R.space
        R.toBase).toFunctor ⋙ typeToCat)).p) := by
  obtain ⟨E⟩ := mrNonemptyEquivalenceOver (𝒳 := 𝒳) (𝒴 := 𝒴) (p := p) (U := U) (τ := τ)
    (R := R) hτ
  rw [toBigFppfProj_def B S hS 𝒳, toBigFppfProj_def B S hS 𝒴, toBigFppfFunctor_def B S hS p]
  exact ⟨E⟩

end MrBridge


/-- **The bridge preserves representability by algebraic spaces.** Let `p : 𝒳 ⟶ 𝒴` be a morphism
of stacks over `S` such that for every `V` over `S` in `B` and every `V`-point of `𝒴` over `S`,
the 2-fibre product `h_V ×_𝒴 𝒳` is represented by an algebraic space (in the project sense,
`SpaceRep`) admitting an étale presentation by a scheme of `B`. Then the image of `p` under
`toCatFiberedInGroupoidsMap` is representable by algebraic spaces in the sense of
StacksFrontier. -/
@[blueprint "def.stack_layer.stacks_bridge.morphism_representable"]
theorem isRepresentableByAlgebraicSpaces_toCatFiberedInGroupoidsMap
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {𝒳 𝒴 : StackOver S} (p : StackOver.Hom 𝒳 𝒴)
    (hp : ∀ (V : Stacks.AlgebraicGeometry.BigFppfOver B S hS)
      (y : (schemeStack V.left.obj).toSchPseudofunctor.StrongTrans
        𝒴.X.toSchPseudofunctor)
      (hy : ∀ (T : Scheme.{u}) (h : T ⟶ V.left.obj),
        𝒴.str ((y.app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ V.left.obj)) from ⟨⟨h⟩⟩)) = h ≫ V.hom.hom),
      ∃ (R : SpaceRep p.left y) (π : EtalePresentation R.space), B.Contains π.U) :
    Stacks.AlgebraicGeometry.Stack.IsRepresentableByAlgebraicSpaces B S hS
      (toCatFiberedInGroupoidsMap B S hS p).hom := by
  let C := Stacks.CategoryTheory.CatFiberedInGroupoids.{u, u, u + 1, u + 1} (Stacks.AlgebraicGeometry.BigFppfOver B S hS)
  have transport {X Y X' Y' : C} {F : X ⟶ Y} {F' : X' ⟶ Y'}
      (hX : X = X') (hY : Y = Y') (hF : HEq F F')
      (h : Stacks.AlgebraicGeometry.Stack.IsRepresentableByAlgebraicSpaces B S hS F'.hom) :
      Stacks.AlgebraicGeometry.Stack.IsRepresentableByAlgebraicSpaces B S hS F.hom := by
    subst X'
    subst Y'
    cases eq_of_heq hF
    exact h
  refine transport (toCatFiberedInGroupoids_def B S hS 𝒳)
    (toCatFiberedInGroupoids_def B S hS 𝒴) (toCatFiberedInGroupoidsMap_heq B S hS p) ?_
  intro U _ _ y hy
  have hp𝒴 : (Stacks.CategoryTheory.Functor.IsFiberedInGroupoids (totalProjection B S hS 𝒴)) := by
    simpa only [toBigFppfProj_def] using toBigFppfProj_isFiberedInGroupoids B S hS 𝒴
  let one : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property := Over.mk (𝟙 _)
  obtain ⟨Y, hY⟩ : ∃ Y, y.obj one = Y := ⟨_, rfl⟩
  have hYb : Y.base = (Over.map U.hom).obj one := by
    rw [← hY]
    exact Functor.congr_obj hy one
  obtain ⟨⟨b, β⟩, hβ⟩ := Y
  dsimp only at hYb
  subst hYb
  let τ := pointTrans 𝒴.X.toSchPseudofunctor U.left.obj β
  have hτ : ∀ (T : Scheme.{u}) (h : T ⟶ U.left.obj), 𝒴.str ((τ.app (.mk (op T))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (T ⟶ U.left.obj)) from ⟨⟨h⟩⟩)) = h ≫ U.hom.hom := by
    intro T h
    refine (str_pullback 𝒴 h β).trans ?_
    rw [hβ]
    simp [one]
  let P := mrPointFunctor B S hS 𝒴 U.left.property U.hom.hom τ hτ
  have hP : P ⋙ totalProjection B S hS 𝒴 = Over.map U.hom :=
    (congrArg (P ⋙ ·) (toBigFppfProj_def B S hS 𝒴).symm).trans
      (mrPointFunctor_comp_proj B S hS 𝒴 U.left.property U.hom.hom τ hτ)
  obtain ⟨θ₀, hθ₀⟩ : ∃ θ₀ : y.obj one ⟶ P.obj one,
      (totalProjection B S hS 𝒴).IsHomLift (𝟙 ((Over.map U.hom).obj one)) θ₀ := by
    rw [hY, show P.obj one = _ from mrPointFunctor_obj B S hS 𝒴 U.left.property U.hom.hom τ hτ one]
    let φ : ToBigFppfHom (⟨⟨(Over.map U.hom).obj one, β⟩, hβ⟩ : ToBigFppfObj B S hS 𝒴)
        { base := (Over.map (ObjectProperty.homMk U.hom.hom)).obj one
          fiber := (τ.app (.mk (op one.left.obj))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (one.left.obj ⟶ U.left.obj)) from ⟨⟨one.hom.hom⟩⟩)
          str_eq := hτ _ _ } :=
      ⟨𝟙 _, (Cat.Hom.toNatIso (𝒴.X.toSchPseudofunctor.mapId (.mk (op U.left.obj)))).inv.app β ≫
        (𝒴.X.toSchPseudofunctor.map (𝟙 (.mk (op U.left.obj)))).toFunctor.map
          ((Cat.Hom.toNatIso (𝒴.X.toSchPseudofunctor.mapId (.mk (op U.left.obj)))).inv.app β)⟩
    refine ⟨φ, ?_⟩
    simpa only [toBigFppfProj_def] using
      toBigFppfProj_isHomLift_of B S hS φ _ rfl rfl (by simp; rfl)
  obtain ⟨θ, hθ⟩ := exists_verticalIso_of_isTerminal hp𝒴 (fun k => Stacks.CategoryTheory.Functor.isHomLift_map_of_comp_eq hy _ k)
    (fun k => Stacks.CategoryTheory.Functor.isHomLift_map_of_comp_eq hP _ k) Over.mkIdTerminal θ₀ hθ₀
  obtain ⟨R, π, hπ⟩ := hp U τ hτ
  refine ⟨(spaceRestriction B U.left.obj U.left.property R.space R.toBase).toFunctor,
    isAlgebraicSpace_spaceRestriction B U.left.obj U.left.property R.space R.isAlgebraicSpace
      R.toBase π hπ, ?_⟩
  obtain ⟨Ecore⟩ := mrNonemptyEquivalenceOver (B := B) (S := S) (hS := hS) (𝒳 := 𝒳) (𝒴 := 𝒴)
    (p := p) (U := U) (τ := τ) (R := R) hτ
  exact ⟨(Stacks.CategoryTheory.TwoFibreProductOver.mapFstIsoEquivalenceOver θ hθ).trans Ecore⟩
