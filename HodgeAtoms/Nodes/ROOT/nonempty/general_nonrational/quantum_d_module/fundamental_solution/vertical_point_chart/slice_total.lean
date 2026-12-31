module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans
public import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp
public import HodgeAtoms.Nodes.«def».stack_layer.groupoid_valued
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_inclusion
import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_map_iso
import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp.api
import HodgeAtoms.Nodes.«def».stack_layer.lift_strong_trans_iso
import StacksFrontier.CategoryTheory.Bicategory.CoGrothendieckInverseImageDescent

/-!
# Families over a slice as families over all schemes

A strong transformation from a pseudofunctor on the slice over `S` to the restriction of a
pseudofunctor on all schemes gives a functor of total categories.
-/

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

/-- Forget the universe lift of the arrows in the fibres of a pseudofunctor. -/
def coGrothendieckDownULift {C : Type 1} [Category.{0} C]
    (X : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{0, 1}) :
    (X.comp catULift.{1}).CoGrothendieck ⥤ X.CoGrothendieck where
  obj x := ⟨x.base, x.fiber⟩
  map φ := Pseudofunctor.CoGrothendieck.Hom.mk φ.base φ.fiber.down
  map_id x := by
    fapply Pseudofunctor.CoGrothendieck.Hom.ext
    · rfl
    · erw [eqToHom_refl, Category.comp_id]
      simp [Pseudofunctor.comp_mapId, catULift, StrictPseudofunctor.mk'',
        NatTrans.toCatHom₂_toNatTrans, CategoryTheory.Functor.whiskerLeft_app,
        CategoryTheory.Functor.whiskerRight_app]
      rfl
  map_comp φ ψ := by
    fapply Pseudofunctor.CoGrothendieck.Hom.ext
    · rfl
    · erw [eqToHom_refl, Category.comp_id]
      simp [Pseudofunctor.comp_mapComp, catULift, StrictPseudofunctor.mk'',
        NatTrans.toCatHom₂_toNatTrans, CategoryTheory.Functor.whiskerLeft_app,
        CategoryTheory.Functor.whiskerRight_app]
      rfl

variable {S : Scheme.{0}}

/-- The functor of total categories given by a transformation from a pseudofunctor on the slice
to the restriction of a pseudofunctor on all schemes. -/
def sliceTotal {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}} {X : SchPseudofunctor.{0}}
    (j : F ⟶ (Over.forget S).op.toPseudofunctor.comp (X.comp catULift.{1})) :
    F.CoGrothendieck ⥤ X.CoGrothendieck :=
  Pseudofunctor.CoGrothendieck.map j ⋙ coGrothendieckPrecomp (Over.forget S) (X.comp catULift.{1}) ⋙
    coGrothendieckDownULift X

/-- The base scheme of an object over the slice. -/
def sliceTotalBase {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}} {X : SchPseudofunctor.{0}}
    (j : F ⟶ (Over.forget S).op.toPseudofunctor.comp (X.comp catULift.{1})) :
    sliceTotal j ⋙ Pseudofunctor.CoGrothendieck.forget X ≅
      Pseudofunctor.CoGrothendieck.forget F ⋙ Over.forget S :=
  NatIso.ofComponents (fun x => Iso.refl x.base.left) (fun f =>
    (Category.comp_id f.base.left).trans (Category.id_comp f.base.left).symm)

/-- The functor of total categories given by a transformation before the universe lift of its
source. -/
def sliceTotalDown {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}} {X : SchPseudofunctor.{0}}
    (j : F ⟶ (Over.forget S).op.toPseudofunctor.comp X) :
    (F.comp catULift.{1}).CoGrothendieck ⥤ X.CoGrothendieck :=
  coGrothendieckDownULift F ⋙ Pseudofunctor.CoGrothendieck.map j ⋙
    coGrothendieckPrecomp (Over.forget S) X

/-- The base scheme of an object over the slice. -/
def sliceTotalDownBase {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}} {X : SchPseudofunctor.{0}}
    (j : F ⟶ (Over.forget S).op.toPseudofunctor.comp X) :
    sliceTotalDown j ⋙ Pseudofunctor.CoGrothendieck.forget X ≅
      Pseudofunctor.CoGrothendieck.forget (F.comp catULift.{1}) ⋙ Over.forget S :=
  NatIso.ofComponents (fun x => Iso.refl x.base.left) (fun f =>
    (Category.comp_id f.base.left).trans (Category.id_comp f.base.left).symm)

/-- The functor of total categories of a slice inclusion is the composite of the functor of
the transformation, precomposition along the forgetful functor and lowering the lift. -/
theorem sliceTotal_eq {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}} {X : SchPseudofunctor.{0}}
    (j : F ⟶ (Over.forget S).op.toPseudofunctor.comp (X.comp catULift.{1})) :
    sliceTotal j = Pseudofunctor.CoGrothendieck.map j ⋙
      coGrothendieckPrecomp (Over.forget S) (X.comp catULift.{1}) ⋙
        coGrothendieckDownULift X := by
  rfl

/-- The functor of total categories of a transformation before the universe lift of its source
is the composite of lowering, the functor of the transformation and precomposition. -/
theorem sliceTotalDown_eq {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {X : SchPseudofunctor.{0}}
    (j : F ⟶ (Over.forget S).op.toPseudofunctor.comp X) :
    sliceTotalDown j = coGrothendieckDownULift F ⋙ Pseudofunctor.CoGrothendieck.map j ⋙
      coGrothendieckPrecomp (Over.forget S) X := by
  rfl

/-- The identity morphism of a scheme is the transport along any equality from it to itself. -/
theorem eqToHom_self {a : Scheme.{0}} (p : a = a) : eqToHom p = 𝟙 a := by
  cases p
  rfl

/-- Lowering the universe lift of the morphisms preserves the base object. -/
theorem coGrothendieckDownULift_obj_base {X : SchPseudofunctor.{0}}
    (x : (X.comp catULift.{1}).CoGrothendieck) :
    ((coGrothendieckDownULift X).obj x).base = x.base := by
  rfl

/-- The base scheme of an object in the total category under `sliceTotal` is the underlying
scheme over `S`. -/
theorem sliceTotal_obj_base {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    {X : SchPseudofunctor.{0}}
    (j : F ⟶ (Over.forget S).op.toPseudofunctor.comp (X.comp catULift.{1}))
    (x : F.CoGrothendieck) :
    ((sliceTotal j).obj x).base = x.base.left := by
  rfl

/-- The base scheme of an object in the total category under `sliceTotalDown` is the
underlying scheme over `S`. -/
theorem sliceTotalDown_obj_base {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {X : SchPseudofunctor.{0}}
    (j : F ⟶ (Over.forget S).op.toPseudofunctor.comp X)
    (x : (F.comp catULift.{1}).CoGrothendieck) :
    ((sliceTotalDown j).obj x).base = x.base.left := by
  rfl

/-- The composite of `sliceTotal` with the functor of a transformation on all schemes sends
an object to one over the underlying scheme. -/
theorem sliceTotal_comp_obj_base {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    {X Y : SchPseudofunctor.{0}}
    (j : F ⟶ (Over.forget S).op.toPseudofunctor.comp (X.comp catULift.{1})) (f : X ⟶ Y)
    (x : F.CoGrothendieck) :
    ((sliceTotal j ⋙ Pseudofunctor.CoGrothendieck.map f).obj x).base = x.base.left := by
  rfl

/-- The composite of `sliceTotalDown` with the functor of a transformation on all schemes
sends an object to one over the underlying scheme. -/
theorem sliceTotalDown_comp_obj_base {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {X Y : SchPseudofunctor.{0}}
    (j : F ⟶ (Over.forget S).op.toPseudofunctor.comp X) (f : X ⟶ Y)
    (x : (F.comp catULift.{1}).CoGrothendieck) :
    ((sliceTotalDown j ⋙ Pseudofunctor.CoGrothendieck.map f).obj x).base = x.base.left := by
  rfl

/-- The composite of the functor of a transformation on the slice with `sliceTotal` sends
an object to one over the underlying scheme. -/
theorem comp_map_sliceTotal_obj_base {F G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    {X : SchPseudofunctor.{0}} (k : G ⟶ F)
    (j : F ⟶ (Over.forget S).op.toPseudofunctor.comp (X.comp catULift.{1}))
    (x : G.CoGrothendieck) :
    ((Pseudofunctor.CoGrothendieck.map k ⋙ sliceTotal j).obj x).base = x.base.left := by
  rfl

/-- The object of schemes under `sliceTotal` followed by forgetting is the underlying scheme. -/
theorem sliceTotal_forget_obj {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    {X : SchPseudofunctor.{0}}
    (j : F ⟶ (Over.forget S).op.toPseudofunctor.comp (X.comp catULift.{1}))
    (x : F.CoGrothendieck) :
    (sliceTotal j ⋙ Pseudofunctor.CoGrothendieck.forget X).obj x = x.base.left := by
  rfl

/-- The object of schemes under `sliceTotalDown` followed by forgetting is the underlying
scheme. -/
theorem sliceTotalDown_forget_obj {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {X : SchPseudofunctor.{0}}
    (j : F ⟶ (Over.forget S).op.toPseudofunctor.comp X)
    (x : (F.comp catULift.{1}).CoGrothendieck) :
    (sliceTotalDown j ⋙ Pseudofunctor.CoGrothendieck.forget X).obj x = x.base.left := by
  rfl

/-- The object of schemes under forgetting a total category over the slice is the underlying
scheme. -/
theorem forget_over_obj {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    (x : F.CoGrothendieck) :
    (Pseudofunctor.CoGrothendieck.forget F ⋙ Over.forget S).obj x = x.base.left := by
  rfl

/-- The object of schemes under forgetting a lifted total category over the slice is the
underlying scheme. -/
theorem forget_overDown_obj {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (x : (F.comp catULift.{1}).CoGrothendieck) :
    (Pseudofunctor.CoGrothendieck.forget (F.comp catULift.{1}) ⋙ Over.forget S).obj x =
      x.base.left := by
  rfl

/-- The two objects of schemes in the base isomorphism of `sliceTotal` are equal. -/
theorem sliceTotalBase_obj_eq {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    {X : SchPseudofunctor.{0}}
    (j : F ⟶ (Over.forget S).op.toPseudofunctor.comp (X.comp catULift.{1}))
    (x : F.CoGrothendieck) :
    (sliceTotal j ⋙ Pseudofunctor.CoGrothendieck.forget X).obj x =
      (Pseudofunctor.CoGrothendieck.forget F ⋙ Over.forget S).obj x := by
  rfl

/-- The component of the base isomorphism of `sliceTotal` is the transport along the
equality of the two objects of schemes. -/
theorem sliceTotalBase_hom_app {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    {X : SchPseudofunctor.{0}}
    (j : F ⟶ (Over.forget S).op.toPseudofunctor.comp (X.comp catULift.{1}))
    (x : F.CoGrothendieck) :
    (sliceTotalBase j).hom.app x = eqToHom (sliceTotalBase_obj_eq j x) := by
  rfl

/-- The component of the inverse of the base isomorphism of `sliceTotal` is the transport
along the equality of the two objects of schemes. -/
theorem sliceTotalBase_inv_app {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    {X : SchPseudofunctor.{0}}
    (j : F ⟶ (Over.forget S).op.toPseudofunctor.comp (X.comp catULift.{1}))
    (x : F.CoGrothendieck) :
    (sliceTotalBase j).inv.app x = eqToHom (sliceTotalBase_obj_eq j x).symm := by
  rfl

/-- The two objects of schemes in the base isomorphism of `sliceTotalDown` are equal. -/
theorem sliceTotalDownBase_obj_eq {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {X : SchPseudofunctor.{0}}
    (j : F ⟶ (Over.forget S).op.toPseudofunctor.comp X)
    (x : (F.comp catULift.{1}).CoGrothendieck) :
    (sliceTotalDown j ⋙ Pseudofunctor.CoGrothendieck.forget X).obj x =
      (Pseudofunctor.CoGrothendieck.forget (F.comp catULift.{1}) ⋙ Over.forget S).obj x := by
  rfl

/-- The component of the base isomorphism of `sliceTotalDown` is the transport along the
equality of the two objects of schemes. -/
theorem sliceTotalDownBase_hom_app {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {X : SchPseudofunctor.{0}}
    (j : F ⟶ (Over.forget S).op.toPseudofunctor.comp X)
    (x : (F.comp catULift.{1}).CoGrothendieck) :
    (sliceTotalDownBase j).hom.app x = eqToHom (sliceTotalDownBase_obj_eq j x) := by
  rfl

/-- The component of the inverse of the base isomorphism of `sliceTotalDown` is the transport
along the equality of the two objects of schemes. -/
theorem sliceTotalDownBase_inv_app {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {X : SchPseudofunctor.{0}}
    (j : F ⟶ (Over.forget S).op.toPseudofunctor.comp X)
    (x : (F.comp catULift.{1}).CoGrothendieck) :
    (sliceTotalDownBase j).inv.app x = eqToHom (sliceTotalDownBase_obj_eq j x).symm := by
  rfl

/-- Lowering the universe lift of the morphisms and then forgetting is the base morphism,
transported along the equalities of base objects. -/
theorem coGrothendieckDownULift_forget_map {X : SchPseudofunctor.{0}}
    {x y : (X.comp catULift.{1}).CoGrothendieck} (φ : x ⟶ y) :
    (Pseudofunctor.CoGrothendieck.forget X).map ((coGrothendieckDownULift X).map φ) =
      eqToHom (coGrothendieckDownULift_obj_base x) ≫ φ.base ≫
        eqToHom (coGrothendieckDownULift_obj_base y).symm := by
  have h : (Pseudofunctor.CoGrothendieck.forget X).map ((coGrothendieckDownULift X).map φ) =
      φ.base := by
    rfl
  rw [h]
  simp only [coGrothendieckDownULift_obj_base, eqToHom_self, Category.id_comp, Category.comp_id]

/-- The fibre isomorphism between the values at an object of a transformation and of the
universe lift of another, obtained by lowering the components of an isomorphism between
them. -/
def sliceTotalIsoDownFiberIso {F₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {X : SchPseudofunctor.{0}}
    {i : F₀ ⟶ (Over.forget S).op.toPseudofunctor.comp X}
    {j : F₀.comp catULift.{1} ⟶
      (Over.forget S).op.toPseudofunctor.comp (X.comp catULift.{1})}
    (e : ∀ T, j.app T ≅ (liftStrongTrans.{1} i).app T)
    (x : (F₀.comp catULift.{1}).CoGrothendieck) :
    @Iso (X.obj ⟨op x.base.left⟩) _
      (ULiftHom.objDown.{1} ((j.app ⟨op x.base⟩).toFunctor.obj x.fiber))
      ((i.app ⟨op x.base⟩).toFunctor.obj x.fiber) where
  hom := ((e ⟨op x.base⟩).hom.toNatTrans.app x.fiber).down
  inv := ((e ⟨op x.base⟩).inv.toNatTrans.app x.fiber).down
  hom_inv_id := by
    have h := congrArg ULift.down
      (congrArg (fun m => m.toNatTrans.app x.fiber) (e ⟨op x.base⟩).hom_inv_id)
    exact h
  inv_hom_id := by
    have h := congrArg ULift.down
      (congrArg (fun m => m.toNatTrans.app x.fiber) (e ⟨op x.base⟩).inv_hom_id)
    exact h

/-- The vertical isomorphism in the total category of `X` between the values of a
transformation and of the lift of another at an object, lowered from an isomorphism between
them. -/
def sliceTotalIsoDownComponent {F₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {X : SchPseudofunctor.{0}}
    {i : F₀ ⟶ (Over.forget S).op.toPseudofunctor.comp X}
    {j : F₀.comp catULift.{1} ⟶
      (Over.forget S).op.toPseudofunctor.comp (X.comp catULift.{1})}
    (e : ∀ T, j.app T ≅ (liftStrongTrans.{1} i).app T)
    (x : (F₀.comp catULift.{1}).CoGrothendieck) :
    (sliceTotal j).obj x ≅ (sliceTotalDown i).obj x :=
  (Pseudofunctor.CoGrothendieck.ι X x.base.left).mapIso (sliceTotalIsoDownFiberIso.{1} e x)

/-- The base objects of the values of a transformation and of the lift of another at an
object are equal. -/
theorem sliceTotalIsoDown_obj_base_eq {F₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {X : SchPseudofunctor.{0}}
    {i : F₀ ⟶ (Over.forget S).op.toPseudofunctor.comp X}
    {j : F₀.comp catULift.{1} ⟶
      (Over.forget S).op.toPseudofunctor.comp (X.comp catULift.{1})}
    (x : (F₀.comp catULift.{1}).CoGrothendieck) :
    ((sliceTotal j).obj x).base = ((sliceTotalDown i).obj x).base := by
  rfl

/-- The vertical isomorphism lowered from an isomorphism of transformations lies over the
transport along the equality of base objects. -/
theorem sliceTotalIsoDownComponent_hom_base {F₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {X : SchPseudofunctor.{0}}
    {i : F₀ ⟶ (Over.forget S).op.toPseudofunctor.comp X}
    {j : F₀.comp catULift.{1} ⟶
      (Over.forget S).op.toPseudofunctor.comp (X.comp catULift.{1})}
    (e : ∀ T, j.app T ≅ (liftStrongTrans.{1} i).app T)
    (x : (F₀.comp catULift.{1}).CoGrothendieck) :
    ((sliceTotalIsoDownComponent e x).hom).base =
      eqToHom (sliceTotalIsoDown_obj_base_eq x) := by
  rfl

/-- The vertical isomorphisms lowered from an isomorphism between a transformation and the
lift of another are natural when the isomorphism is compatible with restriction. -/
theorem sliceTotalIsoDownComponent_naturality {F₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {X : SchPseudofunctor.{0}}
    {i : F₀ ⟶ (Over.forget S).op.toPseudofunctor.comp X}
    {j : F₀.comp catULift.{1} ⟶
      (Over.forget S).op.toPseudofunctor.comp (X.comp catULift.{1})}
    (e : ∀ T, j.app T ≅ (liftStrongTrans.{1} i).app T)
    (he : ∀ {a b : LocallyDiscrete (Over S)ᵒᵖ} (f : a ⟶ b),
      (F₀.comp catULift.{1}).map f ◁ (e b).hom ≫ ((liftStrongTrans.{1} i).naturality f).hom =
        (j.naturality f).hom ≫ (e a).hom ▷
          ((Over.forget S).op.toPseudofunctor.comp (X.comp catULift.{1})).map f)
    {x y : (F₀.comp catULift.{1}).CoGrothendieck} (φ : x ⟶ y) :
    (sliceTotal j).map φ ≫ (sliceTotalIsoDownComponent e y).hom =
      (sliceTotalIsoDownComponent e x).hom ≫ (sliceTotalDown i).map φ := by
  have h1 : ((e ⟨op x.base⟩).hom.toNatTrans.app
        (((F₀.comp catULift.{1}).map φ.base.op.toLoc).toFunctor.obj y.fiber)).down ≫
        (i.naturality φ.base.op.toLoc).hom.toNatTrans.app y.fiber =
      ((j.naturality φ.base.op.toLoc).hom.toNatTrans.app y.fiber).down ≫
        ULift.down ((((Over.forget S).op.toPseudofunctor.comp (X.comp catULift.{1})).map
          φ.base.op.toLoc).toFunctor.map ((e ⟨op y.base⟩).hom.toNatTrans.app y.fiber)) := by
    have h := congrArg (fun m => m.toNatTrans.app y.fiber) (he φ.base.op.toLoc)
    simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app] at h
    have h2 := congrArg ULift.down h
    change ((e ⟨op x.base⟩).hom.toNatTrans.app
          (((F₀.comp catULift.{1}).map φ.base.op.toLoc).toFunctor.obj y.fiber)).down ≫
          (((liftStrongTrans.{1} i).naturality φ.base.op.toLoc).hom.toNatTrans.app
            y.fiber).down =
        ((j.naturality φ.base.op.toLoc).hom.toNatTrans.app y.fiber).down ≫
          ULift.down ((((Over.forget S).op.toPseudofunctor.comp (X.comp catULift.{1})).map
            φ.base.op.toLoc).toFunctor.map ((e ⟨op y.base⟩).hom.toNatTrans.app y.fiber))
      at h2
    rwa [liftStrongTrans_naturality_hom_down] at h2
  have h2' : (((j.app ⟨op x.base⟩).toFunctor.map φ.fiber).down ≫
        ((e ⟨op x.base⟩).hom.toNatTrans.app
          (((F₀.comp catULift.{1}).map φ.base.op.toLoc).toFunctor.obj y.fiber)).down) =
      ((e ⟨op x.base⟩).hom.toNatTrans.app x.fiber).down ≫
        (i.app ⟨op x.base⟩).toFunctor.map φ.fiber.down := by
    have h := (e ⟨op x.base⟩).hom.toNatTrans.naturality φ.fiber
    have h3 := congrArg ULift.down h
    change (((j.app ⟨op x.base⟩).toFunctor.map φ.fiber).down ≫
          ((e ⟨op x.base⟩).hom.toNatTrans.app
            (((F₀.comp catULift.{1}).map φ.base.op.toLoc).toFunctor.obj y.fiber)).down) =
        ((e ⟨op x.base⟩).hom.toNatTrans.app x.fiber).down ≫
          (i.app ⟨op x.base⟩).toFunctor.map φ.fiber.down at h3
    exact h3
  refine (comp_ι_map_eq _ _).trans (Eq.trans ?_ (ι_map_comp_eq _ _).symm)
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
  refine Eq.trans ?_ (Category.comp_id _).symm
  change (((j.app ⟨op x.base⟩).toFunctor.map φ.fiber).down ≫
        ((j.naturality φ.base.op.toLoc).hom.toNatTrans.app y.fiber).down) ≫
        ULift.down ((((Over.forget S).op.toPseudofunctor.comp (X.comp catULift.{1})).map
          φ.base.op.toLoc).toFunctor.map
            ((e ⟨op y.base⟩).hom.toNatTrans.app y.fiber)) =
      ((e ⟨op x.base⟩).hom.toNatTrans.app x.fiber).down ≫
        ((i.app ⟨op x.base⟩).toFunctor.map φ.fiber.down ≫
          (i.naturality φ.base.op.toLoc).hom.toNatTrans.app y.fiber)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h1.symm).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h2').trans (Category.assoc _ _ _))))

/-- The isomorphism of total functors obtained by composing a slice inclusion with the
restriction of a transformation on all schemes with its universe lift. -/
def sliceTotalWhiskerIso {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    {X Y : SchPseudofunctor.{0}}
    (j : F ⟶ (Over.forget S).op.toPseudofunctor.comp (X.comp catULift.{1})) (f : X ⟶ Y) :
    sliceTotal (j ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft
        (liftStrongTrans.{1} f)) ≅
      sliceTotal j ⋙ Pseudofunctor.CoGrothendieck.map f :=
  NatIso.ofComponents (fun x => Iso.refl _) (fun {x y} φ => by
    simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
    refine Eq.trans ?_ (Category.comp_id _).symm
    change ((((j ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft
        (liftStrongTrans.{1} f)).app ⟨op x.base⟩).toFunctor.map φ.fiber ≫
        ((j ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft
          (liftStrongTrans.{1} f)).naturality φ.base.op.toLoc).hom.toNatTrans.app
            y.fiber).down) =
      (f.app ⟨op x.base.left⟩).toFunctor.map
          (((j.app ⟨op x.base⟩).toFunctor.map φ.fiber ≫
            (j.naturality φ.base.op.toLoc).hom.toNatTrans.app y.fiber).down) ≫
        (f.naturality φ.base.left.op.toLoc).hom.toNatTrans.app
          ((j.app ⟨op y.base⟩).toFunctor.obj y.fiber)
    simp only [Pseudofunctor.StrongTrans.comp_app,
      Pseudofunctor.StrongTrans.comp_naturality_hom_app, Pseudofunctor.whiskerLeft_app,
      Pseudofunctor.whiskerLeft_naturality, Cat.Hom.comp_toFunctor, Functor.comp_map]
    change (f.app ⟨op x.base.left⟩).toFunctor.map
          (((j.app ⟨op x.base⟩).toFunctor.map φ.fiber).down) ≫
        ((f.app ⟨op x.base.left⟩).toFunctor.map
          (((j.naturality φ.base.op.toLoc).hom.toNatTrans.app y.fiber).down) ≫
        (((liftStrongTrans.{1} f).naturality φ.base.left.op.toLoc).hom.toNatTrans.app
          ((j.app ⟨op y.base⟩).toFunctor.obj y.fiber)).down) =
      (f.app ⟨op x.base.left⟩).toFunctor.map
          (((j.app ⟨op x.base⟩).toFunctor.map φ.fiber ≫
            (j.naturality φ.base.op.toLoc).hom.toNatTrans.app y.fiber).down) ≫
        (f.naturality φ.base.left.op.toLoc).hom.toNatTrans.app
          ((j.app ⟨op y.base⟩).toFunctor.obj y.fiber)
    rw [← Category.assoc, liftStrongTrans_naturality_hom_down, ← Functor.map_comp] <;> rfl)

/-- The base objects of the two total functors in the whiskering isomorphism are equal. -/
theorem sliceTotalWhisker_obj_base_eq {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    {X Y : SchPseudofunctor.{0}}
    (j : F ⟶ (Over.forget S).op.toPseudofunctor.comp (X.comp catULift.{1})) (f : X ⟶ Y)
    (x : F.CoGrothendieck) :
    ((sliceTotal (j ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft
        (liftStrongTrans.{1} f))).obj x).base =
      ((sliceTotal j ⋙ Pseudofunctor.CoGrothendieck.map f).obj x).base := by
  rfl

/-- The whiskering isomorphism lies over the transport along the equality of base objects. -/
theorem sliceTotalWhiskerIso_hom_app_base {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    {X Y : SchPseudofunctor.{0}}
    (j : F ⟶ (Over.forget S).op.toPseudofunctor.comp (X.comp catULift.{1})) (f : X ⟶ Y)
    (x : F.CoGrothendieck) :
    ((sliceTotalWhiskerIso j f).hom.app x).base =
      eqToHom (sliceTotalWhisker_obj_base_eq j f x) := by
  rfl

/-- The isomorphism of total functors obtained by composing a transformation before the
universe lift with the restriction of a transformation on all schemes. -/
def sliceTotalDownWhiskerIso {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {X Y : SchPseudofunctor.{0}}
    (j : F ⟶ (Over.forget S).op.toPseudofunctor.comp X) (f : X ⟶ Y) :
    sliceTotalDown (j ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft f) ≅
      sliceTotalDown j ⋙ Pseudofunctor.CoGrothendieck.map f :=
  NatIso.ofComponents (fun x => Iso.refl _) (fun {x y} φ => by
    simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
    refine Eq.trans ?_ (Category.comp_id _).symm
    change ((j ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft f).app
          ⟨op x.base⟩).toFunctor.map φ.fiber.down ≫
        ((j ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft f).naturality
          φ.base.op.toLoc).hom.toNatTrans.app y.fiber =
      (f.app ⟨op x.base.left⟩).toFunctor.map
          ((j.app ⟨op x.base⟩).toFunctor.map φ.fiber.down ≫
            (j.naturality φ.base.op.toLoc).hom.toNatTrans.app y.fiber) ≫
        (f.naturality φ.base.left.op.toLoc).hom.toNatTrans.app
          ((j.app ⟨op y.base⟩).toFunctor.obj y.fiber)
    simp only [Pseudofunctor.StrongTrans.comp_app,
      Pseudofunctor.StrongTrans.comp_naturality_hom_app, Pseudofunctor.whiskerLeft_app,
      Pseudofunctor.whiskerLeft_naturality, Cat.Hom.comp_toFunctor, Functor.comp_map]
    change (f.app ⟨op x.base.left⟩).toFunctor.map
          ((j.app ⟨op x.base⟩).toFunctor.map φ.fiber.down) ≫
        ((f.app ⟨op x.base.left⟩).toFunctor.map
          ((j.naturality φ.base.op.toLoc).hom.toNatTrans.app y.fiber) ≫
        (f.naturality φ.base.left.op.toLoc).hom.toNatTrans.app
          ((j.app ⟨op y.base⟩).toFunctor.obj y.fiber)) =
      (f.app ⟨op x.base.left⟩).toFunctor.map
          ((j.app ⟨op x.base⟩).toFunctor.map φ.fiber.down ≫
            (j.naturality φ.base.op.toLoc).hom.toNatTrans.app y.fiber) ≫
        (f.naturality φ.base.left.op.toLoc).hom.toNatTrans.app
          ((j.app ⟨op y.base⟩).toFunctor.obj y.fiber)
    rw [← Category.assoc, ← Functor.map_comp])

/-- The base objects of the two total functors in the downward whiskering isomorphism are
equal. -/
theorem sliceTotalDownWhisker_obj_base_eq {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {X Y : SchPseudofunctor.{0}}
    (j : F ⟶ (Over.forget S).op.toPseudofunctor.comp X) (f : X ⟶ Y)
    (x : (F.comp catULift.{1}).CoGrothendieck) :
    ((sliceTotalDown (j ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft f)).obj x).base =
      ((sliceTotalDown j ⋙ Pseudofunctor.CoGrothendieck.map f).obj x).base := by
  rfl

/-- The downward whiskering isomorphism lies over the transport along the equality of base
objects. -/
theorem sliceTotalDownWhiskerIso_hom_app_base {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {X Y : SchPseudofunctor.{0}}
    (j : F ⟶ (Over.forget S).op.toPseudofunctor.comp X) (f : X ⟶ Y)
    (x : (F.comp catULift.{1}).CoGrothendieck) :
    ((sliceTotalDownWhiskerIso j f).hom.app x).base =
      eqToHom (sliceTotalDownWhisker_obj_base_eq j f x) := by
  rfl

/-- The isomorphism between the total functor of a composite on the slice and the composite
of the total functors, from pseudo-functoriality of the Grothendieck construction. -/
def sliceTotalCompIso {F G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    {X : SchPseudofunctor.{0}} (k : G ⟶ F)
    (j : F ⟶ (Over.forget S).op.toPseudofunctor.comp (X.comp catULift.{1})) :
    sliceTotal (k ≫ j) ≅ Pseudofunctor.CoGrothendieck.map k ⋙ sliceTotal j := by
  rw [sliceTotal_eq, sliceTotal_eq]
  exact Functor.isoWhiskerRight (Pseudofunctor.CoGrothendieck.mapCompIso k j) _

/-- The base objects of the two total functors in the composition isomorphism are equal. -/
theorem sliceTotalComp_obj_base_eq {F G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    {X : SchPseudofunctor.{0}} (k : G ⟶ F)
    (j : F ⟶ (Over.forget S).op.toPseudofunctor.comp (X.comp catULift.{1}))
    (x : G.CoGrothendieck) :
    ((sliceTotal (k ≫ j)).obj x).base =
      ((Pseudofunctor.CoGrothendieck.map k ⋙ sliceTotal j).obj x).base := by
  rfl

/-- The composition isomorphism lies over the transport along the equality of base objects. -/
theorem sliceTotalCompIso_hom_app_base {F G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    {X : SchPseudofunctor.{0}} (k : G ⟶ F)
    (j : F ⟶ (Over.forget S).op.toPseudofunctor.comp (X.comp catULift.{1}))
    (x : G.CoGrothendieck) :
    ((sliceTotalCompIso k j).hom.app x).base =
      eqToHom (sliceTotalComp_obj_base_eq k j x) := by
  rfl

/-- The isomorphism of total functors induced by an isomorphism of transformations. -/
def sliceTotalIso {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}} {X : SchPseudofunctor.{0}}
    {j j' : F ⟶ (Over.forget S).op.toPseudofunctor.comp (X.comp catULift.{1})}
    (k : j ≅ j') : sliceTotal j ≅ sliceTotal j' :=
  NatIso.ofComponents (fun x => (coGrothendieckDownULift X).mapIso
    ((coGrothendieckPrecomp (Over.forget S) (X.comp catULift.{1})).mapIso
      ((coGrothendieckMapIso k).app x))) (fun {x y} φ => by
    simp only [NatIso.ofComponents_hom_app, Functor.mapIso_hom]
    change (coGrothendieckDownULift X).map
        ((coGrothendieckPrecomp (Over.forget S) (X.comp catULift.{1})).map
          ((Pseudofunctor.CoGrothendieck.map j).map φ)) ≫
        (coGrothendieckDownULift X).map
        ((coGrothendieckPrecomp (Over.forget S) (X.comp catULift.{1})).map
          ((coGrothendieckMapIso k).hom.app y)) =
      (coGrothendieckDownULift X).map
        ((coGrothendieckPrecomp (Over.forget S) (X.comp catULift.{1})).map
          ((coGrothendieckMapIso k).hom.app x)) ≫
        (coGrothendieckDownULift X).map
        ((coGrothendieckPrecomp (Over.forget S) (X.comp catULift.{1})).map
          ((Pseudofunctor.CoGrothendieck.map j').map φ))
    rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (fun m => (coGrothendieckDownULift X).map
      ((coGrothendieckPrecomp (Over.forget S) (X.comp catULift.{1})).map m))
      ((coGrothendieckMapIso k).hom.naturality φ))

/-- The base objects of the two total functors in the isomorphism induced by an isomorphism
of transformations are equal. -/
theorem sliceTotalIso_obj_base_eq {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    {X : SchPseudofunctor.{0}}
    {j j' : F ⟶ (Over.forget S).op.toPseudofunctor.comp (X.comp catULift.{1})}
    (k : j ≅ j') (x : F.CoGrothendieck) :
    ((sliceTotal j).obj x).base = ((sliceTotal j').obj x).base := by
  rfl

/-- The isomorphism induced by an isomorphism of transformations lies over the transport
along the equality of base objects. -/
theorem sliceTotalIso_hom_app_base {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    {X : SchPseudofunctor.{0}}
    {j j' : F ⟶ (Over.forget S).op.toPseudofunctor.comp (X.comp catULift.{1})}
    (k : j ≅ j') (x : F.CoGrothendieck) :
    ((sliceTotalIso k).hom.app x).base = eqToHom (sliceTotalIso_obj_base_eq k x) := by
  have hι : ∀ {a b : ((Over.forget S).op.toPseudofunctor.comp (X.comp catULift.{1})).obj
        ⟨op x.base⟩} (g : a ⟶ b),
      ((Pseudofunctor.CoGrothendieck.ι
        ((Over.forget S).op.toPseudofunctor.comp (X.comp catULift.{1})) x.base).map g).base =
        𝟙 x.base :=
    fun g => rfl
  simp only [sliceTotalIso, NatIso.ofComponents_hom_app, Functor.mapIso_hom,
    coGrothendieckPrecomp_map]
  change ((coGrothendieckDownULift X).map
      (Pseudofunctor.CoGrothendieck.Hom.mk
        ((Over.forget S).map ((coGrothendieckMapIso k).hom.app x).base)
        ((coGrothendieckMapIso k).hom.app x).fiber)).base =
    eqToHom (sliceTotalIso_obj_base_eq k x)
  rw [coGrothendieckMapIso_hom_app]
  show (Over.forget S).map
      (((Pseudofunctor.CoGrothendieck.ι
        ((Over.forget S).op.toPseudofunctor.comp (X.comp catULift.{1})) x.base).map
          ((k.hom.as.app ⟨op x.base⟩).toNatTrans.app x.fiber)).base) =
    eqToHom (sliceTotalIso_obj_base_eq k x)
  rw [hι]
  exact rfl

/-- The isomorphism of downward total functors induced by an isomorphism of transformations. -/
def sliceTotalDownIso {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}} {X : SchPseudofunctor.{0}}
    {j j' : F ⟶ (Over.forget S).op.toPseudofunctor.comp X} (k : j ≅ j') :
    sliceTotalDown j ≅ sliceTotalDown j' :=
  NatIso.ofComponents (fun x => (coGrothendieckPrecomp (Over.forget S) X).mapIso
    ((coGrothendieckMapIso k).app ((coGrothendieckDownULift F).obj x))) (fun {x y} φ => by
    simp only [NatIso.ofComponents_hom_app, Functor.mapIso_hom]
    change (coGrothendieckPrecomp (Over.forget S) X).map
        ((Pseudofunctor.CoGrothendieck.map j).map ((coGrothendieckDownULift F).map φ)) ≫
        (coGrothendieckPrecomp (Over.forget S) X).map
        ((coGrothendieckMapIso k).hom.app ((coGrothendieckDownULift F).obj y)) =
      (coGrothendieckPrecomp (Over.forget S) X).map
        ((coGrothendieckMapIso k).hom.app ((coGrothendieckDownULift F).obj x)) ≫
        (coGrothendieckPrecomp (Over.forget S) X).map
        ((Pseudofunctor.CoGrothendieck.map j').map ((coGrothendieckDownULift F).map φ))
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (fun m => (coGrothendieckPrecomp (Over.forget S) X).map m)
      ((coGrothendieckMapIso k).hom.naturality ((coGrothendieckDownULift F).map φ)))

/-- The base objects of the two downward total functors in the isomorphism induced by an
isomorphism of transformations are equal. -/
theorem sliceTotalDownIso_obj_base_eq {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {X : SchPseudofunctor.{0}}
    {j j' : F ⟶ (Over.forget S).op.toPseudofunctor.comp X} (k : j ≅ j')
    (x : (F.comp catULift.{1}).CoGrothendieck) :
    ((sliceTotalDown j).obj x).base = ((sliceTotalDown j').obj x).base := by
  rfl

/-- The isomorphism of downward total functors induced by an isomorphism of transformations
lies over the transport along the equality of base objects. -/
theorem sliceTotalDownIso_hom_app_base {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {X : SchPseudofunctor.{0}}
    {j j' : F ⟶ (Over.forget S).op.toPseudofunctor.comp X} (k : j ≅ j')
    (x : (F.comp catULift.{1}).CoGrothendieck) :
    ((sliceTotalDownIso k).hom.app x).base =
      eqToHom (sliceTotalDownIso_obj_base_eq k x) := by
  have hι : ∀ {a b : ((Over.forget S).op.toPseudofunctor.comp X).obj
        ⟨op ((coGrothendieckDownULift F).obj x).base⟩} (g : a ⟶ b),
      ((Pseudofunctor.CoGrothendieck.ι ((Over.forget S).op.toPseudofunctor.comp X)
        ((coGrothendieckDownULift F).obj x).base).map g).base =
        𝟙 ((coGrothendieckDownULift F).obj x).base :=
    fun g => rfl
  simp only [sliceTotalDownIso, NatIso.ofComponents_hom_app, Functor.mapIso_hom,
    coGrothendieckPrecomp_map]
  change (Over.forget S).map
      ((coGrothendieckMapIso k).hom.app ((coGrothendieckDownULift F).obj x)).base =
    eqToHom (sliceTotalDownIso_obj_base_eq k x)
  rw [coGrothendieckMapIso_hom_app]
  show (Over.forget S).map
      (((Pseudofunctor.CoGrothendieck.ι ((Over.forget S).op.toPseudofunctor.comp X)
        ((coGrothendieckDownULift F).obj x).base).map
          ((k.hom.as.app ⟨op ((coGrothendieckDownULift F).obj x).base⟩).toNatTrans.app
            ((coGrothendieckDownULift F).obj x).fiber)).base) =
    eqToHom (sliceTotalDownIso_obj_base_eq k x)
  rw [hι]
  exact rfl

end HodgeAtoms.Stack
