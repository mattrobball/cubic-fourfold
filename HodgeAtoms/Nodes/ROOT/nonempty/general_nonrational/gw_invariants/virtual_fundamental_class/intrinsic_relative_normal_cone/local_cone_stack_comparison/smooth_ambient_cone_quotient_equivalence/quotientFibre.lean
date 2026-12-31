module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.single_side_slice_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.sliceFibreCoherence
import HodgeAtoms.Nodes.«def».stack_layer.pseudofunctor_shrink_homs.api
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.g.api
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.isoP.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice.api
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Limits Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor.CoGrothendieck
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack.SmoothAmbientConeQuotient

attribute [local instance] CategoryTheory.uliftCategory

namespace ConeQuotientSetup


section FiberBridge

set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{0}} (S : ConeQuotientSetup X)

local instance instLocalSmallBridge (T : LocallyDiscrete (Over X)ᵒᵖ) :
    LocallySmall.{0} (S.Q.obj T) :=
  S.Q_locallySmall T

/-- Extract the base morphism `T ⟶ X` from an object of `S.Z.X(T)`. -/
def fiberBase {T : Scheme.{0}} (a : S.Z.X.toSchPseudofunctor.obj ⟨op T⟩) : T ⟶ X :=
  SliceExtension.g (F := S.Q₀) a

/-- Extract the underlying object of `S.Q` from a strict-fibre object of
`S.Z.X` over `T`. -/
def fiberObj {T : Scheme.{0}} (a : S.Z.X.toSchPseudofunctor.obj ⟨op T⟩) :
    S.Q.obj ⟨op (Over.mk (S.fiberBase a))⟩ :=
  (ShrinkHoms.inverse.{0} (S.Q.obj ⟨op (Over.mk (S.fiberBase a))⟩)).obj
    ((SliceExtension.base_eq (F := S.Q₀) a).symm ▸ (a : (totalProj S.Q₀).Fiber T).1.fiber)

/-- Transparent abbreviation for the canonical inclusion `S.Q(T) ⥤ S.Z.X(T.left)`. -/
abbrev fibFunctor (T : Over X) : S.Q.obj ⟨op T⟩ ⥤ S.Z.X.toSchPseudofunctor.obj ⟨op T.left⟩ :=
  ShrinkHoms.functor.{0} (S.Q.obj ⟨op T⟩) ⋙ inclFibre (F := S.Q₀) T.left T.hom

lemma fiberBase_mk {T : Scheme.{0}} (g : T ⟶ X) (x : S.Q.obj ⟨op (Over.mk g)⟩) :
    S.fiberBase ((S.fibFunctor (Over.mk g)).obj x) = g :=
  SliceExtension.mk_g (F := S.Q₀) g ((ShrinkHoms.functor.{0} _).obj x)

lemma fiberObj_mk_heq {T : Scheme.{0}} (g : T ⟶ X) (x : S.Q.obj ⟨op (Over.mk g)⟩) :
    HEq (S.fiberObj ((S.fibFunctor (Over.mk g)).obj x)) x := by
  exact heq_of_eq (congrArg (ShrinkHoms.inverse.{0} (S.Q.obj ⟨op (Over.mk g)⟩)).obj
    (SliceExtension.mk_fiber_cast (F := S.Q₀) g ((ShrinkHoms.functor.{0} _).obj x)))

lemma toBase_fibFunctor_obj {T : Scheme.{0}} (g : T ⟶ X) (x : S.Q.obj ⟨op (Over.mk g)⟩) :
    (S.Z.toBase.app ⟨op T⟩).toFunctor.obj ((S.fibFunctor (Over.mk g)).obj x) =
      (show (schemeStack X).toSchPseudofunctor.obj ⟨op T⟩ from ⟨⟨g⟩⟩) :=
  StackOver.ofSlice_toBase_mk S.Q₀_isGroupoid S.Q₀_isStack g
    ((ShrinkHoms.functor.{0} _).obj x)

lemma fibFunctor_map_injective (T : Over X) {x y : S.Q.obj ⟨op T⟩} {u v : x ⟶ y}
    (h : (S.fibFunctor T).map u = (S.fibFunctor T).map v) : u = v := by
  apply (ShrinkHoms.functor.{0} (S.Q.obj ⟨op T⟩)).map_injective
  exact (inclFibre (F := S.Q₀) T.left T.hom).map_injective h

lemma fiber_mk_eta {T : Scheme.{0}} (a : S.Z.X.toSchPseudofunctor.obj ⟨op T⟩) :
    (S.fibFunctor (Over.mk (S.fiberBase a))).obj (S.fiberObj a) = a :=
  SliceExtension.mk_eta (F := S.Q₀) a

/-- Every object of `S.Z.X(T)` is equal to `(S.fibFunctor (Over.mk g)).obj x`. -/
lemma fiber_exists_eq {T : Scheme.{0}} (a : S.Z.X.toSchPseudofunctor.obj ⟨op T⟩) :
    ∃ (g : T ⟶ X) (x : S.Q.obj ⟨op (Over.mk g)⟩), a = (S.fibFunctor (Over.mk g)).obj x :=
  ⟨S.fiberBase a, S.fiberObj a, (S.fiber_mk_eta a).symm⟩

lemma fiberBase_eq_of_hom {T : Scheme.{0}} {a b : S.Z.X.toSchPseudofunctor.obj ⟨op T⟩}
    (φ : a ⟶ b) : S.fiberBase a = S.fiberBase b :=
  SliceExtension.g_eq_of_hom (F := S.Q₀) φ

/-- Pullback of an object in the image of `S.fibFunctor`. -/
lemma pull_obj_fibFunctor {T T' : Scheme.{0}} (f : T' ⟶ T) (g : T ⟶ X)
    (x : S.Q.obj ⟨op (Over.mk g)⟩) :
    (S.Z.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj ((S.fibFunctor (Over.mk g)).obj x) =
      (S.fibFunctor (Over.mk (f ≫ g))).obj
        ((S.Q.map (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g).op.toLoc).toFunctor.obj x) :=
  (pullObj_mk (F := S.Q₀) (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g)
    ((ShrinkHoms.functor.{0} _).obj x)).symm

lemma fiberBase_pull {T T' : Scheme.{0}} (f : T' ⟶ T)
    (a : S.Z.X.toSchPseudofunctor.obj ⟨op T⟩) :
    S.fiberBase ((S.Z.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj a) =
      f ≫ S.fiberBase a := by
  obtain ⟨g, x, rfl⟩ := S.fiber_exists_eq a
  rw [S.pull_obj_fibFunctor]
  exact S.fiberBase_mk _ _

lemma fiberObj_pull_heq {T T' : Scheme.{0}} (f : T' ⟶ T)
    (a : S.Z.X.toSchPseudofunctor.obj ⟨op T⟩) :
    HEq (S.fiberObj ((S.Z.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj a))
      ((S.Q.map (Over.homMk f rfl :
        Over.mk (f ≫ S.fiberBase a) ⟶ Over.mk (S.fiberBase a)).op.toLoc).toFunctor.obj
        (S.fiberObj a)) := by
  obtain ⟨g, x, rfl⟩ := S.fiber_exists_eq a
  rw [S.pull_obj_fibFunctor]
  exact S.fiberObj_mk_heq _ _

/-- Pullback of a morphism in the image of `S.fibFunctor`. -/
lemma pull_map_fibFunctor {T T' : Scheme.{0}} (f : T' ⟶ T) (g : T ⟶ X)
    {x₁ x₂ : S.Q.obj ⟨op (Over.mk g)⟩} (u : x₁ ⟶ x₂) :
    (S.Z.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map ((S.fibFunctor (Over.mk g)).map u) =
      eqToHom (S.pull_obj_fibFunctor f g x₁) ≫
      (S.fibFunctor (Over.mk (f ≫ g))).map
        ((S.Q.map (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g).op.toLoc).toFunctor.map u) ≫
      eqToHom (S.pull_obj_fibFunctor f g x₂).symm := by
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact (pull_map_inclFibre S.Q₀ f g ((ShrinkHoms.functor.{0} _).map u)).trans
    (congrArg (inclFibre (F := S.Q₀) T' (f ≫ g)).map
      (congrArg (ShrinkHoms.functor.{0} _).map
        (congrArg (S.Q.map (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g).op.toLoc).toFunctor.map
          (shrinkHoms_inverse_map_functor_map u))))

lemma mapId_fibFunctor {T : Scheme.{0}} (g : T ⟶ X) (x : S.Q.obj ⟨op (Over.mk g)⟩)
    (hdom : (S.fibFunctor (Over.mk g)).obj ((S.Q.map (𝟙 ⟨op (Over.mk g)⟩)).toFunctor.obj x) =
      (S.Z.X.toSchPseudofunctor.map (𝟙 ⟨op T⟩)).toFunctor.obj ((S.fibFunctor (Over.mk g)).obj x)) :
    eqToHom hdom ≫
      (S.Z.X.toSchPseudofunctor.mapId ⟨op T⟩).hom.toNatTrans.app ((S.fibFunctor (Over.mk g)).obj x) =
    (S.fibFunctor (Over.mk g)).map ((S.Q.mapId ⟨op (Over.mk g)⟩).hom.toNatTrans.app x) := by
  have h := pullIdApp_mk S.Q₀ g ((ShrinkHoms.functor.{0} _).obj x)
  rw [isoP_hom] at h
  exact h

private lemma pullComp_shrink {C E : Type*} [Category* C] [Category* E]
    {D D' : Type 1} [iD : Category.{0} D] [iD' : Category.{0} D']
    (I : C ⥤ D) {x y : C} (u : x ⟶ y) {U V : D} (t : U ⟶ V)
    (r : ∀ (p : I.obj x = U) (q : I.obj y = V),
      eqToHom p ≫ t = I.map u ≫ eqToHom q)
    (K : E ⥤ C) {a b : E} (v : a ⟶ b)
    (ha : x = K.obj a) (hb : y = K.obj b) (hu : HEq u (K.map v))
    (e : D = D') (ei : HEq iD iD') (J : E ⥤ D') (hJ : HEq J (K ⋙ I))
    {U' V' : D'} (t' : U' ⟶ V') (hU : HEq U U') (hV : HEq V V') (ht : HEq t t')
    (p : J.obj a = U') (q : J.obj b = V') :
    eqToHom p ≫ t' = J.map v ≫ eqToHom q := by
  subst D'
  cases eq_of_heq ei
  have eJ := eq_of_heq hJ
  have eU := eq_of_heq hU
  have eV := eq_of_heq hV
  subst J
  subst U'
  subst V'
  cases eq_of_heq ht
  subst x
  subst y
  cases eq_of_heq hu
  exact r p q

set_option backward.isDefEq.respectTransparency true in
lemma mapComp_fibFunctor {T₀ T₁ T₂ : Scheme.{0}} (f : T₁ ⟶ T₀) (g : T₂ ⟶ T₁)
    (g₀ : T₀ ⟶ X) (x : S.Q.obj ⟨op (Over.mk g₀)⟩)
    (hdom : (S.fibFunctor (Over.mk (g ≫ f ≫ g₀))).obj
        ((S.Q.map ((Over.homMk f rfl : Over.mk (f ≫ g₀) ⟶ Over.mk g₀).op.toLoc ≫
          (Over.homMk g rfl : Over.mk (g ≫ f ≫ g₀) ⟶ Over.mk (f ≫ g₀)).op.toLoc)).toFunctor.obj x) =
      (S.Z.X.toSchPseudofunctor.map (f.op.toLoc ≫ g.op.toLoc)).toFunctor.obj
        ((S.fibFunctor (Over.mk g₀)).obj x))
    (hcod : (S.fibFunctor (Over.mk (g ≫ f ≫ g₀))).obj
        ((S.Q.map (Over.homMk g rfl : Over.mk (g ≫ f ≫ g₀) ⟶ Over.mk (f ≫ g₀)).op.toLoc).toFunctor.obj
          ((S.Q.map (Over.homMk f rfl : Over.mk (f ≫ g₀) ⟶ Over.mk g₀).op.toLoc).toFunctor.obj x)) =
      (S.Z.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
        ((S.Z.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
          ((S.fibFunctor (Over.mk g₀)).obj x))) :
    eqToHom hdom ≫
      (S.Z.X.toSchPseudofunctor.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app
        ((S.fibFunctor (Over.mk g₀)).obj x) =
    (S.fibFunctor (Over.mk (g ≫ f ≫ g₀))).map
      (X := ((S.Q.map ((Over.homMk f rfl : Over.mk (f ≫ g₀) ⟶ Over.mk g₀).op.toLoc ≫
        (Over.homMk g rfl : Over.mk (g ≫ f ≫ g₀) ⟶ Over.mk (f ≫ g₀)).op.toLoc)).toFunctor.obj x))
      (Y := (S.Q.map (Over.homMk g rfl : Over.mk (g ≫ f ≫ g₀) ⟶ Over.mk (f ≫ g₀)).op.toLoc).toFunctor.obj
        ((S.Q.map (Over.homMk f rfl : Over.mk (f ≫ g₀) ⟶ Over.mk g₀).op.toLoc).toFunctor.obj x))
      ((S.Q.mapComp (Over.homMk f rfl : Over.mk (f ≫ g₀) ⟶ Over.mk g₀).op.toLoc
        (Over.homMk g rfl : Over.mk (g ≫ f ≫ g₀) ⟶ Over.mk (f ≫ g₀)).op.toLoc).hom.toNatTrans.app x) ≫
    eqToHom hcod := by
  have hraw := pullComp_hom_app_mk S.Q₀ S.Q₀_isGroupoid S.Q₀_isStack f g g₀
    ((ShrinkHoms.functor.{0} (S.Q.obj ⟨op (Over.mk g₀)⟩)).obj x)
  let f₁ := (Over.homMk f rfl : Over.mk (f ≫ g₀) ⟶ Over.mk g₀).op.toLoc
  let g₁ := (Over.homMk g rfl : Over.mk (g ≫ f ≫ g₀) ⟶ Over.mk (f ≫ g₀)).op.toLoc
  let x₀ := (ShrinkHoms.functor.{0} (S.Q.obj ⟨op (Over.mk g₀)⟩)).obj x
  have hstep := pullComp_shrink
    (D' := (S.Z.X.toSchPseudofunctor.obj ⟨op (Over.mk (g ≫ f ≫ g₀)).left⟩ : Type 1))
    (iD' := (S.Z.X.toSchPseudofunctor.obj ⟨op (Over.mk (g ≫ f ≫ g₀)).left⟩).str)
    (E := (S.Q.obj ⟨op (Over.mk (g ≫ f ≫ g₀))⟩ : Type 1))
    (inclFibre (F := S.Q₀) T₂ (g ≫ f ≫ g₀))
    ((S.Q₀.mapComp f₁ g₁).hom.toNatTrans.app x₀)
    (((StackOver.ofSlice S.Q₀ S.Q₀_isGroupoid S.Q₀_isStack).X.toSchPseudofunctor.mapComp
      f.op.toLoc g.op.toLoc).hom.toNatTrans.app ((inclFibre (F := S.Q₀) T₀ g₀).obj x₀))
  have hstep := hstep (by
    intro p q
    have h := hraw p q
    with_reducible_and_instances exact h)
  have hnext := hstep (ShrinkHoms.functor.{0} (S.Q.obj ⟨op (Over.mk (g ≫ f ≫ g₀))⟩))
    (a := (S.Q.map (f₁ ≫ g₁)).toFunctor.obj x)
    (b := (S.Q.map g₁).toFunctor.obj ((S.Q.map f₁).toFunctor.obj x))
    ((S.Q.mapComp f₁ g₁).hom.toNatTrans.app x) rfl rfl
    (heq_of_eq (shrinkHoms_mapComp_hom_app.{0} S.Q f₁ g₁ x))
  have he := hnext rfl (by rfl)
  have hj := @he (S.fibFunctor (Over.mk (g ≫ f ≫ g₀))) (by unfold fibFunctor; rfl)
  have hj' := hj
    ((S.Z.X.toSchPseudofunctor.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app
      ((S.fibFunctor (Over.mk g₀)).obj x))
  have ho := hj' (by dsimp only [fibFunctor, Z, Over.mk_left, Over.mk_hom, Functor.comp_obj]; rfl)
    (by dsimp only [fibFunctor, Z, Over.mk_left, Over.mk_hom, Functor.comp_obj]; rfl)
    (by dsimp only [fibFunctor, Z, Over.mk_left, Over.mk_hom, Functor.comp_obj]; rfl)
  have hout := ho hdom hcod
  with_reducible_and_instances exact hout

/-- Lifting the object action of `S.scaleQ` to `S.Z.X(T)`. -/
def scaleFiberObj {T : Scheme.{0}} (r : Γ(T, ⊤))
    (a : S.Z.X.toSchPseudofunctor.obj ⟨op T⟩) :
    S.Z.X.toSchPseudofunctor.obj ⟨op T⟩ :=
  (S.fibFunctor (Over.mk (S.fiberBase a))).obj
    ((S.scaleQ (Over.mk (S.fiberBase a)) r).obj (S.fiberObj a))

lemma scaleFiberObj_mk {T : Scheme.{0}} (g : T ⟶ X) (r : Γ(T, ⊤))
    (x : S.Q.obj ⟨op (Over.mk g)⟩) :
    S.scaleFiberObj r ((S.fibFunctor (Over.mk g)).obj x) =
      (S.fibFunctor (Over.mk g)).obj ((S.scaleQ (Over.mk g) r).obj x) := by
  have h := S.fiberObj_mk_heq g x
  exact congrArg (fun y => (S.fibFunctor (Over.mk g)).obj ((S.scaleQ (Over.mk g) r).obj y))
    (eq_of_heq h)

/-- Extract the underlying morphism in `S.Q` from a vertical morphism in `S.Z.X(T)`. -/
def fiberHom {T : Scheme.{0}} {g : T ⟶ X}
    {x y : S.Q.obj ⟨op (Over.mk g)⟩}
    (φ : (S.fibFunctor (Over.mk g)).obj x ⟶ (S.fibFunctor (Over.mk g)).obj y) : x ⟶ y :=
  (ShrinkHoms.inverse.{0} (S.Q.obj ⟨op (Over.mk g)⟩)).map
    ((inclFibre (F := S.Q₀) T g).preimage φ)

lemma fibFunctor_map_fiberHom {T : Scheme.{0}} {g : T ⟶ X}
    {x y : S.Q.obj ⟨op (Over.mk g)⟩}
    (φ : (S.fibFunctor (Over.mk g)).obj x ⟶ (S.fibFunctor (Over.mk g)).obj y) :
    (S.fibFunctor (Over.mk g)).map (S.fiberHom φ) = φ := by
  dsimp only [fibFunctor, fiberHom, Functor.comp_map]
  have h : (ShrinkHoms.functor.{0} (S.Q.obj ⟨op (Over.mk g)⟩)).map
      ((ShrinkHoms.inverse.{0} (S.Q.obj ⟨op (Over.mk g)⟩)).map
        ((inclFibre (F := S.Q₀) T g).preimage φ)) =
      (inclFibre (F := S.Q₀) T g).preimage φ := by
    apply (ShrinkHoms.inverse.{0} (S.Q.obj ⟨op (Over.mk g)⟩)).map_injective
    exact shrinkHoms_inverse_map_functor_map _
  exact (congrArg (inclFibre (F := S.Q₀) T g).map h).trans
    ((inclFibre (F := S.Q₀) T g).map_preimage φ)

private lemma fiberHom_fibFunctor_map {T : Scheme.{0}} {g : T ⟶ X}
    {x y : S.Q.obj ⟨op (Over.mk g)⟩} (u : x ⟶ y) :
    S.fiberHom ((S.fibFunctor (Over.mk g)).map u) = u := by
  apply S.fibFunctor_map_injective (Over.mk g)
  exact S.fibFunctor_map_fiberHom _

private def scaleFiberMapAux {T : Scheme.{0}} (r : Γ(T, ⊤))
    {g₁ g₂ : T ⟶ X} (hg : g₁ = g₂)
    {x₁ : S.Q.obj ⟨op (Over.mk g₁)⟩} {x₂ : S.Q.obj ⟨op (Over.mk g₂)⟩}
    (φ : (S.fibFunctor (Over.mk g₁)).obj x₁ ⟶ (S.fibFunctor (Over.mk g₂)).obj x₂) :
    (S.fibFunctor (Over.mk g₁)).obj ((S.scaleQ (Over.mk g₁) r).obj x₁) ⟶
      (S.fibFunctor (Over.mk g₂)).obj ((S.scaleQ (Over.mk g₂) r).obj x₂) := by
  subst hg
  exact (S.fibFunctor (Over.mk g₁)).map ((S.scaleQ (Over.mk g₁) r).map (S.fiberHom φ))

/-- Action of `scaleQ` on morphisms of `S.Z.X(T)`. -/
def scaleFiberMap {T : Scheme.{0}} (r : Γ(T, ⊤))
    {a b : S.Z.X.toSchPseudofunctor.obj ⟨op T⟩} (φ : a ⟶ b) :
    S.scaleFiberObj r a ⟶ S.scaleFiberObj r b :=
  S.scaleFiberMapAux r (S.fiberBase_eq_of_hom φ)
    (eqToHom (S.fiber_mk_eta a) ≫ φ ≫ eqToHom (S.fiber_mk_eta b).symm)

lemma scaleFiberMap_mk {T : Scheme.{0}} (g : T ⟶ X) (r : Γ(T, ⊤))
    {x y : S.Q.obj ⟨op (Over.mk g)⟩} (u : x ⟶ y) :
    S.scaleFiberMap r ((S.fibFunctor (Over.mk g)).map u) =
      eqToHom (S.scaleFiberObj_mk g r x) ≫
      (S.fibFunctor (Over.mk g)).map ((S.scaleQ (Over.mk g) r).map u) ≫
      eqToHom (S.scaleFiberObj_mk g r y).symm := by
  change S.scaleFiberMapAux r (rfl : g = g)
      (eqToHom rfl ≫ (S.fibFunctor (Over.mk g)).map u ≫ eqToHom rfl) =
    eqToHom (rfl : (S.fibFunctor (Over.mk g)).obj ((S.scaleQ (Over.mk g) r).obj x) = _) ≫
      (S.fibFunctor (Over.mk g)).map ((S.scaleQ (Over.mk g) r).map u) ≫
      eqToHom (rfl : (S.fibFunctor (Over.mk g)).obj ((S.scaleQ (Over.mk g) r).obj y) = _)
  simp only [scaleFiberMapAux, eqToHom_refl, Category.id_comp, Category.comp_id,
    S.fiberHom_fibFunctor_map]

lemma scaleFiberMap_id {T : Scheme.{0}} (r : Γ(T, ⊤))
    (a : S.Z.X.toSchPseudofunctor.obj ⟨op T⟩) :
    S.scaleFiberMap r (𝟙 a) = 𝟙 (S.scaleFiberObj r a) := by
  obtain ⟨g, x, rfl⟩ := S.fiber_exists_eq a
  have h1 : (𝟙 ((S.fibFunctor (Over.mk g)).obj x) :
        (S.fibFunctor (Over.mk g)).obj x ⟶ (S.fibFunctor (Over.mk g)).obj x) =
      (S.fibFunctor (Over.mk g)).map (𝟙 x) :=
    ((S.fibFunctor (Over.mk g)).map_id x).symm
  rw [h1, S.scaleFiberMap_mk, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    Category.id_comp, eqToHom_trans, eqToHom_refl]

lemma scaleFiberMap_comp {T : Scheme.{0}} (r : Γ(T, ⊤))
    {a b c : S.Z.X.toSchPseudofunctor.obj ⟨op T⟩} (φ : a ⟶ b) (ψ : b ⟶ c) :
    S.scaleFiberMap r (φ ≫ ψ) = S.scaleFiberMap r φ ≫ S.scaleFiberMap r ψ := by
  obtain ⟨g₁, x₁, rfl⟩ := S.fiber_exists_eq a
  obtain ⟨g₂, x₂, rfl⟩ := S.fiber_exists_eq b
  obtain ⟨g₃, x₃, rfl⟩ := S.fiber_exists_eq c
  have hg1 : g₁ = g₂ := S.fiberBase_eq_of_hom φ
  have hg2 : g₂ = g₃ := S.fiberBase_eq_of_hom ψ
  subst hg1; subst hg2
  let u := S.fiberHom φ
  let v := S.fiberHom ψ
  have hφ : φ = (S.fibFunctor (Over.mk g₁)).map u := (S.fibFunctor_map_fiberHom φ).symm
  have hψ : ψ = (S.fibFunctor (Over.mk g₁)).map v := (S.fibFunctor_map_fiberHom ψ).symm
  rw [hφ, hψ, ← CategoryTheory.Functor.map_comp, S.scaleFiberMap_mk, S.scaleFiberMap_mk,
    S.scaleFiberMap_mk, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
  simp only [Category.assoc, eqToHom_refl, Category.id_comp]

end FiberBridge

end ConeQuotientSetup

end HodgeAtoms.Stack.SmoothAmbientConeQuotient
