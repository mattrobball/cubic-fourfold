module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import TauCeti.CategoryTheory.FiberedCategory.HomLift
public import TauCeti.CategoryTheory.Grothendieck.SingleObj
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.pullMap_fac
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_group_presheaf_action
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.groupSchemeActionProduct
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_comparison_pullback_public.cat_strongTrans_nat_comp_ext
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_morphism_public.sliceExtensionActionGroupPoint
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism.point_lift_comp
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_comparison_pullback_public.cat_strongTrans_nat_id_ext
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.hom_ext
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.pullIdApp_hom_val
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.pullCompComponent.api
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.cart_comp_isStronglyCartesian
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.comp_val
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice.api

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- On the category of points of a group object, the point itself labels an
endomorphism of the identity-labelled section pulled back from the base. -/
private def coherentActionPointLabel {C : Type*} [Category* C] [CartesianMonoidalCategory C]
    (G : Grp C) :
    (Over.forget G.X).op ⋙ (yonedaGrp.obj G).singleObjSection.toFunctor ⟶
      (Over.forget G.X).op ⋙ (yonedaGrp.obj G).singleObjSection.toFunctor := by
  let P := yonedaGrp.obj G
  let I := (Over.forget G.X).op ⋙ P.singleObjSection.toFunctor
  let t (x : (Over G.X)ᵒᵖ) : P.obj (op x.unop.left) := x.unop.hom
  let label (x : (Over G.X)ᵒᵖ) : I.obj x ⟶ I.obj x := ⟨𝟙 (op x.unop.left), t x⟩
  refine { app := label, naturality := ?_ }
  intro x y f
  have h : P.singleObjFiber (I.map f ≫ label y) =
      P.singleObjFiber (label x ≫ I.map f) := by
    rw [Functor.singleObjFiber_comp, Functor.singleObjFiber_comp]
    have hi : P.singleObjFiber (I.map f) = 1 :=
      (P.singleObjFiber_def (I.map f)).trans (P.singleObjSection_map f.unop.left.op)
    rw [hi, map_one, mul_one, one_mul, Functor.singleObjFiber_def, Functor.singleObjFiber_def]
    exact (Over.w f.unop).symm
  refine Grothendieck.ext _ _ ?_ ?_
  · exact (Category.comp_id f.unop.left.op).trans (Category.id_comp f.unop.left.op).symm
  · rw [Functor.singleObjFiber_def, Functor.singleObjFiber_def] at h
    exact (Category.id_comp (I.map f ≫ label y).fiber).trans h

universe v w

/-- Act by the tautological point on the total category over the slice C/G,
then retain the base in C and the resulting fibre data. -/
private def coherentActionPointFunctor {C : Type*} [Category* C] [CartesianMonoidalCategory C]
    (G : Grp C) (B : LocallyDiscrete
      (Grothendieck (yonedaGrp.obj G ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ Cat.{v, w}) :
    (((Over.forget G.X).op ⋙ (yonedaGrp.obj G).singleObjSection.toFunctor).toPseudofunctor.comp
      B).CoGrothendieck ⥤
      ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B).CoGrothendieck := by
  let J := (yonedaGrp.obj G).singleObjSection.toFunctor
  let I := (Over.forget G.X).op ⋙ J
  let K := I.toPseudofunctor.comp B
  let F := J.toPseudofunctor.comp B
  -- For an arrow over G, naturality says pull ≫ bx = by ≫ pull. The strong
  -- transformation uses B.mapComp for these two factorizations.
  let T : K.CoGrothendieck ⥤ K.CoGrothendieck :=
    Pseudofunctor.CoGrothendieck.map (B.mapNatTrans (coherentActionPointLabel G))
  let obj (a : K.CoGrothendieck) : F.CoGrothendieck := ⟨a.base.left, a.fiber⟩
  let drop {a b : K.CoGrothendieck} (f : a ⟶ b) : obj a ⟶ obj b :=
    ⟨f.base.left, f.fiber⟩
  refine
    { obj := fun a => obj (T.obj a)
      map := fun f => drop (T.map f)
      map_id := ?_
      map_comp := ?_ }
  · intro a
    exact congrArg (@drop (T.obj a) (T.obj a)) (T.map_id a)
  · intro a b c f g
    exact congrArg (@drop (T.obj a) (T.obj c)) (T.map_comp f g)

/-- If the bases carry points of U compatible with two arrows, lifting those
arrows to the slice over U commutes with composition under every functor
from the resulting total category. -/
private theorem map_comp_pointLift {C : Type*} {D : Type*} {E : Type*}
    [Category* C] [Category* D] [Category* E]
    (J : Cᵒᵖ ⥤ D) (B : LocallyDiscrete D ⥤ᵖ Cat.{v, w}) (U : C)
    (R : (((Over.forget U).op ⋙ J).toPseudofunctor.comp B).CoGrothendieck ⥤ E)
    {x y z : (J.toPseudofunctor.comp B).CoGrothendieck} (φ : x ⟶ y) (ψ : y ⟶ z)
    (a : x.base ⟶ U) (b : y.base ⟶ U) (c : z.base ⟶ U)
    (hφ : φ.base ≫ b = a) (hψ : ψ.base ≫ c = b) :
    let K := ((Over.forget U).op ⋙ J).toPseudofunctor.comp B
    let x' : K.CoGrothendieck := ⟨Over.mk a, x.fiber⟩
    let y' : K.CoGrothendieck := ⟨Over.mk b, y.fiber⟩
    let z' : K.CoGrothendieck := ⟨Over.mk c, z.fiber⟩
    R.map (⟨Over.homMk (φ.base ≫ ψ.base)
        (show (φ.base ≫ ψ.base) ≫ c = a by rw [Category.assoc, hψ, hφ]),
        (φ ≫ ψ).fiber⟩ : x' ⟶ z') =
      R.map (⟨Over.homMk φ.base hφ, φ.fiber⟩ : x' ⟶ y') ≫
      R.map (⟨Over.homMk ψ.base hψ, ψ.fiber⟩ : y' ⟶ z') := by
  intro K x' y' z'
  exact R.map_comp (⟨Over.homMk φ.base hφ, φ.fiber⟩ : x' ⟶ y')
    (⟨Over.homMk ψ.base hψ, ψ.fiber⟩ : y' ⟶ z')

/-- Lift a diagram of total objects with compatible U-points to the slice
over U, and evaluate it by any functor R out of the resulting total category. -/
private def mapCoherentPointLift {C : Type*} {D : Type*} {E : Type*} {W : Type*}
    [Category* C] [Category* D] [Category* E] [Category* W]
    (J : Cᵒᵖ ⥤ D) (B : LocallyDiscrete D ⥤ᵖ Cat.{v, w}) (U : C)
    (R : (((Over.forget U).op ⋙ J).toPseudofunctor.comp B).CoGrothendieck ⥤ E)
    (Q : W ⥤ (J.toPseudofunctor.comp B).CoGrothendieck)
    (t : ∀ x, (Q.obj x).base ⟶ U)
    (ht : ∀ {x y : W} (φ : x ⟶ y), (Q.map φ).base ≫ t y = t x) : W ⥤ E := by
  let K := ((Over.forget U).op ⋙ J).toPseudofunctor.comp B
  let point (x : W) : K.CoGrothendieck := ⟨Over.mk (t x), (Q.obj x).fiber⟩
  let lift (x y : W) (f : Q.obj x ⟶ Q.obj y) (h : f.base ≫ t y = t x) : point x ⟶ point y :=
    ⟨Over.homMk f.base h, f.fiber⟩
  refine
    { obj := fun x => R.obj (point x)
      map := fun {x y} φ => R.map (lift x y (Q.map φ) (ht φ))
      map_id := ?_
      map_comp := ?_ }
  · intro x
    have hid (f : Q.obj x ⟶ Q.obj x) (h : f.base ≫ t x = t x) (e : f = 𝟙 _) :
        R.map (lift x x f h) = 𝟙 (R.obj (point x)) := by
      subst f
      exact R.map_id (point x)
    exact hid _ (ht (𝟙 x)) (Q.map_id x)
  · intro x y z φ ψ
    have hcomp (f : Q.obj x ⟶ Q.obj z) (h : f.base ≫ t z = t x)
        (e : f = Q.map φ ≫ Q.map ψ) :
        R.map (lift x z f h) =
          R.map (lift x y (Q.map φ) (ht φ)) ≫ R.map (lift y z (Q.map ψ) (ht ψ)) := by
      subst f
      exact map_comp_pointLift J B U R (Q.map φ) (Q.map ψ) (t x) (t y) (t z) (ht φ) (ht ψ)
    exact hcomp _ (ht (φ ≫ ψ)) (Q.map_comp φ ψ)

/-- The fibrewise action functor of a coherent action, over a test scheme `V`:
an object `(t, x)` of the action product over `V` is sent to `t · x`, where `t`
is regarded as a section of `G` over the base of `x` and `t · x` is the value at
`x` of the functor of the coherent action at the arrow `(id, t)`. -/
def coherentActionSliceApp {S : Scheme.{u}} {G : Grp (Over S)}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hS : F.IsStack (Scheme.fppfTopology.over S))
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (V : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    (groupSchemeActionProduct G.X (StackOver.ofSlice F hG hS)).X.toSchPseudofunctor.obj V ⥤
      (StackOver.ofSlice F hG hS).X.toSchPseudofunctor.obj V := by
  obtain ⟨B, rfl⟩ := A
  let J := (yonedaGrp.obj G).singleObjSection.toFunctor
  let F₀ := J.toPseudofunctor.comp B
  let p := HodgeAtoms.Nodes.def.stack_layer.slice_extension.totalProj F₀
  let X := StackOver.ofSlice F₀ hG hS
  let D := (groupSchemeActionProduct G.X X).X.toSchPseudofunctor.obj V
  let Q : D ⥤ F₀.CoGrothendieck :=
    ((groupSchemeActionProjectionPseudofunctor G.X X).app V).toFunctor ⋙
      Functor.Fiber.fiberInclusion (p := p) (S := V.as.unop)
  let T := mapCoherentPointLift J B G.X (coherentActionPointFunctor G B) Q
    (fun x => sliceExtensionActionGroupPoint hG hS V.as.unop x)
    (fun {_ _} φ => sliceExtensionActionGroupPoint_comp hG hS V.as.unop φ)
  refine Functor.Fiber.inducedFunctor (p := p) (S := V.as.unop) (F := T) ?_
  refine CategoryTheory.Functor.ext (F := T ⋙ p)
    (G := (CategoryTheory.Functor.const D).obj V.as.unop) (fun x : D => x.snd.2) ?_
  intro x y φ
  have := φ.snd.2
  exact CategoryTheory.IsHomLift.fac' p (𝟙 V.as.unop) φ.snd.1

/-- A transformation respecting the points lifts naturally to the slice diagram.
Its components retain the fibre arrows of the given transformation. -/
private def mapCoherentPointLiftNat {C : Type*} {D : Type*} {E : Type*} {W : Type*}
    [Category* C] [Category* D] [Category* E] [Category* W]
    (J : Cᵒᵖ ⥤ D) (B : LocallyDiscrete D ⥤ᵖ Cat.{v, w}) (U : C)
    (R : (((Over.forget U).op ⋙ J).toPseudofunctor.comp B).CoGrothendieck ⥤ E)
    (Q' Q : W ⥤ (J.toPseudofunctor.comp B).CoGrothendieck)
    (t' : ∀ x, (Q'.obj x).base ⟶ U)
    (ht' : ∀ {x y : W} (φ : x ⟶ y), (Q'.map φ).base ≫ t' y = t' x)
    (t : ∀ x, (Q.obj x).base ⟶ U)
    (ht : ∀ {x y : W} (φ : x ⟶ y), (Q.map φ).base ≫ t y = t x)
    (tau : Q' ⟶ Q) (he : ∀ x, (tau.app x).base ≫ t x = t' x) :
    mapCoherentPointLift J B U R Q' t' ht' ⟶ mapCoherentPointLift J B U R Q t ht := by
  let K := ((Over.forget U).op ⋙ J).toPseudofunctor.comp B
  let point' (x : W) : K.CoGrothendieck := ⟨Over.mk (t' x), (Q'.obj x).fiber⟩
  let point (x : W) : K.CoGrothendieck := ⟨Over.mk (t x), (Q.obj x).fiber⟩
  let lift (x y : W) (f : Q'.obj x ⟶ Q.obj y) (h : f.base ≫ t y = t' x) : point' x ⟶ point y :=
    ⟨Over.homMk f.base h, f.fiber⟩
  refine { app := fun x => R.map (lift x x (tau.app x) (he x)), naturality := ?_ }
  intro x y φ
  have hcongr (f g : Q'.obj x ⟶ Q.obj y) (hf : f.base ≫ t y = t' x)
      (hg : g.base ≫ t y = t' x) (e : f = g) :
      R.map (lift x y f hf) = R.map (lift x y g hg) := by
    subst f
    exact Eq.refl _
  have h₁ := map_comp_pointLift J B U R (Q'.map φ) (tau.app y)
    (t' x) (t' y) (t y) (ht' φ) (he y)
  have h₂ := map_comp_pointLift J B U R (tau.app x) (Q.map φ)
    (t' x) (t x) (t y) (he x) (ht φ)
  have hf : ((Q'.map φ).base ≫ (tau.app y).base) ≫ t y = t' x := by
    rw [Category.assoc, he y, ht' φ]
  have hg : ((tau.app x).base ≫ (Q.map φ).base) ≫ t y = t' x := by
    rw [Category.assoc, ht φ, he x]
  exact h₁.symm.trans ((hcongr _ _ hf hg (tau.naturality φ)).trans h₂)

open HodgeAtoms.Nodes.def.stack_layer.slice_extension

-- The canonical lift at a strict fibre representative, with the codomain
-- identified by mk_eta as in SliceExtension.pullMap_fac.
set_option quotPrecheck false in
local notation "sliceCart[" F ", " h ", " a "]" =>
  (let f : Over.mk (h ≫ SliceExtension.g a) ⟶ Over.mk (SliceExtension.g a) := Over.homMk h rfl
   let x : (F).obj ⟨op (Over.mk (SliceExtension.g a))⟩ :=
     (SliceExtension.base_eq a).symm ▸ (a).1.fiber
   let d := Pseudofunctor.CoGrothendieck.domainCartesianLift x f
   (Eq.mp (congrArg (fun b => d ⟶ Subtype.val b) (SliceExtension.mk_eta a))
     (Pseudofunctor.CoGrothendieck.cartesianLift x f) : d ⟶ Subtype.val a))

/-- A natural transformation of total diagrams over h factors naturally through
restriction along h. In a groupoid fibre the resulting comparison is invertible. -/
def coherentSlicePullComparison {C : Type*} [Category* C] {S : C}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{v, w}} {V V' : C} {W : Type*} [Category* W]
    (h : V' ⟶ V) [IsGroupoid ((totalProj F).Fiber V')]
    (R' : W ⥤ (totalProj F).Fiber V') (R : W ⥤ (totalProj F).Fiber V)
    (tau : R' ⋙ Functor.Fiber.fiberInclusion ⟶ R ⋙ Functor.Fiber.fiberInclusion)
    (htau : ∀ x, (totalProj F).IsHomLift h (tau.app x)) :
    R' ≅ R ⋙ SliceExtension.pull h := by
  let c (x : W) : ((SliceExtension.pull h).obj (R.obj x)).1 ⟶ (R.obj x).1 :=
    sliceCart[F, h, R.obj x]
  let hc (x : W) : (totalProj F).IsStronglyCartesian h (c x) :=
    SliceExtension.cart_isStronglyCartesian h (R.obj x)
  let vert (x : W) : R'.obj x ⟶ (SliceExtension.pull h).obj (R.obj x) :=
    @HasFibers.inducedMap C F.CoGrothendieck _ _ (totalProj F)
      (HasFibers.canonical (totalProj F)) V' V (R.obj x).1 (R'.obj x)
      ((SliceExtension.pull h).obj (R.obj x)) h (c x)
      (Functor.IsStronglyCartesian.isCartesian_of_isStronglyCartesian (totalProj F) h (c x))
      (tau.app x) (htau x)
  have fac (x : W) : (vert x).1 ≫ c x = tau.app x :=
    @HasFibers.inducedMap_comp C F.CoGrothendieck _ _ (totalProj F)
      (HasFibers.canonical (totalProj F)) V' V (R.obj x).1 (R'.obj x)
      ((SliceExtension.pull h).obj (R.obj x)) h (c x)
      (Functor.IsStronglyCartesian.isCartesian_of_isStronglyCartesian (totalProj F) h (c x))
      (tau.app x) (htau x)
  refine NatIso.ofComponents (fun x => asIso (vert x)) ?_
  intro x y φ
  have hp : ((SliceExtension.pull h).map (R.map φ)).1 ≫ c y = c x ≫ (R.map φ).1 :=
    SliceExtension.pullMap_fac h (R.map φ)
  apply SliceExtension.ext_of_cart h (c y)
  change ((R'.map φ).1 ≫ (vert y).1) ≫ c y =
    ((vert x).1 ≫ ((SliceExtension.pull h).map (R.map φ)).1) ≫ c y
  rw [Category.assoc, fac y, Category.assoc, hp, ← Category.assoc _ (c x), fac x]
  exact tau.naturality φ

set_option linter.style.haveILetI false in
/-- The slice comparison followed by the chosen Cartesian arrow is the given
lift. -/
theorem coherentSlicePullComparison_fac {C : Type*} [Category* C] {S : C}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{v, w}} {V V' : C} {W : Type*} [Category* W]
    (h : V' ⟶ V) [IsGroupoid ((totalProj F).Fiber V')]
    (R' : W ⥤ (totalProj F).Fiber V') (R : W ⥤ (totalProj F).Fiber V)
    (tau : R' ⋙ Functor.Fiber.fiberInclusion ⟶ R ⋙ Functor.Fiber.fiberInclusion)
    (htau : ∀ x, (totalProj F).IsHomLift h (tau.app x)) (x : W) :
    ((coherentSlicePullComparison h R' R tau htau).hom.app x).1 ≫ sliceCart[F, h, R.obj x] =
      tau.app x := by
  haveI : (totalProj F).IsStronglyCartesian h (sliceCart[F, h, R.obj x]) :=
    SliceExtension.cart_isStronglyCartesian h (R.obj x)
  exact @HasFibers.inducedMap_comp C F.CoGrothendieck _ _ (totalProj F)
    (HasFibers.canonical (totalProj F)) V' V (R.obj x).1 (R'.obj x)
    ((SliceExtension.pull h).obj (R.obj x)) h (sliceCart[F, h, R.obj x])
    (Functor.IsStronglyCartesian.isCartesian_of_isStronglyCartesian (totalProj F) h
      (sliceCart[F, h, R.obj x]))
    (tau.app x) (htau x)

/-- The second projection of the action product after restriction maps to
the original second projection in the total category by the chosen lifts. -/
private def coherentActionProjectionLift {S : Scheme.{u}} (G : Over S)
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hS : F.IsStack (Scheme.fppfTopology.over S))
    {V V' : LocallyDiscrete Scheme.{u}ᵒᵖ} (u : V ⟶ V') :
    let X := StackOver.ofSlice F hG hS
    let P := (groupSchemeActionProduct G X).X.toSchPseudofunctor
    let Q (Z : LocallyDiscrete Scheme.{u}ᵒᵖ) : P.obj Z ⥤ F.CoGrothendieck :=
      ((groupSchemeActionProjectionPseudofunctor G X).app Z).toFunctor ⋙
        Functor.Fiber.fiberInclusion (p := totalProj F) (S := Z.as.unop)
    { tau : (P.map u).toFunctor ⋙ Q V' ⟶ Q V //
      ∀ x, (totalProj F).IsHomLift u.as.unop (tau.app x) } := by
  intro X P Q
  let h := u.as.unop
  let tau : (P.map u).toFunctor ⋙ Q V' ⟶ Q V :=
    { app := fun x => sliceCart[F, h, x.snd]
      naturality := fun {_ _} φ => SliceExtension.pullMap_fac h φ.snd }
  refine ⟨tau, fun x => ?_⟩
  let hc : (totalProj F).IsStronglyCartesian h (tau.app x) :=
    SliceExtension.cart_isStronglyCartesian h x.snd
  infer_instance

/-- Any arrow from the restricted object to its original over the given
base map pulls the corresponding point back to the restricted point. -/
private theorem groupPoint_comp_of_lift {S : Scheme.{u}} {G : Grp (Over S)}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hS : F.IsStack (Scheme.fppfTopology.over S))
    {V V' : LocallyDiscrete Scheme.{u}ᵒᵖ} (u : V ⟶ V')
    (x : (groupSchemeActionProduct G.X (StackOver.ofSlice F hG hS)).X.toSchPseudofunctor.obj V)
    (φ : ((SliceExtension.pull u.as.unop).obj x.snd).1 ⟶ x.snd.1)
    (hφ : (totalProj F).IsHomLift u.as.unop φ) :
    (yonedaGrp.obj G).map φ.base.op (sliceExtensionActionGroupPoint hG hS V.as.unop x) =
      sliceExtensionActionGroupPoint hG hS V'.as.unop
        (((groupSchemeActionProduct G.X (StackOver.ofSlice F hG hS)).X.toSchPseudofunctor.map
          u).toFunctor.obj x) := by
  refine Eq.trans ?_ (sliceExtensionActionGroupPoint_pull hG hS u.as.unop x)
  apply Over.OverMorphism.ext
  have e : (totalProj F).map φ = u.as.unop ≫ eqToHom x.snd.2.symm :=
    (CategoryTheory.IsHomLift.fac' (totalProj F) u.as.unop φ).trans (Category.id_comp _)
  let t : x.snd.1.base ⟶ G.X := sliceExtensionActionGroupPoint hG hS V.as.unop x
  exact congrArg (fun k => k ≫ t.left) e

/-- Naturality isomorphism for `coherentActionSliceApp`: for `h : V' ⟶ V`, the
composite of the two composition isomorphisms of the coherent action for the two
factorizations of the arrow `(h, h^*t)`. -/
def coherentActionSliceNatIso {S : Scheme.{u}} {G : Grp (Over S)}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hS : F.IsStack (Scheme.fppfTopology.over S))
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    {V V' : LocallyDiscrete Scheme.{u}ᵒᵖ} (u : V ⟶ V') :
    ((groupSchemeActionProduct G.X (StackOver.ofSlice F hG hS)).X.toSchPseudofunctor.map
        u).toFunctor ⋙ coherentActionSliceApp hG hS A V' ≅
      coherentActionSliceApp hG hS A V ⋙
        ((StackOver.ofSlice F hG hS).X.toSchPseudofunctor.map u).toFunctor := by
  obtain ⟨B, rfl⟩ := A
  let J := (yonedaGrp.obj G).singleObjSection.toFunctor
  let F₀ := J.toPseudofunctor.comp B
  let p := totalProj F₀
  let X := StackOver.ofSlice F₀ hG hS
  let P := (groupSchemeActionProduct G.X X).X.toSchPseudofunctor
  let L := (P.map u).toFunctor
  let h := u.as.unop
  let Q (Z : LocallyDiscrete Scheme.{u}ᵒᵖ) : P.obj Z ⥤ F₀.CoGrothendieck :=
    ((groupSchemeActionProjectionPseudofunctor G.X X).app Z).toFunctor ⋙
      Functor.Fiber.fiberInclusion (p := p) (S := Z.as.unop)
  let Q' := L ⋙ Q V'
  let lifted := coherentActionProjectionLift G.X hG hS u
  let tau : Q' ⟶ Q V := lifted.val
  let t (x : P.obj V) : ((Q V).obj x).base ⟶ G.X :=
    sliceExtensionActionGroupPoint hG hS V.as.unop x
  let t' (x : P.obj V) : (Q'.obj x).base ⟶ G.X :=
    sliceExtensionActionGroupPoint hG hS V'.as.unop (L.obj x)
  have he (x : P.obj V) : (tau.app x).base ≫ t x = t' x :=
    groupPoint_comp_of_lift (G := G) hG hS u x (tau.app x) (lifted.property x)
  -- The Cartesian arrow has identity fibre. Its image under the total
  -- action therefore compares exactly the two factorizations of (h,h^*t).
  let mapped := mapCoherentPointLiftNat J B G.X (coherentActionPointFunctor G B) Q' (Q V)
    t' (fun {_ _} φ => sliceExtensionActionGroupPoint_comp hG hS V'.as.unop (L.map φ))
    t (fun {_ _} φ => sliceExtensionActionGroupPoint_comp hG hS V.as.unop φ) tau he
  let A₀ : CoherentGroupPresheafAction (yonedaGrp.obj G) F₀ := ⟨B, Eq.refl _⟩
  let R' := L ⋙ coherentActionSliceApp hG hS A₀ V'
  let R := coherentActionSliceApp hG hS A₀ V
  let _ : IsGroupoid (p.Fiber V'.as.unop) := X.X.isGroupoid V'.as.unop
  refine coherentSlicePullComparison (F := F₀) h R' R mapped ?_
  intro x
  have htau : p.IsHomLift h (tau.app x) := lifted.property x
  have hd := CategoryTheory.IsHomLift.domain_eq p h (tau.app x)
  have hc := CategoryTheory.IsHomLift.codomain_eq p h (tau.app x)
  have e := CategoryTheory.IsHomLift.fac' p h (tau.app x)
  exact CategoryTheory.IsHomLift.of_fac' p h (mapped.app x) hd hc e

/-- The composition comparison of the slice extension at a fibre object is
the hom component of the composition comparison of the slice pullbacks. -/
private theorem sliceExtension_mapComp_hom_app_coherent {C : Type*} [Category* C] {S : C}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}} {V₀ V₁ V₂ : LocallyDiscrete Cᵒᵖ}
    (f : V₀ ⟶ V₁) (g : V₁ ⟶ V₂) (a : (totalProj F).Fiber V₀.as.unop) :
    ((sliceExtension F).mapComp f g).hom.toNatTrans.app a =
      (SliceExtension.pullCompComponent f.as.unop g.as.unop a).hom := by
  simp only [sliceExtension, LocallyDiscrete.mkPseudofunctor_mapComp, Cat.Hom.isoMk_hom,
    NatTrans.toCatHom₂_toNatTrans, SliceExtension.pullComp_hom_app]
  rfl

/-- The unit comparison of the slice extension of a slice stack at a fibre
object is the hom component of the unit comparison of the slice pullback. -/
private theorem sliceExtension_mapId_hom_app_ofSlice {S : Scheme.{u}}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hS : F.IsStack (Scheme.fppfTopology.over S)) (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (a : (totalProj F).Fiber V.as.unop) :
    (((StackOver.ofSlice F hG hS).X.toSchPseudofunctor.mapId V).hom.toNatTrans.app a) =
      (SliceExtension.pullIdApp a).hom :=
  sliceExtension_mapId_hom_app V a

/-- The composition comparison of the slice extension of a slice stack at a
fibre object is the hom component of the composition comparison of the slice
pullbacks. -/
private theorem sliceExtension_mapComp_hom_app_ofSlice {S : Scheme.{u}}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hS : F.IsStack (Scheme.fppfTopology.over S))
    {V₀ V₁ V₂ : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : V₀ ⟶ V₁) (g : V₁ ⟶ V₂)
    (a : (totalProj F).Fiber V₀.as.unop) :
    (((StackOver.ofSlice F hG hS).X.toSchPseudofunctor.mapComp f g).hom.toNatTrans.app a) =
      (SliceExtension.pullCompComponent f.as.unop g.as.unop a).hom :=
  sliceExtension_mapComp_hom_app_coherent f g a

/-- Restriction in the slice extension of a slice stack is the slice
pullback functor on morphisms. -/
private theorem sliceExtension_map_map_ofSlice {S : Scheme.{u}}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hS : F.IsStack (Scheme.fppfTopology.over S))
    {V V' : LocallyDiscrete Scheme.{u}ᵒᵖ} (u : V ⟶ V')
    {M N : (totalProj F).Fiber V.as.unop} (φ : M ⟶ N) :
    (((StackOver.ofSlice F hG hS).X.toSchPseudofunctor.map u).toFunctor.map φ) =
      ((SliceExtension.pull u.as.unop).map φ) :=
  sliceExtension_map_map u.as.unop φ

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option quotPrecheck false in
set_option linter.style.haveILetI false in
/-- The naturality cell followed by the Cartesian arrow is the point functor
applied to the chosen lift of the projection. -/
@[reassoc]
private theorem coherentActionSliceNatIso_fac {S : Scheme.{u}} {G : Grp (Over S)}
    {B : LocallyDiscrete
      (Grothendieck ((yonedaGrp.obj G) ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid
      (((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B).obj ⟨U⟩))
    (hS : ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B).IsStack
      (Scheme.fppfTopology.over S))
    {V V' : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : V ⟶ V')
    (z : (groupSchemeActionProduct G.X (StackOver.ofSlice _ hG hS)).X.toSchPseudofunctor.obj V) :
    ((coherentActionSliceNatIso hG hS ⟨B, Eq.refl _⟩ f).hom.app z).1 ≫
      sliceCart[(yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B, f.as.unop,
        (coherentActionSliceApp hG hS ⟨B, Eq.refl _⟩ V).obj z] =
    (coherentActionPointFunctor G B).map
      (coherentPointLift (yonedaGrp.obj G).singleObjSection.toFunctor B G.X
        ((coherentActionProjectionLift G.X hG hS f).val.app z)
        (sliceExtensionActionGroupPoint hG hS V'.as.unop
          (((groupSchemeActionProduct G.X (StackOver.ofSlice _ hG hS)).X.toSchPseudofunctor.map
            f).toFunctor.obj z))
        (sliceExtensionActionGroupPoint hG hS V.as.unop z)
        (groupPoint_comp_of_lift (G := G) hG hS f z _
          ((coherentActionProjectionLift G.X hG hS f).property z))) := by
  haveI : IsGroupoid ((totalProj
      ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B)).Fiber
      V'.as.unop) := (StackOver.ofSlice _ hG hS).X.isGroupoid V'.as.unop
  rw [coherentPointLift_eq]
  exact coherentSlicePullComparison_fac
    (F := (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B)
    f.as.unop _ _ _ _ z

/-- The action functor applied to an arrow of the action product is the point
functor applied to the lift of its projection. -/
private theorem coherentActionSliceApp_map_val {S : Scheme.{u}} {G : Grp (Over S)}
    {B : LocallyDiscrete
      (Grothendieck ((yonedaGrp.obj G) ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid
      (((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B).obj ⟨U⟩))
    (hS : ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B).IsStack
      (Scheme.fppfTopology.over S))
    {V : LocallyDiscrete Scheme.{u}ᵒᵖ}
    {z z' : (groupSchemeActionProduct G.X (StackOver.ofSlice _ hG hS)).X.toSchPseudofunctor.obj V}
    (θ : z ⟶ z') :
    ((coherentActionSliceApp hG hS ⟨B, Eq.refl _⟩ V).map θ).1 =
      (coherentActionPointFunctor G B).map
        (coherentPointLift (yonedaGrp.obj G).singleObjSection.toFunctor B G.X
          ((((groupSchemeActionProjectionPseudofunctor G.X
            (StackOver.ofSlice _ hG hS)).app V).toFunctor.map θ)).1
          (sliceExtensionActionGroupPoint hG hS V.as.unop z)
          (sliceExtensionActionGroupPoint hG hS V.as.unop z')
          (sliceExtensionActionGroupPoint_comp hG hS V.as.unop θ)) := by
  refine Eq.trans ?_ (congrArg _ (coherentPointLift_eq _ _ _ _ _ _ _)).symm
  rfl

/-- The second component of the composition comparison of the action product
is the composition comparison of the slice pullbacks. -/
private theorem coherentActionMapComp_snd {S : Scheme.{u}} {G : Grp (Over S)}
    {B : LocallyDiscrete
      (Grothendieck ((yonedaGrp.obj G) ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid
      (((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B).obj ⟨U⟩))
    (hS : ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B).IsStack
      (Scheme.fppfTopology.over S))
    {V₀ V₁ V₂ : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : V₀ ⟶ V₁) (g : V₁ ⟶ V₂)
    (z : (groupSchemeActionProduct G.X (StackOver.ofSlice _ hG hS)).X.toSchPseudofunctor.obj V₀) :
    (((groupSchemeActionProduct G.X (StackOver.ofSlice _ hG hS)).X.toSchPseudofunctor.mapComp
        f g).hom.toNatTrans.app z).snd =
      (SliceExtension.pullCompComponent f.as.unop g.as.unop z.snd).hom := by
  have h1 := TauCeti.Stack.twoFiberProduct.mapComp'_hom_app_snd.{u + 1, u, u, u + 1}
    (α := (schemeOverStack G.X).toBase) (β := (StackOver.ofSlice _ hG hS).toBase)
    f g (f ≫ g) rfl z
  rw [Pseudofunctor.mapComp'_eq_mapComp, Pseudofunctor.mapComp'_eq_mapComp] at h1
  exact h1.trans (sliceExtension_mapComp_hom_app_ofSlice hG hS f g z.snd)

/-- The second component of a restriction in the action product is the slice
pullback of the second component. -/
private theorem coherentActionMap_obj_snd {S : Scheme.{u}} {G : Grp (Over S)}
    {B : LocallyDiscrete
      (Grothendieck ((yonedaGrp.obj G) ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid
      (((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B).obj ⟨U⟩))
    (hS : ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B).IsStack
      (Scheme.fppfTopology.over S))
    {V₀ V₁ : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : V₀ ⟶ V₁)
    (z : (groupSchemeActionProduct G.X (StackOver.ofSlice _ hG hS)).X.toSchPseudofunctor.obj V₀) :
    (((groupSchemeActionProduct G.X (StackOver.ofSlice _ hG hS)).X.toSchPseudofunctor.map
        f).toFunctor.obj z).snd =
      (SliceExtension.pull f.as.unop).obj z.snd := by
  have h1 := TauCeti.Stack.twoFiberProduct.map_obj_snd'.{u + 1, u, u, u + 1}
    (α := (schemeOverStack G.X).toBase) (β := (StackOver.ofSlice _ hG hS).toBase) f z
  exact h1.trans (sliceExtension_map_obj f.as.unop z.snd)

/-- The second component of the unit comparison of the action product is the
unit comparison of the slice pullback. -/
private theorem coherentActionMapId_snd {S : Scheme.{u}} {G : Grp (Over S)}
    {B : LocallyDiscrete
      (Grothendieck ((yonedaGrp.obj G) ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid
      (((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B).obj ⟨U⟩))
    (hS : ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B).IsStack
      (Scheme.fppfTopology.over S))
    (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (z : (groupSchemeActionProduct G.X (StackOver.ofSlice _ hG hS)).X.toSchPseudofunctor.obj V) :
    (((groupSchemeActionProduct G.X (StackOver.ofSlice _ hG hS)).X.toSchPseudofunctor.mapId
        V).hom.toNatTrans.app z).snd =
      (SliceExtension.pullIdApp z.snd).hom := by
  have h1 := TauCeti.Stack.twoFiberProduct.mapId'_hom_app_snd.{u + 1, u, u, u + 1}
    (α := (schemeOverStack G.X).toBase) (β := (StackOver.ofSlice _ hG hS).toBase) (𝟙 V) rfl z
  rw [Pseudofunctor.mapId'_eq_mapId, Pseudofunctor.mapId'_eq_mapId] at h1
  exact h1.trans (sliceExtension_mapId_hom_app_ofSlice hG hS V z.snd)

/-- The chosen projection lift at an object is the chosen Cartesian arrow of
the slice pullback at its second component. -/
private theorem coherentActionProjectionLift_app {S : Scheme.{u}} (G : Over S)
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hS : F.IsStack (Scheme.fppfTopology.over S))
    {V V' : LocallyDiscrete Scheme.{u}ᵒᵖ} (u : V ⟶ V')
    (x : (groupSchemeActionProduct G (StackOver.ofSlice F hG hS)).X.toSchPseudofunctor.obj V) :
    ((coherentActionProjectionLift G hG hS u).val.app x) =
      sliceCart[F, u.as.unop, x.snd] := rfl

/-- Replacing the second component of a restriction in the action product by
its slice pullback in the composite Cartesian arrow. -/
private theorem coherentActionTauComp_map {S : Scheme.{u}} {G : Grp (Over S)}
    {B : LocallyDiscrete
      (Grothendieck ((yonedaGrp.obj G) ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid
      (((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B).obj ⟨U⟩))
    (hS : ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B).IsStack
      (Scheme.fppfTopology.over S))
    {V₀ V₁ V₂ : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : V₀ ⟶ V₁) (g : V₁ ⟶ V₂)
    (z : (groupSchemeActionProduct G.X (StackOver.ofSlice _ hG hS)).X.toSchPseudofunctor.obj V₀) :
    (((SliceExtension.pullCompComponent f.as.unop g.as.unop z.snd).hom).1 ≫
      sliceCart[(yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B, g.as.unop,
        (((groupSchemeActionProduct G.X (StackOver.ofSlice _ hG hS)).X.toSchPseudofunctor.map
          f).toFunctor.obj z).snd] ≫
      sliceCart[(yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B, f.as.unop,
        z.snd]) =
    (((SliceExtension.pullCompComponent f.as.unop g.as.unop z.snd).hom).1 ≫
      sliceCart[(yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B, g.as.unop,
        (SliceExtension.pull f.as.unop).obj z.snd] ≫
      sliceCart[(yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B, f.as.unop,
        z.snd]) :=
  (SliceExtension.pullCompComponent_hom_fac f.as.unop g.as.unop z.snd).trans
    (SliceExtension.pullCompComponent_hom_fac f.as.unop g.as.unop z.snd).symm

/-- The projection lifts for two restrictions and their composite agree under
the composition comparison of the action product. -/
private theorem coherentActionTauComp {S : Scheme.{u}} {G : Grp (Over S)}
    {B : LocallyDiscrete
      (Grothendieck ((yonedaGrp.obj G) ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid
      (((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B).obj ⟨U⟩))
    (hS : ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B).IsStack
      (Scheme.fppfTopology.over S))
    {V₀ V₁ V₂ : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : V₀ ⟶ V₁) (g : V₁ ⟶ V₂)
    (z : (groupSchemeActionProduct G.X (StackOver.ofSlice _ hG hS)).X.toSchPseudofunctor.obj V₀) :
    (((groupSchemeActionProduct G.X (StackOver.ofSlice _ hG hS)).X.toSchPseudofunctor.mapComp
        f g).hom.toNatTrans.app z).snd.1 ≫
      ((coherentActionProjectionLift G.X hG hS g).val.app
        (((groupSchemeActionProduct G.X (StackOver.ofSlice _ hG hS)).X.toSchPseudofunctor.map
          f).toFunctor.obj z)) ≫
      ((coherentActionProjectionLift G.X hG hS f).val.app z) =
    ((coherentActionProjectionLift G.X hG hS (f ≫ g)).val.app z) := by
  rw [coherentActionProjectionLift_app, coherentActionProjectionLift_app,
    coherentActionProjectionLift_app, coherentActionMapComp_snd hG hS f g z]
  exact (coherentActionTauComp_map hG hS f g z).trans
    (SliceExtension.pullCompComponent_hom_fac f.as.unop g.as.unop z.snd)

/-- The unit law for the naturality cells of the action morphism, at an object
of the action product. -/
private theorem coherentActionNatId {S : Scheme.{u}} {G : Grp (Over S)}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hS : F.IsStack (Scheme.fppfTopology.over S))
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (z : (groupSchemeActionProduct G.X (StackOver.ofSlice F hG hS)).X.toSchPseudofunctor.obj V) :
    (coherentActionSliceNatIso hG hS A (𝟙 V)).hom.app z ≫
        (((StackOver.ofSlice F hG hS).X.toSchPseudofunctor.mapId V).hom.toNatTrans.app
          ((coherentActionSliceApp hG hS A V).obj z)) =
      (coherentActionSliceApp hG hS A V).map
        (((groupSchemeActionProduct G.X (StackOver.ofSlice F hG hS)).X.toSchPseudofunctor.mapId
          V).hom.toNatTrans.app z) := by
  obtain ⟨B, rfl⟩ := A
  have hτ : ((coherentActionProjectionLift G.X hG hS (𝟙 V)).val.app z) =
      ((((groupSchemeActionProduct G.X (StackOver.ofSlice _ hG hS)).X.toSchPseudofunctor.mapId
        V).hom.toNatTrans.app z).snd).1 := by
    rw [coherentActionProjectionLift_app, coherentActionMapId_snd hG hS V z]
    exact (SliceExtension.pullIdApp_hom_val z.snd).symm
  apply SliceExtension.hom_ext
  exact ((congrArg (fun ψ => ((coherentActionSliceNatIso hG hS ⟨B, Eq.refl _⟩ (𝟙 V)).hom.app
        z).1 ≫ ψ)
      (SliceExtension.pullIdApp_hom_val
        ((coherentActionSliceApp hG hS ⟨B, Eq.refl _⟩ V).obj z))).trans
    ((coherentActionSliceNatIso_fac hG hS (𝟙 V) z).trans
      ((congrArg _ (coherentPointLift_congr _ _ _ hτ _ _ _ _)).trans
        (coherentActionSliceApp_map_val hG hS
          (((groupSchemeActionProduct G.X (StackOver.ofSlice _ hG hS)).X.toSchPseudofunctor.mapId
            V).hom.toNatTrans.app z)).symm)))

/-- The composite of the Cartesian arrows for two restrictions at the image
of an object of the action product under the action functor. -/
private def coherentActionCartCompArrow {S : Scheme.{u}} {G : Grp (Over S)}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hS : F.IsStack (Scheme.fppfTopology.over S))
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    {V₀ V₁ V₂ : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : V₀ ⟶ V₁) (g : V₁ ⟶ V₂)
    (z : (groupSchemeActionProduct G.X (StackOver.ofSlice F hG hS)).X.toSchPseudofunctor.obj V₀) :=
  sliceCart[F, g.as.unop,
      ((coherentActionSliceApp hG hS A V₀ ⋙
        (((StackOver.ofSlice F hG hS).X.toSchPseudofunctor.map f).toFunctor)).obj z)] ≫
    sliceCart[F, f.as.unop, (coherentActionSliceApp hG hS A V₀).obj z]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option quotPrecheck false in
set_option linter.style.haveILetI false in
/-- The composition law for the naturality cells of the action morphism, at an
object of the action product. -/
private theorem coherentActionNatComp {S : Scheme.{u}} {G : Grp (Over S)}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hS : F.IsStack (Scheme.fppfTopology.over S))
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    {V₀ V₁ V₂ : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : V₀ ⟶ V₁) (g : V₁ ⟶ V₂)
    (z : (groupSchemeActionProduct G.X (StackOver.ofSlice F hG hS)).X.toSchPseudofunctor.obj V₀) :
    (coherentActionSliceNatIso hG hS A (f ≫ g)).hom.app z ≫
        (((StackOver.ofSlice F hG hS).X.toSchPseudofunctor.mapComp f g).hom.toNatTrans.app
          ((coherentActionSliceApp hG hS A V₀).obj z)) =
      (coherentActionSliceApp hG hS A V₂).map
        (((groupSchemeActionProduct G.X (StackOver.ofSlice F hG hS)).X.toSchPseudofunctor.mapComp
          f g).hom.toNatTrans.app z) ≫
        (coherentActionSliceNatIso hG hS A g).hom.app
          (((groupSchemeActionProduct G.X (StackOver.ofSlice F hG hS)).X.toSchPseudofunctor.map
            f).toFunctor.obj z) ≫
        (((StackOver.ofSlice F hG hS).X.toSchPseudofunctor.map g).toFunctor.map
          ((coherentActionSliceNatIso hG hS A f).hom.app z)) := by
  obtain ⟨B, rfl⟩ := A
  refine @SliceExtension.ext_of_cart _ _ _ _ _ _ _ _ _ (g.as.unop ≫ f.as.unop)
    (coherentActionCartCompArrow hG hS ⟨B, Eq.refl _⟩ f g z)
    (SliceExtension.cart_comp_isStronglyCartesian f.as.unop g.as.unop
      ((coherentActionSliceApp hG hS ⟨B, Eq.refl _⟩ V₀).obj z)) _ _ ?_
  rw [SliceExtension.comp_val, SliceExtension.comp_val, SliceExtension.comp_val,
    Category.assoc, Category.assoc, Category.assoc]
  have hcart : coherentActionCartCompArrow hG hS ⟨B, Eq.refl _⟩ f g z =
      sliceCart[(yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B, g.as.unop,
        ((coherentActionSliceApp hG hS ⟨B, Eq.refl _⟩ V₀ ⋙
          (((StackOver.ofSlice _ hG hS).X.toSchPseudofunctor.map f).toFunctor)).obj z)] ≫
      sliceCart[(yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B, f.as.unop,
        (coherentActionSliceApp hG hS ⟨B, Eq.refl _⟩ V₀).obj z] := rfl
  rw [hcart]
  have hm := sliceExtension_mapComp_hom_app_ofSlice hG hS f g
    ((coherentActionSliceApp hG hS ⟨B, Eq.refl _⟩ V₀).obj z)
  rw [hm]
  have hfaccomp := SliceExtension.pullCompComponent_hom_fac f.as.unop g.as.unop
    ((coherentActionSliceApp hG hS ⟨B, Eq.refl _⟩ V₀).obj z)
  erw [hfaccomp]
  erw [coherentActionSliceNatIso_fac hG hS (f ≫ g) z]
  have hm2 := sliceExtension_map_map_ofSlice hG hS g
    ((coherentActionSliceNatIso hG hS ⟨B, Eq.refl _⟩ f).hom.app z)
  rw [hm2]
  have hpullfac :
      (((SliceExtension.pull g.as.unop).map
          ((coherentActionSliceNatIso hG hS ⟨B, Eq.refl _⟩ f).hom.app z)).1 ≫
        sliceCart[(yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B, g.as.unop,
          ((coherentActionSliceApp hG hS ⟨B, Eq.refl _⟩ V₀ ⋙
            (((StackOver.ofSlice _ hG hS).X.toSchPseudofunctor.map f).toFunctor)).obj z)]) =
      (sliceCart[(yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B, g.as.unop,
          ((((groupSchemeActionProduct G.X (StackOver.ofSlice _ hG hS)).X.toSchPseudofunctor.map
              f).toFunctor ⋙ (coherentActionSliceApp hG hS ⟨B, Eq.refl _⟩ V₁)).obj z)] ≫
        ((coherentActionSliceNatIso hG hS ⟨B, Eq.refl _⟩ f).hom.app z).1) :=
    SliceExtension.pullMap_fac g.as.unop
      ((coherentActionSliceNatIso hG hS ⟨B, Eq.refl _⟩ f).hom.app z)
  have hpull := congrArg
    (fun t => ((coherentActionSliceApp hG hS ⟨B, Eq.refl _⟩ V₂).map
        (((groupSchemeActionProduct G.X (StackOver.ofSlice _ hG hS)).X.toSchPseudofunctor.mapComp
          f g).hom.toNatTrans.app z)).1 ≫
      ((coherentActionSliceNatIso hG hS ⟨B, Eq.refl _⟩ g).hom.app
        (((groupSchemeActionProduct G.X (StackOver.ofSlice _ hG hS)).X.toSchPseudofunctor.map
          f).toFunctor.obj z)).1 ≫ t ≫
      sliceCart[(yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B, f.as.unop,
        (coherentActionSliceApp hG hS ⟨B, Eq.refl _⟩ V₀).obj z])
    hpullfac
  simp only [Category.assoc] at hpull
  rw [hpull]
  simp only [Functor.comp_obj]
  have hfacg := congrArg
    (fun t => ((coherentActionSliceApp hG hS ⟨B, Eq.refl _⟩ V₂).map
        (((groupSchemeActionProduct G.X (StackOver.ofSlice _ hG hS)).X.toSchPseudofunctor.mapComp
          f g).hom.toNatTrans.app z)).1 ≫ t ≫
      ((coherentActionSliceNatIso hG hS ⟨B, Eq.refl _⟩ f).hom.app z).1 ≫
      sliceCart[(yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B, f.as.unop,
        (coherentActionSliceApp hG hS ⟨B, Eq.refl _⟩ V₀).obj z])
    (coherentActionSliceNatIso_fac hG hS g
      (((groupSchemeActionProduct G.X (StackOver.ofSlice _ hG hS)).X.toSchPseudofunctor.map
        f).toFunctor.obj z))
  simp only [Category.assoc] at hfacg
  rw [hfacg]
  rw [coherentActionSliceNatIso_fac hG hS f z]
  rw [coherentActionSliceApp_map_val hG hS (((groupSchemeActionProduct G.X (StackOver.ofSlice _ hG hS)).X.toSchPseudofunctor.mapComp f g).hom.toNatTrans.app z)]
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact (congrArg _ (coherentPointLift_comp3_congr _ _ _ _ _ _ _ _ _ _ _ _ _
    (coherentActionTauComp hG hS f g z).symm _)).symm

/-- The action morphism of a coherent action, as a strong transformation of the
underlying stacks in groupoids. -/
def coherentActionSliceMorphism {S : Scheme.{u}} {G : Grp (Over S)}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hS : F.IsStack (Scheme.fppfTopology.over S))
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F) :
    StackInGroupoids.Hom
      (groupSchemeActionProduct G.X (StackOver.ofSlice F hG hS)).X
      (StackOver.ofSlice F hG hS).X where
  app V := (coherentActionSliceApp hG hS A V).toCatHom
  naturality u := Cat.Hom.isoMk (coherentActionSliceNatIso hG hS A u)
  naturality_naturality {a b u v} ζ := by
    cases LocallyDiscrete.eq_of_hom ζ
    cases Subsingleton.elim ζ (𝟙 u)
    simp only [PrelaxFunctor.map₂_id, Bicategory.whiskerLeft_id, Bicategory.id_whiskerRight,
      Category.id_comp, Category.comp_id]
  naturality_id V := by
    apply Cat.Hom₂.ext
    ext z
    simpa only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
      Cat.leftUnitor_hom_app, Cat.rightUnitor_inv_app, eqToHom_refl, Category.id_comp,
      Category.comp_id, Cat.Hom.isoMk_hom, NatTrans.toCatHom₂_toNatTrans,
      Cat.Hom.comp_toFunctor, Functor.toCatHom_toFunctor, Cat.Hom.id_toFunctor,
      Functor.comp_obj, Functor.id_obj] using
      coherentActionNatId hG hS A V z
  naturality_comp u v := by
    apply Cat.Hom₂.ext
    ext z
    simpa only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
      Cat.associator_hom_app, Cat.associator_inv_app, eqToHom_refl, Category.id_comp,
      Category.comp_id, Cat.Hom.isoMk_hom, NatTrans.toCatHom₂_toNatTrans,
      Cat.Hom.comp_toFunctor, Functor.toCatHom_toFunctor, Cat.Hom.id_toFunctor,
      Functor.comp_obj, Functor.id_obj] using
      coherentActionNatComp hG hS A u v z

/-- The fibrewise action functor preserves structure maps: the structure
map of the action of a point of the action product is the structure map of
its second component, since the lift has the same base object. -/
private theorem coherentActionSliceApp_str {S : Scheme.{u}} {G : Grp (Over S)}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hS : F.IsStack (Scheme.fppfTopology.over S))
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (T : Scheme.{u})
    (x : (groupSchemeActionProduct G.X (StackOver.ofSlice F hG hS)).X.toSchPseudofunctor.obj
      (.mk (op T))) :
    (StackOver.ofSlice F hG hS).str
        ((coherentActionSliceApp hG hS A (.mk (op T))).obj x) =
      (groupSchemeActionProduct G.X (StackOver.ofSlice F hG hS)).str x := by
  obtain ⟨B, rfl⟩ := A
  have hbase : (((coherentActionSliceApp hG hS ⟨B, Eq.refl _⟩
      (.mk (op T))).obj x)).1.base = x.snd.1.base := rfl
  have hmk : Over.mk (SliceExtension.g
        ((coherentActionSliceApp hG hS ⟨B, Eq.refl _⟩ (.mk (op T))).obj x)) =
      Over.mk (SliceExtension.g x.snd) :=
    (SliceExtension.base_eq _).symm.trans (hbase.trans (SliceExtension.base_eq _))
  injection hmk with hg

/-- The action morphism of a coherent action `A` of the presheaf of groups
represented by a group scheme `G` on a stack `X` in groupoids on the big fppf
slice site over `S`: the morphism of stacks over `S` from the action product
`G ×_S X` to `X` sending `(t, x)` to `t · x`. -/
@[blueprint "coherent_action_morphism"]
def coherentActionMorphism {S : Scheme.{u}} {G : Grp (Over S)} {X : FppfSliceStack S}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val) :
    StackOver.Hom
      (groupSchemeActionProduct G.X (StackOver.ofSlice X.val X.property.1 X.property.2))
      (StackOver.ofSlice X.val X.property.1 X.property.2) :=
  StackOver.Hom.mk' (coherentActionSliceMorphism X.property.1 X.property.2 A) (by
    intro T x
    exact coherentActionSliceApp_str X.property.1 X.property.2 A T x)

end HodgeAtoms.Stack
