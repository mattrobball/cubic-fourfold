module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionChain
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionIsos
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientZeroSection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_pointed_action_pullback_public.pullbackStackOver
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_pointed_action_pullback_public.pullbackStackOver.api
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.isoP
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.isoP.api
import HodgeAtoms.Nodes.«def».stack_layer.pseudofunctor_shrink_homs.api

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Limits Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Cones CategoricalPullback
open CategoryTheory.Pseudofunctor.CoGrothendieck
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack.SmoothAmbientConeQuotient

attribute [local instance] CategoryTheory.uliftCategory


namespace ConeQuotientSetup

attribute [local instance] instLocalSmallBridge

variable {X : Scheme.{0}} (S : ConeQuotientSetup X)

/-- The fibre inclusion at `g : T ⟶ X`, with its target written as the fibre of `Z` over `T`
(not over `(Over.mk g).left`), so that every composite below has one spelling of its objects. -/
def fibT (T : Scheme.{0}) (g : T ⟶ X) :
    S.Q.obj ⟨op (Over.mk g)⟩ ⥤ S.Z.X.toSchPseudofunctor.obj ⟨op T⟩ :=
  S.fibFunctor (Over.mk g)

lemma fibT_exists {T : Scheme.{0}} (a : S.Z.X.toSchPseudofunctor.obj ⟨op T⟩) :
    ∃ (g : T ⟶ X) (x : S.Q.obj ⟨op (Over.mk g)⟩), a = (S.fibT T g).obj x :=
  S.fiber_exists_eq a

lemma fibT_map_surj {T : Scheme.{0}} {g : T ⟶ X} {x y : S.Q.obj ⟨op (Over.mk g)⟩}
    (φ : (S.fibT T g).obj x ⟶ (S.fibT T g).obj y) : ∃ u : x ⟶ y, (S.fibT T g).map u = φ :=
  ⟨S.fiberHom φ, S.fibFunctor_map_fiberHom φ⟩

lemma fibT_hom_base {T : Scheme.{0}} {g₁ g₂ : T ⟶ X} {x₁ : S.Q.obj ⟨op (Over.mk g₁)⟩}
    {x₂ : S.Q.obj ⟨op (Over.mk g₂)⟩} (φ : (S.fibT T g₁).obj x₁ ⟶ (S.fibT T g₂).obj x₂) :
    g₁ = g₂ :=
  (S.fiberBase_mk g₁ x₁).symm.trans ((S.fiberBase_eq_of_hom φ).trans (S.fiberBase_mk g₂ x₂))

/-- `liftFromFibre` with the fibre inclusion `fibT`. -/
def liftFromFibreT {T : Scheme.{0}} (D : S.Z.X.toSchPseudofunctor.obj ⟨op T⟩ → Sort*)
    (d : ∀ (g : T ⟶ X) (x : S.Q.obj ⟨op (Over.mk g)⟩), D ((S.fibT T g).obj x))
    (a : S.Z.X.toSchPseudofunctor.obj ⟨op T⟩) : D a :=
  S.liftFromFibre D d a

lemma liftFromFibreT_mk {T : Scheme.{0}} (D : S.Z.X.toSchPseudofunctor.obj ⟨op T⟩ → Sort*)
    (d : ∀ (g : T ⟶ X) (x : S.Q.obj ⟨op (Over.mk g)⟩), D ((S.fibT T g).obj x))
    (g : T ⟶ X) (x : S.Q.obj ⟨op (Over.mk g)⟩) :
    S.liftFromFibreT D d ((S.fibT T g).obj x) = d g x :=
  S.liftFromFibre_mk D d g x

/-- `actionAtScalarIsoMk` with the fibre inclusion `fibT`. -/
def scalarIsoT (T : Scheme.{0}) (s : Γ(T, ⊤)) (g : T ⟶ X) (x : S.Q.obj ⟨op (Over.mk g)⟩) :
    (scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T s ⋙
      (S.actionTrans.app ⟨op T⟩).toFunctor).obj ((S.fibT T g).obj x) ≅ (S.fibT T g).obj ((S.scaleQ (Over.mk g) s).obj x) :=
  S.actionAtScalarIsoMk T s g x

/-- `actionTrans_scalar_map_mk` with the fibre inclusion `fibT`. -/
lemma scalarMapT (T : Scheme.{0}) (s : Γ(T, ⊤)) (g : T ⟶ X)
    {x₁ x₂ : S.Q.obj ⟨op (Over.mk g)⟩} (u : x₁ ⟶ x₂) :
    (scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T s ⋙
      (S.actionTrans.app ⟨op T⟩).toFunctor).map ((S.fibT T g).map u) =
      (S.scalarIsoT T s g x₁).hom ≫ (S.fibT T g).map ((S.scaleQ (Over.mk g) s).map u) ≫ (S.scalarIsoT T s g x₂).inv :=
  S.actionTrans_scalar_map_mk T s g u

/-- The fibre inclusion `fibT` at `g` is the fibre functor at `Over.mk g`. -/
lemma fibT_eq (T : Scheme.{0}) (g : T ⟶ X) : S.fibT T g = S.fibFunctor (Over.mk g) := by
  simp only [fibT]

/-- The forward map of `scalarIsoT` is that of `actionAtScalarIsoMk`. -/
lemma scalarIsoT_hom_heq (T : Scheme.{0}) (s : Γ(T, ⊤)) (g : T ⟶ X)
    (x : S.Q.obj ⟨op (Over.mk g)⟩) :
    HEq (S.scalarIsoT T s g x).hom (S.actionAtScalarIsoMk T s g x).hom := by
  delta scalarIsoT fibT
  exact HEq.rfl

lemma unitInv_app_fibT (T : Scheme.{0}) (g : T ⟶ X) (x : S.Q.obj ⟨op (Over.mk g)⟩) :
    (S.quotientUnitIso T).inv.app ((S.fibT T g).obj x) =
      (S.scalarIsoT T 1 g x).hom ≫ (S.fibT T g).map ((S.scaleQUnitIso (Over.mk g)).inv.app x) :=
  S.quotientUnitIso_inv_app_mk T g x

lemma scalarIsoT_eqToHom {T : Scheme.{0}} {c₁ c₂ : Γ(T, ⊤)} (hc : c₁ = c₂)
    (g : T ⟶ X) (x : S.Q.obj ⟨op (Over.mk g)⟩) :
    eqToHom (congrArg (fun c => (scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T c ⋙
        (S.actionTrans.app ⟨op T⟩).toFunctor).obj ((S.fibT T g).obj x)) hc) =
      (S.scalarIsoT T c₁ g x).hom ≫
      (S.fibT T g).map (eqToHom (congrArg (fun c => (S.scaleQ (Over.mk g) c).obj x) hc)) ≫
      (S.scalarIsoT T c₂ g x).inv :=
  S.actionAtScalarIsoMk_eqToHom hc g x

/-- Restriction along `f : T' ⟶ T` of an included fibre object, written with `fibT`. -/
lemma pull_obj_fibT {T T' : Scheme.{0}} (f : T' ⟶ T) (g : T ⟶ X) (x : S.Q.obj ⟨op (Over.mk g)⟩) :
    (S.Z.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj ((S.fibT T g).obj x) =
      (S.fibT T' (f ≫ g)).obj
        ((S.Q.map (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g).op.toLoc).toFunctor.obj x) :=
  S.pull_obj_fibFunctor f g x

/-- Restriction along `f : T' ⟶ T` of an included fibre morphism, written with `fibT`. -/
lemma pull_map_fibT {T T' : Scheme.{0}} (f : T' ⟶ T) (g : T ⟶ X)
    {x₁ x₂ : S.Q.obj ⟨op (Over.mk g)⟩} (u : x₁ ⟶ x₂) :
    (S.Z.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map ((S.fibT T g).map u) =
      eqToHom (S.pull_obj_fibT f g x₁) ≫
      (S.fibT T' (f ≫ g)).map
        ((S.Q.map (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g).op.toLoc).toFunctor.map u) ≫
      eqToHom (S.pull_obj_fibT f g x₂).symm :=
  S.pull_map_fibFunctor f g u

/-- `scaleQUnitIso` with its scalar written over `T`. -/
def scaleQUnitIsoT (T : Scheme.{0}) (g : T ⟶ X) :
    𝟭 (S.Q.obj ⟨op (Over.mk g)⟩) ≅ S.scaleQ (Over.mk g) (1 : Γ(T, ⊤)) :=
  S.scaleQUnitIso (Over.mk g)

/-- `quotientUnitIso_hom_app_mk` with the fibre inclusion `fibT`. -/
lemma unitHom_app_fibT (T : Scheme.{0}) (g : T ⟶ X) (x : S.Q.obj ⟨op (Over.mk g)⟩) :
    (S.quotientUnitIso T).hom.app ((S.fibT T g).obj x) =
      (S.fibT T g).map ((S.scaleQUnitIsoT T g).hom.app x) ≫ (S.scalarIsoT T 1 g x).inv :=
  S.quotientUnitIso_hom_app_mk T g x

/-- The included zero object over `g` is the zero section at the base point of any included
object over `g`. -/
lemma zeroObj_fibT (T : Scheme.{0}) (g : T ⟶ X) (x : S.Q.obj ⟨op (Over.mk g)⟩) :
    (S.zeroSectionTrans.app ⟨op T⟩).toFunctor.obj
        ((S.Z.toBase.app ⟨op T⟩).toFunctor.obj ((S.fibT T g).obj x)) =
      (S.fibT T g).obj (S.zeroQuotObj (Over.mk g)) :=
  congrArg (S.zeroSectionTrans.app ⟨op T⟩).toFunctor.obj
    (S.toBase_fibFunctor_obj g x) |>.trans (S.zeroSectionTrans_obj g)

/-- `quotientZeroIso_hom_app_mk` with the fibre inclusion `fibT`. -/
lemma zeroHom_app_fibT (T : Scheme.{0}) (g : T ⟶ X) (x : S.Q.obj ⟨op (Over.mk g)⟩) :
    (S.quotientZeroIso T).hom.app ((S.fibT T g).obj x) =
      (S.scalarIsoT T 0 g x).hom ≫ (S.fibT T g).map ((S.scaleQZeroIso (Over.mk g)).hom.app x) ≫
        eqToHom (S.zeroObj_fibT T g x).symm :=
  S.quotientZeroIso_hom_app_mk T g x

/-- `toBase_comp_zeroSection_naturality_mk` with the fibre inclusion `fibT`. -/
lemma zeroNat_fibT {T T' : Scheme.{0}} (f : T' ⟶ T) (g : T ⟶ X) (x : S.Q.obj ⟨op (Over.mk g)⟩)
    (hdom : (S.fibT T' (f ≫ g)).obj (S.zeroQuotObj (Over.mk (f ≫ g))) =
      ((S.Z.toBase.app ⟨op T'⟩).toFunctor ⋙ (S.zeroSectionTrans.app ⟨op T'⟩).toFunctor).obj
        ((S.Z.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj ((S.fibT T g).obj x)))
    (hcod : (S.Z.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
        ((S.fibT T g).obj (S.zeroQuotObj (Over.mk g))) =
      (S.Z.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
        (((S.Z.toBase.app ⟨op T⟩).toFunctor ⋙ (S.zeroSectionTrans.app ⟨op T⟩).toFunctor).obj
          ((S.fibT T g).obj x))) :
    eqToHom hdom ≫
      ((S.Z.toBase ≫ S.zeroSectionTrans).naturality f.op.toLoc).hom.toNatTrans.app
        ((S.fibT T g).obj x) =
      (S.fibT T' (f ≫ g)).map
        (S.zeroQuotObjPullIso (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g)).inv ≫
      eqToHom (S.pull_obj_fibT f g (S.zeroQuotObj (Over.mk g))).symm ≫ eqToHom hcod := by
  simp only [fibT] at hdom hcod ⊢
  convert S.toBase_comp_zeroSection_naturality_mk f g x hdom hcod using 1

/-- The restriction comparison of scaling on the slice quotient at `x`, with its scalars
written over `T` and `T'`. -/
def restrictT {T T' : Scheme.{0}} (f : T' ⟶ T) (g : T ⟶ X) (r : Γ(T, ⊤))
    (x : S.Q.obj ⟨op (Over.mk g)⟩) :
    (S.scaleQ (Over.mk (f ≫ g)) (f.appTop r : Γ(T', ⊤))).obj
        ((S.Q.map (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g).op.toLoc).toFunctor.obj x) ⟶
      (S.Q.map (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g).op.toLoc).toFunctor.obj
        ((S.scaleQ (Over.mk g) (r : Γ(T, ⊤))).obj x) :=
  (S.scaleQRestrictIso (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g) r).hom.app x

/-- `restrictT` is the component of the restriction comparison of scaling. -/
lemma restrictT_heq {T T' : Scheme.{0}} (f : T' ⟶ T) (g : T ⟶ X) (r : Γ(T, ⊤))
    (x : S.Q.obj ⟨op (Over.mk g)⟩) :
    HEq (S.restrictT f g r x)
      ((S.scaleQRestrictIso (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g) r).hom.app x) := by
  delta restrictT
  exact HEq.rfl

/-- `scalarActionPullbackAt_mk` with `fibT`, `scalarIsoT` and `restrictT`. -/
lemma pullAt_fibT {T T' : Scheme.{0}} (f : T' ⟶ T) (r : Γ(T, ⊤)) (g : T ⟶ X)
    (x : S.Q.obj ⟨op (Over.mk g)⟩) :
    scalarActionPullbackAt S.Z.toBase (schemeStackMap (𝟙 X)) S.actionTrans f r
        (restrictSectionOfStackOver S.Z f r) ((S.fibT T g).obj x) =
      (scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T' (f.appTop r) ⋙
          (S.actionTrans.app ⟨op T'⟩).toFunctor).map (eqToHom (S.pull_obj_fibT f g x)) ≫
      (S.scalarIsoT T' (f.appTop r) (f ≫ g)
        ((S.Q.map (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g).op.toLoc).toFunctor.obj x)).hom ≫
      (S.fibT T' (f ≫ g)).map (S.restrictT f g r x) ≫
      eqToHom (S.pull_obj_fibT f g ((S.scaleQ (Over.mk g) r).obj x)).symm ≫
      (S.Z.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map ((S.scalarIsoT T r g x).inv) := by
  have h := S.scalarActionPullbackAt_mk f r g x
  simp only [fibT, restrictT, scalarIsoT]
  rw [h]

/-- `scaleQ_unit_restrict` with scalars written over `T'` and `restrictT`. -/
lemma scaleQ_unit_restrict_T {T T' : Scheme.{0}} (f : T' ⟶ T) (g : T ⟶ X)
    (x : S.Q.obj ⟨op (Over.mk g)⟩) :
    (S.scaleQUnitIsoT T' (f ≫ g)).hom.app
        ((S.Q.map (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g).op.toLoc).toFunctor.obj x) ≫
      eqToHom (congrArg (fun c : Γ(T', ⊤) => (S.scaleQ (Over.mk (f ≫ g)) c).obj
        ((S.Q.map (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g).op.toLoc).toFunctor.obj x))
        (map_one f.appTop.hom).symm) ≫ S.restrictT f g 1 x =
    (S.Q.map (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g).op.toLoc).toFunctor.map
      ((S.scaleQUnitIsoT T g).hom.app x) :=
  S.scaleQ_unit_restrict (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g) x

/-- `scaleQ_zero_restrict` with scalars written over `T'` and `restrictT`. -/
lemma scaleQ_zero_restrict_T {T T' : Scheme.{0}} (f : T' ⟶ T) (g : T ⟶ X)
    (x : S.Q.obj ⟨op (Over.mk g)⟩) :
    eqToHom (congrArg (fun c : Γ(T', ⊤) => (S.scaleQ (Over.mk (f ≫ g)) c).obj
        ((S.Q.map (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g).op.toLoc).toFunctor.obj x))
        (map_zero f.appTop.hom).symm) ≫ S.restrictT f g 0 x ≫
      (S.Q.map (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g).op.toLoc).toFunctor.map
        ((S.scaleQZeroIso (Over.mk g)).hom.app x) =
    (S.scaleQZeroIso (Over.mk (f ≫ g))).hom.app
        ((S.Q.map (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g).op.toLoc).toFunctor.obj x) ≫
      (S.zeroQuotObjPullIso (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g)).inv :=
  S.scaleQ_zero_restrict (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g) x


/-- `scaleQ_mul_restrict` with scalars written over `T` and `restrictT`. -/
lemma scaleQ_mul_restrict_T {T T' : Scheme.{0}} (f : T' ⟶ T) (g : T ⟶ X) (r t : Γ(T, ⊤))
    (x : S.Q.obj ⟨op (Over.mk g)⟩) :
    (S.scaleQMulIso (Over.mk (f ≫ g)) (f.appTop r) (f.appTop t)).hom.app
        ((S.Q.map (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g).op.toLoc).toFunctor.obj x) ≫
      (S.scaleQ (Over.mk (f ≫ g)) (f.appTop r)).map (S.restrictT f g t x) ≫
      S.restrictT f g r ((S.scaleQ (Over.mk g) t).obj x) =
    eqToHom (congrArg (fun c : Γ(T', ⊤) => (S.scaleQ (Over.mk (f ≫ g)) c).obj
        ((S.Q.map (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g).op.toLoc).toFunctor.obj x))
        (map_mul f.appTop.hom r t).symm) ≫
      S.restrictT f g (r * t) x ≫
      (S.Q.map (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g).op.toLoc).toFunctor.map
        ((S.scaleQMulIso (Over.mk g) r t).hom.app x) :=
  S.scaleQ_mul_restrict (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g) r t x

/-- For a scalar `s` and an isomorphism `β` between scaling by `s` and scaling by `t` then `r`
on the slice quotient, the comparison at an included fibre object between acting by `s` and
acting by `t` then by `r`. (Used with `s = r * t`; keeping `s` free keeps one spelling of it.) -/
def quotientAssocMk (T : Scheme.{0}) (s r t : Γ(T, ⊤)) (g : T ⟶ X)
    (β : S.scaleQ (Over.mk g) s ≅ S.scaleQ (Over.mk g) t ⋙ S.scaleQ (Over.mk g) r) (x : S.Q.obj ⟨op (Over.mk g)⟩) :
    (scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T s ⋙
      (S.actionTrans.app ⟨op T⟩).toFunctor).obj ((S.fibT T g).obj x) ≅ (scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T r ⋙
      (S.actionTrans.app ⟨op T⟩).toFunctor).obj ((scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T t ⋙
      (S.actionTrans.app ⟨op T⟩).toFunctor).obj ((S.fibT T g).obj x)) :=
  chainIso (scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T r ⋙
      (S.actionTrans.app ⟨op T⟩).toFunctor) (scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T t ⋙
      (S.actionTrans.app ⟨op T⟩).toFunctor) (S.fibT T g) β x ((S.fibT T g).obj x) (S.scalarIsoT T s g x)
    (S.scalarIsoT T r g ((S.scaleQ (Over.mk g) t).obj x)) (S.scalarIsoT T t g x)

lemma quotientAssocMk_hom (T : Scheme.{0}) (s r t : Γ(T, ⊤)) (g : T ⟶ X)
    (β : S.scaleQ (Over.mk g) s ≅ S.scaleQ (Over.mk g) t ⋙ S.scaleQ (Over.mk g) r) (x : S.Q.obj ⟨op (Over.mk g)⟩) :
    (S.quotientAssocMk T s r t g β x).hom =
      chainHom (scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T r ⋙
      (S.actionTrans.app ⟨op T⟩).toFunctor) (scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T t ⋙
      (S.actionTrans.app ⟨op T⟩).toFunctor) (S.fibT T g) β x
        ((S.fibT T g).obj x) (S.scalarIsoT T s g x) (S.scalarIsoT T r g ((S.scaleQ (Over.mk g) t).obj x)) (S.scalarIsoT T t g x) := by
  rw [quotientAssocMk, chainIso_hom]

lemma quotientAssocMk_hom_eq (T : Scheme.{0}) (s r t : Γ(T, ⊤)) (g : T ⟶ X)
    (β : S.scaleQ (Over.mk g) s ≅ S.scaleQ (Over.mk g) t ⋙ S.scaleQ (Over.mk g) r) (x : S.Q.obj ⟨op (Over.mk g)⟩) :
    (S.quotientAssocMk T s r t g β x).hom =
      (S.scalarIsoT T s g x).hom ≫ (S.fibT T g).map (nestedApp β x).hom ≫
        (S.scalarIsoT T r g ((S.scaleQ (Over.mk g) t).obj x)).inv ≫ (scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T r ⋙
      (S.actionTrans.app ⟨op T⟩).toFunctor).map (S.scalarIsoT T t g x).inv := by
  rw [S.quotientAssocMk_hom, chainHom_def]

private lemma assocNat_L (T : Scheme.{0}) (s : Γ(T, ⊤)) (g : T ⟶ X) {x₁ x₂ : S.Q.obj ⟨op (Over.mk g)⟩} (u : x₁ ⟶ x₂) :
    (scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T s ⋙
      (S.actionTrans.app ⟨op T⟩).toFunctor).map ((S.fibT T g).map u) ≫ (S.scalarIsoT T s g x₂).hom =
      (S.scalarIsoT T s g x₁).hom ≫ (S.fibT T g).map ((S.scaleQ (Over.mk g) s).map u) := by
  rw [S.scalarMapT T s g u]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

private lemma assocNat_R1 (T : Scheme.{0}) (r t : Γ(T, ⊤)) (g : T ⟶ X) {x₁ x₂ : S.Q.obj ⟨op (Over.mk g)⟩} (u : x₁ ⟶ x₂) :
    (scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T r ⋙
      (S.actionTrans.app ⟨op T⟩).toFunctor).map (S.scalarIsoT T t g x₁).inv ≫ (scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T r ⋙
      (S.actionTrans.app ⟨op T⟩).toFunctor).map ((scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T t ⋙
      (S.actionTrans.app ⟨op T⟩).toFunctor).map ((S.fibT T g).map u)) =
      (scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T r ⋙
      (S.actionTrans.app ⟨op T⟩).toFunctor).map ((S.fibT T g).map ((S.scaleQ (Over.mk g) t).map u)) ≫ (scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T r ⋙
      (S.actionTrans.app ⟨op T⟩).toFunctor).map (S.scalarIsoT T t g x₂).inv := by
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
    S.scalarMapT T t g u, Iso.inv_hom_id_assoc]

private lemma assocNat_R2 (T : Scheme.{0}) (r t : Γ(T, ⊤)) (g : T ⟶ X) {x₁ x₂ : S.Q.obj ⟨op (Over.mk g)⟩} (u : x₁ ⟶ x₂) :
    (S.scalarIsoT T r g ((S.scaleQ (Over.mk g) t).obj x₁)).inv ≫ (scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T r ⋙
      (S.actionTrans.app ⟨op T⟩).toFunctor).map ((S.fibT T g).map ((S.scaleQ (Over.mk g) t).map u)) =
      (S.fibT T g).map ((S.scaleQ (Over.mk g) r).map ((S.scaleQ (Over.mk g) t).map u)) ≫ (S.scalarIsoT T r g ((S.scaleQ (Over.mk g) t).obj x₂)).inv := by
  rw [S.scalarMapT T r g ((S.scaleQ (Over.mk g) t).map u), Iso.inv_hom_id_assoc]

private lemma assocNat_N (T : Scheme.{0}) (s r t : Γ(T, ⊤)) (g : T ⟶ X)
    (β : S.scaleQ (Over.mk g) s ≅ S.scaleQ (Over.mk g) t ⋙ S.scaleQ (Over.mk g) r) {x₁ x₂ : S.Q.obj ⟨op (Over.mk g)⟩} (u : x₁ ⟶ x₂) :
    (S.fibT T g).map ((S.scaleQ (Over.mk g) s).map u) ≫ (S.fibT T g).map (nestedApp β x₂).hom =
      (S.fibT T g).map (nestedApp β x₁).hom ≫ (S.fibT T g).map ((S.scaleQ (Over.mk g) r).map ((S.scaleQ (Over.mk g) t).map u)) := by
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, nestedApp_natural]

private lemma assocNat_L' (T : Scheme.{0}) (s : Γ(T, ⊤)) (g : T ⟶ X) {x₁ x₂ : S.Q.obj ⟨op (Over.mk g)⟩} (u : x₁ ⟶ x₂) {Z : _}
    (h : (S.fibT T g).obj ((S.scaleQ (Over.mk g) s).obj x₂) ⟶ Z) :
    (scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T s ⋙
      (S.actionTrans.app ⟨op T⟩).toFunctor).map ((S.fibT T g).map u) ≫ (S.scalarIsoT T s g x₂).hom ≫ h =
      (S.scalarIsoT T s g x₁).hom ≫ (S.fibT T g).map ((S.scaleQ (Over.mk g) s).map u) ≫ h := by
  rw [← Category.assoc, S.assocNat_L, Category.assoc]

private lemma assocNat_N' (T : Scheme.{0}) (s r t : Γ(T, ⊤)) (g : T ⟶ X)
    (β : S.scaleQ (Over.mk g) s ≅ S.scaleQ (Over.mk g) t ⋙ S.scaleQ (Over.mk g) r) {x₁ x₂ : S.Q.obj ⟨op (Over.mk g)⟩} (u : x₁ ⟶ x₂) {Z : _}
    (h : (S.fibT T g).obj ((S.scaleQ (Over.mk g) r).obj ((S.scaleQ (Over.mk g) t).obj x₂)) ⟶ Z) :
    (S.fibT T g).map ((S.scaleQ (Over.mk g) s).map u) ≫ (S.fibT T g).map (nestedApp β x₂).hom ≫ h =
      (S.fibT T g).map (nestedApp β x₁).hom ≫ (S.fibT T g).map ((S.scaleQ (Over.mk g) r).map ((S.scaleQ (Over.mk g) t).map u)) ≫ h := by
  rw [← Category.assoc, S.assocNat_N, Category.assoc]

private lemma assocNat_R2' (T : Scheme.{0}) (r t : Γ(T, ⊤)) (g : T ⟶ X) {x₁ x₂ : S.Q.obj ⟨op (Over.mk g)⟩} (u : x₁ ⟶ x₂) {Z : _}
    (h : (scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T r ⋙
      (S.actionTrans.app ⟨op T⟩).toFunctor).obj ((S.fibT T g).obj ((S.scaleQ (Over.mk g) t).obj x₂)) ⟶ Z) :
    (S.scalarIsoT T r g ((S.scaleQ (Over.mk g) t).obj x₁)).inv ≫ (scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T r ⋙
      (S.actionTrans.app ⟨op T⟩).toFunctor).map ((S.fibT T g).map ((S.scaleQ (Over.mk g) t).map u)) ≫ h =
      (S.fibT T g).map ((S.scaleQ (Over.mk g) r).map ((S.scaleQ (Over.mk g) t).map u)) ≫ (S.scalarIsoT T r g ((S.scaleQ (Over.mk g) t).obj x₂)).inv ≫ h := by
  rw [← Category.assoc, S.assocNat_R2, Category.assoc]

private lemma assocNat_core (T : Scheme.{0}) (s r t : Γ(T, ⊤)) (g : T ⟶ X)
    (β : S.scaleQ (Over.mk g) s ≅ S.scaleQ (Over.mk g) t ⋙ S.scaleQ (Over.mk g) r) {x₁ x₂ : S.Q.obj ⟨op (Over.mk g)⟩} (u : x₁ ⟶ x₂) :
    (scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T s ⋙
      (S.actionTrans.app ⟨op T⟩).toFunctor).map ((S.fibT T g).map u) ≫ (S.scalarIsoT T s g x₂).hom ≫ (S.fibT T g).map (nestedApp β x₂).hom ≫
        (S.scalarIsoT T r g ((S.scaleQ (Over.mk g) t).obj x₂)).inv ≫ (scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T r ⋙
      (S.actionTrans.app ⟨op T⟩).toFunctor).map (S.scalarIsoT T t g x₂).inv =
      (S.scalarIsoT T s g x₁).hom ≫ (S.fibT T g).map (nestedApp β x₁).hom ≫
        (S.scalarIsoT T r g ((S.scaleQ (Over.mk g) t).obj x₁)).inv ≫ (scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T r ⋙
      (S.actionTrans.app ⟨op T⟩).toFunctor).map (S.scalarIsoT T t g x₁).inv ≫ (scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T r ⋙
      (S.actionTrans.app ⟨op T⟩).toFunctor).map ((scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T t ⋙
      (S.actionTrans.app ⟨op T⟩).toFunctor).map ((S.fibT T g).map u)) := by
  rw [S.assocNat_L', S.assocNat_N', S.assocNat_R1, S.assocNat_R2']

private lemma assocNat_unfoldL (T : Scheme.{0}) (s r t : Γ(T, ⊤)) (g : T ⟶ X)
    (β : S.scaleQ (Over.mk g) s ≅ S.scaleQ (Over.mk g) t ⋙ S.scaleQ (Over.mk g) r) {x₁ x₂ : S.Q.obj ⟨op (Over.mk g)⟩} (u : x₁ ⟶ x₂) :
    (scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T s ⋙
      (S.actionTrans.app ⟨op T⟩).toFunctor).map ((S.fibT T g).map u) ≫ (S.quotientAssocMk T s r t g β x₂).hom =
      (scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T s ⋙
      (S.actionTrans.app ⟨op T⟩).toFunctor).map ((S.fibT T g).map u) ≫ (S.scalarIsoT T s g x₂).hom ≫ (S.fibT T g).map (nestedApp β x₂).hom ≫
        (S.scalarIsoT T r g ((S.scaleQ (Over.mk g) t).obj x₂)).inv ≫ (scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T r ⋙
      (S.actionTrans.app ⟨op T⟩).toFunctor).map (S.scalarIsoT T t g x₂).inv := by
  rw [S.quotientAssocMk_hom_eq]

private lemma assocNat_unfoldR (T : Scheme.{0}) (s r t : Γ(T, ⊤)) (g : T ⟶ X)
    (β : S.scaleQ (Over.mk g) s ≅ S.scaleQ (Over.mk g) t ⋙ S.scaleQ (Over.mk g) r) {x₁ x₂ : S.Q.obj ⟨op (Over.mk g)⟩} (u : x₁ ⟶ x₂) :
    (S.quotientAssocMk T s r t g β x₁).hom ≫ (scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T r ⋙
      (S.actionTrans.app ⟨op T⟩).toFunctor).map ((scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T t ⋙
      (S.actionTrans.app ⟨op T⟩).toFunctor).map ((S.fibT T g).map u)) =
      (S.scalarIsoT T s g x₁).hom ≫ (S.fibT T g).map (nestedApp β x₁).hom ≫
        (S.scalarIsoT T r g ((S.scaleQ (Over.mk g) t).obj x₁)).inv ≫ (scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T r ⋙
      (S.actionTrans.app ⟨op T⟩).toFunctor).map (S.scalarIsoT T t g x₁).inv ≫ (scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T r ⋙
      (S.actionTrans.app ⟨op T⟩).toFunctor).map ((scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T t ⋙
      (S.actionTrans.app ⟨op T⟩).toFunctor).map ((S.fibT T g).map u)) := by
  rw [S.quotientAssocMk_hom_eq]
  simp only [Category.assoc]

lemma quotientAssocMk_natural (T : Scheme.{0}) (s r t : Γ(T, ⊤)) (g : T ⟶ X)
    (β : S.scaleQ (Over.mk g) s ≅ S.scaleQ (Over.mk g) t ⋙ S.scaleQ (Over.mk g) r) {x₁ x₂ : S.Q.obj ⟨op (Over.mk g)⟩} (u : x₁ ⟶ x₂) :
    (scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T s ⋙
      (S.actionTrans.app ⟨op T⟩).toFunctor).map ((S.fibT T g).map u) ≫ (S.quotientAssocMk T s r t g β x₂).hom =
      (S.quotientAssocMk T s r t g β x₁).hom ≫ (scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T r ⋙
      (S.actionTrans.app ⟨op T⟩).toFunctor).map ((scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T t ⋙
      (S.actionTrans.app ⟨op T⟩).toFunctor).map ((S.fibT T g).map u)) :=
  (S.assocNat_unfoldL T s r t g β u).trans
    ((S.assocNat_core T s r t g β u).trans (S.assocNat_unfoldR T s r t g β u).symm)

end ConeQuotientSetup

end HodgeAtoms.Stack.SmoothAmbientConeQuotient
