module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.AlgebraicGeometry.Noetherian
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import StacksFrontier.AlgebraicGeometry.Stacks.NoetherianValuativeCriterionUniversallyClosed
public import StacksFrontier.AlgebraicGeometry.Stacks.StructureMorphism
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic.api
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.api
import StacksFrontier.AlgebraicGeometry.Stacks.DottedArrowSchemeTarget
import StacksFrontier.CategoryTheory.DottedArrows.TwoYoneda
import Mathlib.RingTheory.Valuation.ValuationSubring
import StacksFrontier.AlgebraicGeometry.Size.Cutoff
import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.EnlargementAboveCardinal
import StacksFrontier.AlgebraicGeometry.Stacks.LimitPreservingOfFinitePresentation
import StacksFrontier.AlgebraicGeometry.Stacks.FiniteTypeFppfDescent
import StacksFrontier.AlgebraicGeometry.Stacks.FppfDescentProperty
import StacksFrontier.AlgebraicGeometry.Spaces.FinitePresentationFppfLocality
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_presentation
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».stack_layer.users.degree_substack.spec_isLimit_fg_subalgebras
import StacksFrontier.AlgebraicGeometry.Stacks.SmoothAlgebraicStack
import StacksFrontier.AlgebraicGeometry.Stacks.SchemeStackPropertyBridges
import StacksFrontier.AlgebraicGeometry.Stacks.FinitenessComposition
import StacksFrontier.AlgebraicGeometry.Stacks.VersalSituationBaseChange

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Bicategory

namespace HodgeAtoms.Stack.StacksBridge

universe u w

/-- Evaluation of a point of `toCatFiberedInGroupoids 𝒳` over a site object at the identity
object, read back as a `ToBigFppfObj`. -/
@[blueprint "_private.HodgeAtoms.Nodes.def.stack_layer.stacks_bridge.discrete_existence.0.HodgeAtoms.Stack.StacksBridge.evObj"]
private noncomputable def evObj (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (𝒳 : StackOver S) {U : Stacks.AlgebraicGeometry.BigFppfOver B S hS}
    (φ : Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS U ⟶
      toCatFiberedInGroupoids B S hS 𝒳) : ToBigFppfObj B S hS 𝒳 :=
  (toCatFiberedInGroupoidsToObj B S hS 𝒳).obj (φ.hom.toFunctor.obj (Over.mk (𝟙 U)))

/-- Evaluation at the identity object lies over the test object. -/
@[blueprint "_private.HodgeAtoms.Nodes.def.stack_layer.stacks_bridge.discrete_existence.0.HodgeAtoms.Stack.StacksBridge.evObj_base"]
private theorem evObj_base (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (𝒳 : StackOver S) {U : Stacks.AlgebraicGeometry.BigFppfOver B S hS}
    (φ : Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS U ⟶
      toCatFiberedInGroupoids B S hS 𝒳) : (evObj B S hS 𝒳 φ).base = U := by
  unfold evObj
  rw [← toCatFiberedInGroupoids_p_obj_toObj]
  exact congrArg (fun F : (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS U).val.obj ⥤
    Stacks.AlgebraicGeometry.BigFppfOver B S hS => F.obj (Over.mk (𝟙 U))) φ.hom.w

/-- The cartesian-lift morphism classified by a slice morphism, composed with the cartesian
lift over the target structure map, is the cartesian lift over the source structure map. -/
@[blueprint "_private.HodgeAtoms.Nodes.def.stack_layer.stacks_bridge.discrete_existence.0.HodgeAtoms.Stack.StacksBridge.pointCartFac"]
private theorem pointCartFac (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (𝒳 : StackOver S) {U : Stacks.AlgebraicGeometry.BigFppfOver B S hS}
    (x : 𝒳.X.toSchPseudofunctor.obj ⟨op U.left.obj⟩) {a b : Over U} (f : a ⟶ b) :
    letI : Functor.IsHomLift (Pseudofunctor.CoGrothendieck.forget 𝒳.X.toSchPseudofunctor)
      (f.left.left.hom ≫ b.hom.left.hom)
      (Pseudofunctor.CoGrothendieck.cartesianLift x a.hom.left.hom) := by
      rw [show f.left.left.hom ≫ b.hom.left.hom = a.hom.left.hom from
        congrArg (fun k => k.left.hom) (Over.w f)]
      infer_instance
    Pseudofunctor.CoGrothendieck.homCartesianLift b.hom.left.hom f.left.left.hom
        (Pseudofunctor.CoGrothendieck.cartesianLift x a.hom.left.hom) ≫
      Pseudofunctor.CoGrothendieck.cartesianLift x b.hom.left.hom =
    Pseudofunctor.CoGrothendieck.cartesianLift x a.hom.left.hom := by
  have hw : f.left.left.hom ≫ b.hom.left.hom = a.hom.left.hom :=
    congrArg (fun k => k.left.hom) (Over.w f)
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ ?_ ?_
  · simpa using hw
  · simp [← Cat.Hom₂.comp_app]

/-- The functor from the slice over a site object `U` to `ToBigFppfObj 𝒳` classified by an
object `x` of `𝒳` over `U`: pullback of `x` along the slice structure maps. -/
@[blueprint "_private.HodgeAtoms.Nodes.def.stack_layer.stacks_bridge.discrete_existence.0.HodgeAtoms.Stack.StacksBridge.pointFunctor"]
private noncomputable def slicePointFunctor (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) (𝒳 : StackOver S) {U : Stacks.AlgebraicGeometry.BigFppfOver B S hS}
    (x : 𝒳.X.toSchPseudofunctor.obj ⟨op U.left.obj⟩) (hx : 𝒳.str x = U.hom.hom) :
    Over U ⥤ ToBigFppfObj B S hS 𝒳 where
  obj a :=
    { base := a.left
      fiber := (𝒳.X.toSchPseudofunctor.map a.hom.left.hom.op.toLoc).toFunctor.obj x
      str_eq := by
        rw [str_pullback, hx]
        exact congrArg (fun k => k.hom) (Over.w a.hom) }
  map {a b} f :=
    letI : Functor.IsHomLift (Pseudofunctor.CoGrothendieck.forget 𝒳.X.toSchPseudofunctor)
        (f.left.left.hom ≫ b.hom.left.hom)
        (Pseudofunctor.CoGrothendieck.cartesianLift x a.hom.left.hom) := by
      rw [show f.left.left.hom ≫ b.hom.left.hom = a.hom.left.hom from
        congrArg (fun k => k.left.hom) (Over.w f)]
      infer_instance
    let lift := Pseudofunctor.CoGrothendieck.homCartesianLift b.hom.left.hom
      f.left.left.hom (Pseudofunctor.CoGrothendieck.cartesianLift x a.hom.left.hom)
    { base := f.left
      fiber := by
        change (𝒳.X.toSchPseudofunctor.map a.hom.left.hom.op.toLoc).toFunctor.obj x ⟶
          (𝒳.X.toSchPseudofunctor.map f.left.left.hom.op.toLoc).toFunctor.obj
            ((𝒳.X.toSchPseudofunctor.map b.hom.left.hom.op.toLoc).toFunctor.obj x)
        exact lift.fiber }
  map_id a := by
    refine ToBigFppfHom.ext rfl ?_
    rw [toBigFppfObj_id_fiber]
    haveI : Functor.IsHomLift (Pseudofunctor.CoGrothendieck.forget 𝒳.X.toSchPseudofunctor)
        ((Over.Hom.left (Over.Hom.left (𝟙 a))).hom ≫ a.hom.left.hom)
        (Pseudofunctor.CoGrothendieck.cartesianLift x a.hom.left.hom) := by
      rw [show (Over.Hom.left (Over.Hom.left (𝟙 a))).hom ≫ a.hom.left.hom = a.hom.left.hom from
        congrArg (fun k => k.left.hom) (Over.w (𝟙 a))]
      infer_instance
    haveI := Pseudofunctor.CoGrothendieck.isStronglyCartesian_homCartesianLift
      x a.hom.left.hom
    haveI : Functor.IsHomLift (Pseudofunctor.CoGrothendieck.forget 𝒳.X.toSchPseudofunctor)
        ((Over.Hom.left (Over.Hom.left (𝟙 a))).hom)
        (Pseudofunctor.CoGrothendieck.homCartesianLift a.hom.left.hom
          (Over.Hom.left (Over.Hom.left (𝟙 a))).hom
          (Pseudofunctor.CoGrothendieck.cartesianLift x a.hom.left.hom)) :=
      Pseudofunctor.CoGrothendieck.isHomLift_homCartesianLift x a.hom.left.hom
    have h1 := Functor.IsStronglyCartesian.map_uniq
      (Pseudofunctor.CoGrothendieck.forget 𝒳.X.toSchPseudofunctor)
      a.hom.left.hom (Pseudofunctor.CoGrothendieck.cartesianLift x a.hom.left.hom)
      (f' := a.hom.left.hom) (g := (Over.Hom.left (Over.Hom.left (𝟙 a))).hom) ((congrArg (fun k => k.left.hom) (Over.w (𝟙 a))).symm)
      (Pseudofunctor.CoGrothendieck.cartesianLift x a.hom.left.hom)
      (Pseudofunctor.CoGrothendieck.homCartesianLift a.hom.left.hom (Over.Hom.left (Over.Hom.left (𝟙 a))).hom
        (Pseudofunctor.CoGrothendieck.cartesianLift x a.hom.left.hom))
      (pointCartFac B S hS 𝒳 x (𝟙 a))
    haveI : Functor.IsHomLift (Pseudofunctor.CoGrothendieck.forget 𝒳.X.toSchPseudofunctor)
        ((Over.Hom.left (Over.Hom.left (𝟙 a))).hom)
        (𝟙 (⟨a.left.left.obj,
          (𝒳.X.toSchPseudofunctor.map a.hom.left.hom.op.toLoc).toFunctor.obj x⟩ :
          Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor)) :=
      IsHomLift.id rfl
    have h2 := Functor.IsStronglyCartesian.map_uniq
      (Pseudofunctor.CoGrothendieck.forget 𝒳.X.toSchPseudofunctor)
      a.hom.left.hom (Pseudofunctor.CoGrothendieck.cartesianLift x a.hom.left.hom)
      (f' := a.hom.left.hom) (g := (Over.Hom.left (Over.Hom.left (𝟙 a))).hom) ((congrArg (fun k => k.left.hom) (Over.w (𝟙 a))).symm)
      (Pseudofunctor.CoGrothendieck.cartesianLift x a.hom.left.hom)
      (𝟙 (⟨a.left.left.obj,
        (𝒳.X.toSchPseudofunctor.map a.hom.left.hom.op.toLoc).toFunctor.obj x⟩ :
        Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor))
      (by simp)
    have hfiber := Pseudofunctor.CoGrothendieck.Hom.congr (h1.trans h2.symm)
    rw [Pseudofunctor.CoGrothendieck.categoryStruct_id_fiber] at hfiber
    exact hfiber
  map_comp {a b c} f g := by
    refine ToBigFppfHom.ext rfl ?_
    rw [toBigFppfObj_comp_fiber]
    haveI : Functor.IsHomLift (Pseudofunctor.CoGrothendieck.forget 𝒳.X.toSchPseudofunctor)
        (f.left.left.hom ≫ b.hom.left.hom)
        (Pseudofunctor.CoGrothendieck.cartesianLift x a.hom.left.hom) := by
      rw [show f.left.left.hom ≫ b.hom.left.hom = a.hom.left.hom from
        congrArg (fun k => k.left.hom) (Over.w f)]
      infer_instance
    haveI : Functor.IsHomLift (Pseudofunctor.CoGrothendieck.forget 𝒳.X.toSchPseudofunctor)
        (g.left.left.hom ≫ c.hom.left.hom)
        (Pseudofunctor.CoGrothendieck.cartesianLift x b.hom.left.hom) := by
      rw [show g.left.left.hom ≫ c.hom.left.hom = b.hom.left.hom from
        congrArg (fun k => k.left.hom) (Over.w g)]
      infer_instance
    haveI : Functor.IsHomLift (Pseudofunctor.CoGrothendieck.forget 𝒳.X.toSchPseudofunctor)
        ((f ≫ g).left.left.hom ≫ c.hom.left.hom)
        (Pseudofunctor.CoGrothendieck.cartesianLift x a.hom.left.hom) := by
      rw [show (f ≫ g).left.left.hom ≫ c.hom.left.hom = a.hom.left.hom from
        congrArg (fun k => k.left.hom) (Over.w (f ≫ g))]
      infer_instance
    haveI := Pseudofunctor.CoGrothendieck.isStronglyCartesian_homCartesianLift
      x c.hom.left.hom
    haveI : Functor.IsHomLift (Pseudofunctor.CoGrothendieck.forget 𝒳.X.toSchPseudofunctor)
        ((f ≫ g).left.left.hom)
        (Pseudofunctor.CoGrothendieck.homCartesianLift c.hom.left.hom (f ≫ g).left.left.hom
          (Pseudofunctor.CoGrothendieck.cartesianLift x a.hom.left.hom)) :=
      Pseudofunctor.CoGrothendieck.isHomLift_homCartesianLift x c.hom.left.hom
    haveI : Functor.IsHomLift (Pseudofunctor.CoGrothendieck.forget 𝒳.X.toSchPseudofunctor)
        f.left.left.hom
        (Pseudofunctor.CoGrothendieck.homCartesianLift b.hom.left.hom f.left.left.hom
          (Pseudofunctor.CoGrothendieck.cartesianLift x a.hom.left.hom)) :=
      Pseudofunctor.CoGrothendieck.isHomLift_homCartesianLift x b.hom.left.hom
    haveI : Functor.IsHomLift (Pseudofunctor.CoGrothendieck.forget 𝒳.X.toSchPseudofunctor)
        g.left.left.hom
        (Pseudofunctor.CoGrothendieck.homCartesianLift c.hom.left.hom g.left.left.hom
          (Pseudofunctor.CoGrothendieck.cartesianLift x b.hom.left.hom)) :=
      Pseudofunctor.CoGrothendieck.isHomLift_homCartesianLift x c.hom.left.hom
    haveI : Functor.IsHomLift (Pseudofunctor.CoGrothendieck.forget 𝒳.X.toSchPseudofunctor)
        ((f ≫ g).left.left.hom)
        (Pseudofunctor.CoGrothendieck.homCartesianLift b.hom.left.hom f.left.left.hom
            (Pseudofunctor.CoGrothendieck.cartesianLift x a.hom.left.hom) ≫
          Pseudofunctor.CoGrothendieck.homCartesianLift c.hom.left.hom g.left.left.hom
            (Pseudofunctor.CoGrothendieck.cartesianLift x b.hom.left.hom)) := by
      have e : (f ≫ g).left.left.hom = f.left.left.hom ≫ g.left.left.hom := rfl
      rw [e]
      infer_instance
    have h1 := Functor.IsStronglyCartesian.map_uniq
      (Pseudofunctor.CoGrothendieck.forget 𝒳.X.toSchPseudofunctor)
      c.hom.left.hom (Pseudofunctor.CoGrothendieck.cartesianLift x c.hom.left.hom)
      (f' := a.hom.left.hom) (g := (f ≫ g).left.left.hom)
      (congrArg (fun k => k.left.hom) (Over.w (f ≫ g))).symm
      (Pseudofunctor.CoGrothendieck.cartesianLift x a.hom.left.hom)
      (Pseudofunctor.CoGrothendieck.homCartesianLift c.hom.left.hom (f ≫ g).left.left.hom
        (Pseudofunctor.CoGrothendieck.cartesianLift x a.hom.left.hom))
      (pointCartFac B S hS 𝒳 x (f ≫ g))
    have hfac2 : (Pseudofunctor.CoGrothendieck.homCartesianLift b.hom.left.hom
          f.left.left.hom
          (Pseudofunctor.CoGrothendieck.cartesianLift x a.hom.left.hom) ≫
        Pseudofunctor.CoGrothendieck.homCartesianLift c.hom.left.hom g.left.left.hom
          (Pseudofunctor.CoGrothendieck.cartesianLift x b.hom.left.hom)) ≫
        Pseudofunctor.CoGrothendieck.cartesianLift x c.hom.left.hom =
      Pseudofunctor.CoGrothendieck.cartesianLift x a.hom.left.hom := by
      rw [Category.assoc, pointCartFac B S hS 𝒳 x g, pointCartFac B S hS 𝒳 x f]
    have h2 := Functor.IsStronglyCartesian.map_uniq
      (Pseudofunctor.CoGrothendieck.forget 𝒳.X.toSchPseudofunctor)
      c.hom.left.hom (Pseudofunctor.CoGrothendieck.cartesianLift x c.hom.left.hom)
      (f' := a.hom.left.hom) (g := (f ≫ g).left.left.hom)
      (congrArg (fun k => k.left.hom) (Over.w (f ≫ g))).symm
      (Pseudofunctor.CoGrothendieck.cartesianLift x a.hom.left.hom)
      (Pseudofunctor.CoGrothendieck.homCartesianLift b.hom.left.hom f.left.left.hom
          (Pseudofunctor.CoGrothendieck.cartesianLift x a.hom.left.hom) ≫
        Pseudofunctor.CoGrothendieck.homCartesianLift c.hom.left.hom g.left.left.hom
          (Pseudofunctor.CoGrothendieck.cartesianLift x b.hom.left.hom))
      hfac2
    have hfiber := Pseudofunctor.CoGrothendieck.Hom.congr (h1.trans h2.symm)
    simp only [Pseudofunctor.CoGrothendieck.categoryStruct_comp_fiber] at hfiber
    exact hfiber

/-- The point of `toCatFiberedInGroupoids 𝒳` classified by an object `x` of `𝒳` over a site
object `U`. -/
@[blueprint "_private.HodgeAtoms.Nodes.def.stack_layer.stacks_bridge.discrete_existence.0.HodgeAtoms.Stack.StacksBridge.pointHom"]
private noncomputable def pointHom (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) (𝒳 : StackOver S) {U : Stacks.AlgebraicGeometry.BigFppfOver B S hS}
    (x : 𝒳.X.toSchPseudofunctor.obj ⟨op U.left.obj⟩) (hx : 𝒳.str x = U.hom.hom) :
    Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS U ⟶
      toCatFiberedInGroupoids B S hS 𝒳 :=
  pointHomOfFunctor B S hS (slicePointFunctor B S hS 𝒳 x hx) (by
    apply CategoryTheory.Functor.ext
    · intro Y f
      simp [toBigFppfProj_map, slicePointFunctor]
    · intro X
      simp [toBigFppfProj_obj, slicePointFunctor])

@[blueprint "_private.HodgeAtoms.Nodes.def.stack_layer.stacks_bridge.discrete_existence.0.HodgeAtoms.Stack.StacksBridge.evObj_pointHom"]
private theorem evObj_pointHom (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) (𝒳 : StackOver S) {U : Stacks.AlgebraicGeometry.BigFppfOver B S hS}
    (x : 𝒳.X.toSchPseudofunctor.obj ⟨op U.left.obj⟩) (hx : 𝒳.str x = U.hom.hom) :
    evObj B S hS 𝒳 (pointHom B S hS 𝒳 x hx) =
      (slicePointFunctor B S hS 𝒳 x hx).obj (Over.mk (𝟙 U)) := by
  unfold evObj pointHom
  rw [pointHomOfFunctor_obj, toCatFiberedInGroupoidsToObj_obj]

/-- The three canonical slice maps of a dominating extension form the represented square. -/
@[blueprint "_private.HodgeAtoms.Nodes.def.stack_layer.stacks_bridge.discrete_existence.0.HodgeAtoms.Stack.StacksBridge.exists_commute"]
private theorem exists_commute (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {R K R' K' : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [Field K'] [Algebra K K'] [CommRing R'] [IsDomain R'] [ValuationRing R']
    [Algebra R' K'] [IsFractionRing R' K'] [Algebra R R'] [IsLocalHom (algebraMap R R')]
    (base : Spec (CommRingCat.of R) ⟶ S)
    (hR : B.Contains (Spec (CommRingCat.of R))) (hK : B.Contains (Spec (CommRingCat.of K)))
    (hmemR' : B.Contains (Spec (CommRingCat.of R')))
    (hmemK' : B.Contains (Spec (CommRingCat.of K')))
    (hfrac : (algebraMap R' K').comp (algebraMap R R') =
      (algebraMap K K').comp (algebraMap R K))
    (gR : Stacks.AlgebraicGeometry.siteObject B S hS hK (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ base) ⟶
      Stacks.AlgebraicGeometry.siteObject B S hS hR base)
    (hgR : (B.inclusion).map gR.left = Spec.map (CommRingCat.ofHom (algebraMap R K)))
    (j0 : Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS
        (Stacks.AlgebraicGeometry.siteObject B S hS hK (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ base)) ⟶
      Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS (Stacks.AlgebraicGeometry.siteObject B S hS hR base))
    (hj0 : j0.hom.toFunctor = Over.map gR) :

    let w := Spec.map (CommRingCat.ofHom (algebraMap R R')) ≫ base
    let wg := Spec.map (CommRingCat.ofHom (algebraMap R' K')) ≫ w
    let U := Stacks.AlgebraicGeometry.siteObject B S hS hmemR' w
    let V := Stacks.AlgebraicGeometry.siteObject B S hS hmemK' wg
    let T := Stacks.AlgebraicGeometry.siteObject B S hS hR base
    let W := Stacks.AlgebraicGeometry.siteObject B S hS hK (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ base)
    let s : U ⟶ T := Over.homMk (ObjectProperty.homMk
      (Spec.map (CommRingCat.ofHom (algebraMap R R')))) (ObjectProperty.hom_ext _ rfl)
    let t : V ⟶ W := Over.homMk (ObjectProperty.homMk
      (Spec.map (CommRingCat.ofHom (algebraMap K K')))) (ObjectProperty.hom_ext _ (by
        exact show Spec.map (CommRingCat.ofHom (algebraMap K K')) ≫
            (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ base) =
          Spec.map (CommRingCat.ofHom (algebraMap R' K')) ≫
            (Spec.map (CommRingCat.ofHom (algebraMap R R')) ≫ base) from by
          simp only [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hfrac]))
    let u : V ⟶ U := Over.homMk (ObjectProperty.homMk
      (Spec.map (CommRingCat.ofHom (algebraMap R' K')))) (ObjectProperty.hom_ext _ rfl)
    ∃ (j : Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS V ⟶
          Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS U)
      (a : Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS U ⟶
          Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS T)
      (k : Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS V ⟶
          Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS W),
      j.hom.toFunctor = Over.map u ∧ a.hom.toFunctor = Over.map s ∧
      k.hom.toFunctor = Over.map t ∧ Nonempty ((j ≫ a) ⟶ (k ≫ j0)) := by
  intro w wg U V T W s t u
  let j := Stacks.AlgebraicGeometry.Stack.schemeFibredCategoryMap B S hS u
  let a := Stacks.AlgebraicGeometry.Stack.schemeFibredCategoryMap B S hS s
  let k := Stacks.AlgebraicGeometry.Stack.schemeFibredCategoryMap B S hS t
  refine ⟨j, a, k, rfl, rfl, rfl, ?_⟩
  have hOver : u ≫ s = t ≫ gR := by
    apply Over.OverMorphism.ext
    apply ObjectProperty.hom_ext
    change Spec.map (CommRingCat.ofHom (algebraMap R' K')) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R R')) =
      Spec.map (CommRingCat.ofHom (algebraMap K K')) ≫ gR.left.hom
    have hg : gR.left.hom = Spec.map (CommRingCat.ofHom (algebraMap R K)) := hgR
    rw [hg]
    simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp, hfrac]
  have hcomp : j ≫ a = k ≫ j0 := by
    apply Bicategory.InducedBicategory.hom_ext
    apply Stacks.CategoryTheory.BasedCategory.BasedFunctor.ext'
    show Over.map u ⋙ Over.map s = Over.map t ⋙ j0.hom.toFunctor
    rw [hj0, ← Over.mapComp_eq, hOver]
    exact Over.mapComp_eq t gR
  exact ⟨eqToHom hcomp⟩

/-- **Cardinal bound for `B.Contains`.** If `Spec R` lies in `B` and a ring `T` has cardinality
at most `max(ℵ₀, #R)`, then `Spec T` lies in `B`, since `size (Spec T) = max(ℵ₀, #T)`. -/
private theorem contains_spec_of_mk_le (B : Stacks.AlgebraicGeometry.BigFppfSite.{u})
    {R T : Type u} [CommRing R] [CommRing T]
    (hR : B.Contains (Spec (CommRingCat.of R)))
    (hT : Cardinal.mk T ≤ max Cardinal.aleph0 (Cardinal.mk R)) :
    B.Contains (Spec (CommRingCat.of T)) := by
  show (Stacks.AlgebraicGeometry.Scheme.size (Spec (CommRingCat.of T))) < B.cutoff
  have hle : (Stacks.AlgebraicGeometry.Scheme.size (Spec (CommRingCat.of T))) ≤ (Stacks.AlgebraicGeometry.Scheme.size (Spec (CommRingCat.of R))) := by
    rw [Stacks.AlgebraicGeometry.Scheme.size_Spec, Stacks.AlgebraicGeometry.Scheme.size_Spec]
    have hT' : Cardinal.mk (CommRingCat.of T) ≤
        max Cardinal.aleph0 (Cardinal.mk (CommRingCat.of R)) := hT
    exact max_le (le_max_left _ _) hT'
  exact hle.trans_lt hR

/-- **The valuation ring `R'' = R' ∩ F`.** For a subfield `F` of the fraction field `K'` of a
valuation ring `R'`, the intersection `R' ∩ F`, read as a subring of `F`, is a valuation ring
with fraction field `F`; a ring `R` mapping locally to `R'` and into `F` maps locally to it, and
it maps locally to `R'`. -/
private theorem exists_valuationRing_comap_subfield
    {K' : Type u} [Field K'] {R' : Type u} [CommRing R'] [IsDomain R'] [ValuationRing R']
    [Algebra R' K'] [IsFractionRing R' K'] (F : Subfield K')
    {R : Type u} [CommRing R] [Algebra R R'] [Algebra R K'] [Algebra R F]
    [IsScalarTower R R' K'] [IsScalarTower R F K'] [IsLocalHom (algebraMap R R')] :
    ∃ (R'' : Type u) (_ : CommRing R'') (_ : IsDomain R'') (_ : ValuationRing R'')
      (_ : Algebra R'' F) (_ : IsFractionRing R'' F) (_ : Algebra R'' K')
      (_ : Algebra R R'') (_ : Algebra R'' R')
      (_ : IsScalarTower R R'' F) (_ : IsScalarTower R R'' R')
      (_ : IsScalarTower R'' F K') (_ : IsScalarTower R'' R' K')
      (_ : IsLocalHom (algebraMap R R'')) (_ : IsLocalHom (algebraMap R'' R')),
      (algebraMap R'' F).comp (algebraMap R R'') = algebraMap R F ∧
      (F.subtype).comp (algebraMap R'' F) =
        (algebraMap R' K').comp (algebraMap R'' R') := by
  have hinj : Function.Injective (algebraMap R' K') := IsFractionRing.injective R' K'
  have hmem : ∀ x : K', x ∈ (algebraMap R' K').range ∨ x⁻¹ ∈ (algebraMap R' K').range := by
    intro x
    rcases le_total (ValuationRing.valuation R' K' x) 1 with h | h
    · exact Or.inl ((ValuationRing.mem_integer_iff R' K' x).mp h)
    · refine Or.inr ((ValuationRing.mem_integer_iff R' K' x⁻¹).mp ?_)
      show ValuationRing.valuation R' K' x⁻¹ ≤ 1
      rw [map_inv₀]
      exact inv_le_one_of_one_le₀ h
  let V' : ValuationSubring K' := ValuationSubring.ofSubring (algebraMap R' K').range hmem
  let V'' : ValuationSubring F := V'.comap F.subtype
  have hRFK : ∀ r : R, F.subtype (algebraMap R F r) = algebraMap R' K' (algebraMap R R' r) := by
    intro r
    have h1 := IsScalarTower.algebraMap_apply R F K' r
    have h2 := IsScalarTower.algebraMap_apply R R' K' r
    exact h1.symm.trans h2
  have hRmem : ∀ r : R, algebraMap R F r ∈ V'' := by
    intro r
    rw [ValuationSubring.mem_comap, hRFK]
    exact ⟨algebraMap R R' r, rfl⟩
  have hψspec : ∀ y : ↥V'',
      ∃ a : R', algebraMap R' K' a = F.subtype (algebraMap ↥V'' F y) := by
    intro y
    have hy : algebraMap ↥V'' F y ∈ V'' := y.property
    have hy' : F.subtype (algebraMap ↥V'' F y) ∈ V' := ValuationSubring.mem_comap.mp hy
    obtain ⟨a, ha⟩ := hy'
    exact ⟨a, ha⟩
  let ψ : ↥V'' →+* R' := {
    toFun := fun y => Classical.choose (hψspec y)
    map_one' := hinj (by rw [Classical.choose_spec (hψspec 1)]; simp)
    map_mul' := fun x y => hinj (by
      have e := Classical.choose_spec (hψspec (x * y))
      have ex := Classical.choose_spec (hψspec x)
      have ey := Classical.choose_spec (hψspec y)
      calc algebraMap R' K' (Classical.choose (hψspec (x * y)))
          = F.subtype (algebraMap ↥V'' F (x * y)) := e
        _ = F.subtype (algebraMap ↥V'' F x) * F.subtype (algebraMap ↥V'' F y) := by
            simp [map_mul]
        _ = algebraMap R' K' (Classical.choose (hψspec x)) *
            algebraMap R' K' (Classical.choose (hψspec y)) :=
            congrArg₂ (· * ·) ex.symm ey.symm
        _ = algebraMap R' K' (Classical.choose (hψspec x) *
            Classical.choose (hψspec y)) := by rw [map_mul])
    map_zero' := hinj (by rw [Classical.choose_spec (hψspec 0)]; simp)
    map_add' := fun x y => hinj (by
      have e := Classical.choose_spec (hψspec (x + y))
      have ex := Classical.choose_spec (hψspec x)
      have ey := Classical.choose_spec (hψspec y)
      calc algebraMap R' K' (Classical.choose (hψspec (x + y)))
          = F.subtype (algebraMap ↥V'' F (x + y)) := e
        _ = F.subtype (algebraMap ↥V'' F x) + F.subtype (algebraMap ↥V'' F y) := by
            simp [map_add]
        _ = algebraMap R' K' (Classical.choose (hψspec x)) +
            algebraMap R' K' (Classical.choose (hψspec y)) :=
            congrArg₂ (· + ·) ex.symm ey.symm
        _ = algebraMap R' K' (Classical.choose (hψspec x) +
            Classical.choose (hψspec y)) := by rw [map_add]) }
  have hψapply : ∀ y : ↥V'',
      algebraMap R' K' (ψ y) = F.subtype (algebraMap ↥V'' F y) :=
    fun y => Classical.choose_spec (hψspec y)
  letI : Algebra ↥V'' K' := (F.subtype.comp (algebraMap ↥V'' F)).toAlgebra
  letI : Algebra R ↥V'' := ((algebraMap R F).codRestrict V''.toSubring hRmem).toAlgebra
  letI : Algebra ↥V'' R' := ψ.toAlgebra
  have eqRR''F : ∀ r : R, algebraMap ↥V'' F (algebraMap R ↥V'' r) = algebraMap R F r :=
    fun r => rfl
  have eqR''FK' : ∀ y : ↥V'',
      algebraMap F K' (algebraMap ↥V'' F y) = algebraMap ↥V'' K' y :=
    fun y => rfl
  have eqR''R'K' : ∀ y : ↥V'',
      algebraMap R' K' (algebraMap ↥V'' R' y) = algebraMap ↥V'' K' y :=
    fun y => hψapply y
  have eqRR''R' : ∀ r : R, algebraMap ↥V'' R' (algebraMap R ↥V'' r) = algebraMap R R' r := by
    intro r
    apply hinj
    rw [eqR''R'K']
    show F.subtype (algebraMap ↥V'' F (algebraMap R ↥V'' r)) = _
    rw [eqRR''F, hRFK]
  letI : IsScalarTower R ↥V'' F :=
    IsScalarTower.of_algebraMap_eq fun r => (eqRR''F r).symm
  letI : IsScalarTower R ↥V'' R' :=
    IsScalarTower.of_algebraMap_eq fun r => (eqRR''R' r).symm
  letI : IsScalarTower ↥V'' F K' :=
    IsScalarTower.of_algebraMap_eq fun y => (eqR''FK' y).symm
  letI : IsScalarTower ↥V'' R' K' :=
    IsScalarTower.of_algebraMap_eq fun y => (eqR''R'K' y).symm
  letI : IsLocalHom (algebraMap ↥V'' R') := ⟨fun y hy => by
    obtain ⟨u, hu⟩ := hy
    have hy0 : algebraMap ↥V'' F y ≠ 0 := by
      intro h0
      have h1 : algebraMap R' K' (ψ y) = 0 := by rw [hψapply, h0]; simp
      have h2 : ψ y = 0 := hinj (by rw [h1]; simp)
      have h2' : algebraMap ↥V'' R' y = 0 := h2
      rw [← hu] at h2'
      exact Units.ne_zero u h2'
    have hzmem : (algebraMap ↥V'' F y)⁻¹ ∈ V'' := by
      rw [ValuationSubring.mem_comap]
      have e1 : F.subtype ((algebraMap ↥V'' F y)⁻¹) =
          (F.subtype (algebraMap ↥V'' F y))⁻¹ := by simp
      rw [e1, ← hψapply]
      have e2 : (algebraMap R' K' (ψ y))⁻¹ = algebraMap R' K' (↑u⁻¹) := by
        show (algebraMap R' K' (algebraMap ↥V'' R' y))⁻¹ = algebraMap R' K' (↑u⁻¹)
        rw [← hu]; simp
      rw [e2]
      exact ⟨↑u⁻¹, rfl⟩
    refine ⟨Units.mkOfMulEqOne y ⟨(algebraMap ↥V'' F y)⁻¹, hzmem⟩ ?_, rfl⟩
    apply Subtype.ext
    show algebraMap ↥V'' F y * (algebraMap ↥V'' F y)⁻¹ = 1
    exact mul_inv_cancel₀ hy0⟩
  letI : IsLocalHom (algebraMap R ↥V'') := ⟨fun r hr => by
    refine IsUnit.of_map (algebraMap R R') r ?_
    rw [← eqRR''R']
    exact hr.map (algebraMap ↥V'' R')⟩
  refine ⟨↥V'', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · exact RingHom.ext eqRR''F
  · exact RingHom.ext fun y => (eqR''R'K' y).symm

/-- A morphism of the site locally of finite presentation induces a 1-morphism of algebraic
stacks locally of finite presentation (the presentation analogue of
`AlgebraicGeometry.Stack.isLocallyOfFiniteType_schemeStackMap`). -/
private theorem isLocallyOfFinitePresentation_schemeStackMap_aux
    (B' : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS' : B'.Contains S)
    {U V : Stacks.AlgebraicGeometry.BigFppfOver B' S hS'} (g : U ⟶ V)
    [LocallyOfFinitePresentation ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B' S hS').map g)] :
    Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsLocallyOfFinitePresentation.{u, w} B' S hS'
      (Stacks.AlgebraicGeometry.Stack.schemeStackMap.{u, w} B' S hS' g) := by
  have h : Stacks.AlgebraicGeometry.Space.IsLocallyOfFinitePresentation B' S hS' (yoneda.map g) :=
    (Stacks.AlgebraicGeometry.Space.holdsOnEveryEtaleChart_yoneda_map_iff B' S hS'
      Stacks.AlgebraicGeometry.LocallyOfFinitePresentation.isEtaleLocalOnSourceAndTarget g).2
      inferInstance
  refine (Stacks.AlgebraicGeometry.Stack.hasPropertyOnEverySmoothDiagram_iff_some.{u, w} B' S hS'
      (fun _ _ k => Stacks.AlgebraicGeometry.Space.IsLocallyOfFinitePresentation B' S hS' k)
      (Stacks.AlgebraicGeometry.Space.isSmoothLocalOnSourceAndTarget_locallyOfFinitePresentation
        B' S hS')
      (Stacks.AlgebraicGeometry.Stack.isAlgebraicStack_schemeFibredCategory.{u, w} B' S hS' U)
      (Stacks.AlgebraicGeometry.Stack.isAlgebraicStack_schemeFibredCategory.{u, w} B' S hS' V) _).2 ?_
  refine (Stacks.AlgebraicGeometry.Stack.hasPropertyOnSomeSmoothDiagram_iff_represented.{u, w} B' S hS'
      (fun _ _ k => Stacks.AlgebraicGeometry.Space.IsLocallyOfFinitePresentation B' S hS' k)
      (Stacks.AlgebraicGeometry.Space.isSmoothLocalOnSourceAndTarget_locallyOfFinitePresentation
        B' S hS')
      (Stacks.AlgebraicGeometry.Stack.isAlgebraicStack_schemeFibredCategory.{u, w} B' S hS' U)
      (Stacks.AlgebraicGeometry.Stack.isAlgebraicStack_schemeFibredCategory.{u, w} B' S hS' V)
      (yoneda.obj U) (yoneda.obj V)
      (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B' S hS' U) (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B' S hS' V)
      (Stacks.CategoryTheory.PresheafOfCategories.sliceElementsEquivalenceOver U)
      (Stacks.CategoryTheory.PresheafOfCategories.sliceElementsEquivalenceOver V)
      (Stacks.AlgebraicGeometry.Stack.schemeFibredCategoryMap B' S hS' g)).2 ?_
  rwa [Stacks.AlgebraicGeometry.Stack.representingMap_schemeFibredCategoryMap]

/-- **Local finite presentation bridge.** If `𝒳` is of finite type over a locally Noetherian
`S`, then the structure morphism of `toAlgebraicStack B' S hS' 𝒳` is locally of finite
presentation: the atlas is locally of finite type, hence of finite presentation over the
locally Noetherian `S`, and local finite presentation descends across the smooth atlas
(StacksFrontier `FiniteTypeFppfDescent`, at `P` = locally of finite presentation). -/
private theorem isLocallyOfFinitePresentation_structureMorphism_toAlgebraicStack
    (B' : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS' : B'.Contains S) [IsLocallyNoetherian S]
    (𝒳 : StackOver S) (h𝒳 : IsAlgebraicStack 𝒳.X)
    (hA' : ∃ (A : SmoothAtlas 𝒳.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B'.Contains A.U ∧ B'.Contains π.U)
    (hft : dmFiniteTypeProperStacks.IsFiniteTypeStack 𝒳) :
    Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsLocallyOfFinitePresentation.{u, w} B' S hS'
      (Stacks.AlgebraicGeometry.Stack.structureMorphism B' S hS'
        (toAlgebraicStack.{u, w} B' S hS' 𝒳 h𝒳 hA')) := by
  obtain ⟨A, Rrep, π, hAU, hπU⟩ := id hA'
  rw [toAlgebraicStack_eq]
  obtain ⟨f₀, hrep, hsurj, hsmooth⟩ := exists_atlasPresentation B' S hS' 𝒳 h𝒳 hA' A hAU
  set 𝒴 : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, w} B' S hS' :=
    ⟨toCatFiberedInGroupoids B' S hS' 𝒳,
      isAlgebraicStack_toCatFiberedInGroupoids.{u, w} B' S hS' 𝒳 h𝒳 hA'⟩ with h𝒴
  let c : Stacks.AlgebraicGeometry.Stack.schemeStack.{u, w} B' S hS'
      (Stacks.AlgebraicGeometry.siteObject B' S hS' hAU (𝒳.atlasStr A)) ⟶ 𝒴 :=
    Bicategory.InducedBicategory.mkHom (Bicategory.InducedBicategory.mkHom f₀)
  have hcsm : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsSmooth B' S hS' c :=
    Stacks.AlgebraicGeometry.Stack.hasPropertyOnSomeSmoothDiagram_of_hasRelativeProperty.{u, w, u}
      B' S hS' (fun _ _ k => Stacks.AlgebraicGeometry.Space.IsSmooth B' S hS' k)
      𝒴.property _ hrep hsmooth
  have hloc : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack 𝒳 := by
    obtain ⟨A0, -, hlft0⟩ := hft.exists_atlas
    exact ⟨h𝒳, A0, hlft0⟩
  have hlft : LocallyOfFiniteType (𝒳.atlasStr A) :=
    ((finite_type_atlas_criterion 𝒳 h𝒳).1.2 hloc) A
  haveI : LocallyOfFiniteType (𝒳.atlasStr A) := hlft
  have hlpf : LocallyOfFinitePresentation (𝒳.atlasStr A) := inferInstance
  have hcomp : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsLocallyOfFinitePresentation B' S hS'
      (c ≫ Stacks.AlgebraicGeometry.Stack.structureMorphism B' S hS' 𝒴) := by
    rw [Stacks.AlgebraicGeometry.Stack.comp_structureMorphism,
      Stacks.AlgebraicGeometry.Stack.structureMorphism_schemeStack_eq]
    exact @isLocallyOfFinitePresentation_schemeStackMap_aux B' S hS' _ _ _
      (by
        have hmk := Over.mkIdTerminal_from_left (Stacks.AlgebraicGeometry.siteObject B' S hS' hAU (𝒳.atlasStr A))
        simp only [Stacks.AlgebraicGeometry.BigFppfOver.toScheme, Stacks.AlgebraicGeometry.BigFppfOver.forget, Functor.comp_map, Over.forget_map,
          hmk]
        exact hlpf)
  let iflat1 : (Stacks.AlgebraicGeometry.Stack.spaceProperty B' S hS'
      (fun _ _ k => Stacks.AlgebraicGeometry.Space.IsFlat B' S hS' k)).IsStableUnderBaseChange :=
    Stacks.AlgebraicGeometry.Space.isFlat_isStableUnderBaseChange B' S hS'
  let iflat2 : (Stacks.AlgebraicGeometry.Stack.spaceProperty B' S hS'
      (fun _ _ k => Stacks.AlgebraicGeometry.Space.IsFlat B' S hS' k)).IsLocalAtTarget
      (Stacks.AlgebraicGeometry.Space.Topology.fppf.precoverage.{u, u} B' S hS') :=
    MorphismProperty.IsLocalAtTarget.of_le (Stacks.AlgebraicGeometry.Space.fppfPrecoverage_le_fpqcPrecoverage B' S hS')
  let ilfp1 : (Stacks.AlgebraicGeometry.Stack.spaceProperty B' S hS'
      (fun _ _ k => Stacks.AlgebraicGeometry.Space.IsLocallyOfFinitePresentation B' S hS' k)).IsStableUnderBaseChange :=
    Stacks.AlgebraicGeometry.Space.isLocallyOfFinitePresentation_isStableUnderBaseChange B' S hS'
  let ilfp2 : (Stacks.AlgebraicGeometry.Stack.spaceProperty B' S hS'
      (fun _ _ k => Stacks.AlgebraicGeometry.Space.IsLocallyOfFinitePresentation B' S hS' k)).IsLocalAtTarget
      (Stacks.AlgebraicGeometry.Space.Topology.fppf.precoverage.{u, u} B' S hS') :=
    MorphismProperty.IsLocalAtTarget.of_le (Stacks.AlgebraicGeometry.Space.fppfPrecoverage_le_fpqcPrecoverage B' S hS')
  have hsurjRel : Stacks.AlgebraicGeometry.Stack.HasRelativeProperty.{u, u, u + 1, u} B' S hS'
      (Stacks.AlgebraicGeometry.Space.surjectiveMorphismProperty B' S hS') c.hom hrep :=
    (Stacks.AlgebraicGeometry.Stack.isSurjectiveOnObjects_iff_isRelativelySurjective.{u, u, u + 1, u}
      B' S hS' c.hom hrep).1
      (Stacks.AlgebraicGeometry.Stack.isSurjectiveOnObjects_of_pointsMap_surjective B' S hS' c
        ((Stacks.AlgebraicGeometry.Stack.pointsMap_surjective_iff_isRelativelySurjective.{u, w, u}
          B' S hS' c hrep).mpr hsurj))
  have hflatRel : Stacks.AlgebraicGeometry.Stack.HasRelativeProperty.{u, u, u + 1, u} B' S hS'
      (Stacks.AlgebraicGeometry.Stack.spaceProperty B' S hS'
        (fun _ _ k => Stacks.AlgebraicGeometry.Space.IsFlat B' S hS' k)) c.hom hrep :=
    Stacks.AlgebraicGeometry.Stack.hasRelativeProperty_of_hasPropertyOnSomeSmoothDiagram B' S hS' _
      (Stacks.AlgebraicGeometry.Space.isSmoothLocalOnSourceAndTarget_flat B' S hS') c.hom hrep
      (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.isFlat_of_isSmooth B' S hS' c hcsm)
  have hlfpRel : Stacks.AlgebraicGeometry.Stack.HasRelativeProperty.{u, u, u + 1, u} B' S hS'
      (Stacks.AlgebraicGeometry.Stack.spaceProperty B' S hS'
        (fun _ _ k => Stacks.AlgebraicGeometry.Space.IsLocallyOfFinitePresentation B' S hS' k))
      c.hom hrep :=
    Stacks.AlgebraicGeometry.Stack.hasRelativeProperty_of_hasPropertyOnSomeSmoothDiagram B' S hS' _
      (Stacks.AlgebraicGeometry.Space.isSmoothLocalOnSourceAndTarget_locallyOfFinitePresentation
        B' S hS') c.hom hrep
      ((Stacks.AlgebraicGeometry.Stack.hasPropertyOnEverySmoothDiagram_iff_some.{u, w} B' S hS' _
        (Stacks.AlgebraicGeometry.Space.isSmoothLocalOnSourceAndTarget_locallyOfFinitePresentation
          B' S hS')
        (Stacks.AlgebraicGeometry.Stack.schemeStack.{u, w} B' S hS'
          (Stacks.AlgebraicGeometry.siteObject B' S hS' hAU (𝒳.atlasStr A))).property 𝒴.property c.hom).1
        (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.isLocallyOfFinitePresentation_of_isSmooth
          B' S hS' c hcsm))
  refine Stacks.AlgebraicGeometry.Stack.hasPropertyOnEverySmoothDiagram_of_comp_of_fppf B' S hS' _ ?_
    c.hom (Stacks.AlgebraicGeometry.Stack.structureMorphism B' S hS' 𝒴).hom hrep ?_ hcomp
  · intro X Y Z hX hY hZ p q hps hpf hpl hpq
    exact Stacks.AlgebraicGeometry.Space.prop_of_comp_of_fppf.{u, u} B' S hS'
      (X := ⟨X, hX⟩) (Y := ⟨Y, hY⟩) (Z := ⟨Z, hZ⟩)
      (fun ⦃F G : Stacks.AlgebraicGeometry.AlgebraicSpaces B' S hS'⦄ (k : F ⟶ G) =>
        Stacks.AlgebraicGeometry.Space.IsLocallyOfFinitePresentation B' S hS' k.hom)
      (CategoryTheory.ObjectProperty.homMk p) (CategoryTheory.ObjectProperty.homMk q)
      hps hpf hpl hpq
  · intro V' hV' k N hN U' hU' eU'
    exact ⟨Stacks.AlgebraicGeometry.Stack.prop_representingMap_of_hasRelativeProperty B' S hS'
        (Stacks.AlgebraicGeometry.Space.surjectiveMorphismProperty B' S hS') c.hom hrep hsurjRel
        (Stacks.AlgebraicGeometry.Stack.fibredCategory B' S hS' V') k N hN U' V' hU' hV' eU'
        (Stacks.StacksRepresentableCFG.EquivalenceOver.refl _),
      Stacks.AlgebraicGeometry.Stack.prop_representingMap_of_hasRelativeProperty B' S hS' _
        c.hom hrep hflatRel
        (Stacks.AlgebraicGeometry.Stack.fibredCategory B' S hS' V') k N hN U' V' hU' hV' eU'
        (Stacks.StacksRepresentableCFG.EquivalenceOver.refl _),
      Stacks.AlgebraicGeometry.Stack.prop_representingMap_of_hasRelativeProperty B' S hS' _
        c.hom hrep hlfpRel
        (Stacks.AlgebraicGeometry.Stack.fibredCategory B' S hS' V') k N hN U' V' hU' hV' eU'
        (Stacks.StacksRepresentableCFG.EquivalenceOver.refl _)⟩

/-- Finitely generated subalgebras (helper). -/
private abbrev FgSub (R R' : Type u) [CommRing R] [CommRing R'] [Algebra R R'] := {A : Subalgebra R R' // A.FG}

/-- Diagram of fg subalgebras in the auxiliary site (helper). -/
private noncomputable def fgDiagram {S₁ : AlgebraicGeometry.Scheme.{u}} {B' : Stacks.AlgebraicGeometry.BigFppfSite.{u}}
    (hS' : B'.Contains S₁) {R : Type u} [CommRing R] {R' : Type u} [CommRing R'] [Algebra R R']
    (sR : AlgebraicGeometry.Spec (CommRingCat.of R) ⟶ S₁)
    (hcardA : ∀ A : Subalgebra R R', A.FG → B'.Contains (AlgebraicGeometry.Spec (CommRingCat.of ↥A))) :
    (FgSub R R')ᵒᵖ ⥤ Stacks.AlgebraicGeometry.BigAffineFppf B' S₁ hS' :=
  by
  have hmapw : ∀ {A A' : (FgSub R R')ᵒᵖ} (f : A ⟶ A'),
      ObjectProperty.homMk (Spec.map (CommRingCat.ofHom
          (Subalgebra.inclusion (leOfHom f.unop)).toRingHom)) ≫
        (Stacks.AlgebraicGeometry.siteObject B' S₁ hS' (hcardA A'.unop.1 A'.unop.2)
          (Spec.map (CommRingCat.ofHom (algebraMap R ↥A'.unop.1)) ≫ sR)).hom =
      (Stacks.AlgebraicGeometry.siteObject B' S₁ hS' (hcardA A.unop.1 A.unop.2)
        (Spec.map (CommRingCat.ofHom (algebraMap R ↥A.unop.1)) ≫ sR)).hom := by
    intro A A' f
    apply ObjectProperty.hom_ext
    show Spec.map (CommRingCat.ofHom
        (Subalgebra.inclusion (leOfHom f.unop)).toRingHom) ≫
        (Spec.map (CommRingCat.ofHom (algebraMap R ↥A'.unop.1)) ≫ sR) =
      Spec.map (CommRingCat.ofHom (algebraMap R ↥A.unop.1)) ≫ sR
    exact calc Spec.map (CommRingCat.ofHom
          (Subalgebra.inclusion (leOfHom f.unop)).toRingHom) ≫
          (Spec.map (CommRingCat.ofHom (algebraMap R ↥A'.unop.1)) ≫ sR)
        = Spec.map (CommRingCat.ofHom
            ((Subalgebra.inclusion (leOfHom f.unop)).toRingHom.comp
              (algebraMap R ↥A'.unop.1))) ≫ sR := by
                  rw [← CategoryTheory.Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
                _ = Spec.map (CommRingCat.ofHom (algebraMap R ↥A.unop.1)) ≫ sR :=
          congrArg (· ≫ sR) (congrArg Spec.map (congrArg CommRingCat.ofHom
            (RingHom.ext fun r => by
              simp only [RingHom.comp_apply]
              exact AlgHom.commutes _ r)))
  exact
      { obj := fun A => ⟨Stacks.AlgebraicGeometry.siteObject B' S₁ hS' (hcardA A.unop.1 A.unop.2)
          (Spec.map (CommRingCat.ofHom (algebraMap R ↥A.unop.1)) ≫ sR),
          inferInstanceAs (IsAffine (Spec (CommRingCat.of ↥A.unop.1)))⟩
        map := fun {A A'} f => CategoryTheory.ObjectProperty.homMk
          (Over.homMk (ObjectProperty.homMk
            (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (leOfHom f.unop)).toRingHom)))
            (hmapw f))
        map_id := fun A => by
          apply ObjectProperty.hom_ext
          apply Over.OverMorphism.ext
          apply ObjectProperty.hom_ext
          show Spec.map (CommRingCat.ofHom
              (Subalgebra.inclusion (leOfHom (𝟙 A.unop))).toRingHom) = 𝟙 _
          rw [show (Subalgebra.inclusion (leOfHom (𝟙 A.unop))).toRingHom =
              RingHom.id ↥A.unop.1 from by ext x; rfl]
          simp
        map_comp := fun {A A' A''} f g => by
          apply ObjectProperty.hom_ext
          apply Over.OverMorphism.ext
          apply ObjectProperty.hom_ext
          show Spec.map (CommRingCat.ofHom
              (Subalgebra.inclusion (leOfHom (f ≫ g).unop)).toRingHom) =
            Spec.map (CommRingCat.ofHom
              (Subalgebra.inclusion (leOfHom f.unop)).toRingHom) ≫
              Spec.map (CommRingCat.ofHom
                (Subalgebra.inclusion (leOfHom g.unop)).toRingHom)
          rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
          exact congrArg Spec.map (congrArg CommRingCat.ofHom (RingHom.ext fun x => rfl)) }

/-- Cone over fg diagram from Spec R' (helper). -/
private noncomputable def fgCone {S₁ : AlgebraicGeometry.Scheme.{u}} {B' : Stacks.AlgebraicGeometry.BigFppfSite.{u}}
    (hS' : B'.Contains S₁) {R : Type u} [CommRing R] {R' : Type u} [CommRing R'] [Algebra R R']
    (sR : AlgebraicGeometry.Spec (CommRingCat.of R) ⟶ S₁)
    (hcardA : ∀ A : Subalgebra R R', A.FG → B'.Contains (AlgebraicGeometry.Spec (CommRingCat.of ↥A)))
    (hR'mem' : B'.Contains (AlgebraicGeometry.Spec (CommRingCat.of R'))) :
    CategoryTheory.Limits.Cone (fgDiagram hS' sR hcardA) :=
  by
  let D' := fgDiagram hS' sR hcardA
  have hπw : ∀ A : (FgSub R R')ᵒᵖ, ObjectProperty.homMk
        (Spec.map (CommRingCat.ofHom (algebraMap ↥A.unop.1 R'))) ≫
        (Stacks.AlgebraicGeometry.siteObject B' S₁ hS' (hcardA A.unop.1 A.unop.2)
          (Spec.map (CommRingCat.ofHom (algebraMap R ↥A.unop.1)) ≫ sR)).hom =
      (Stacks.AlgebraicGeometry.siteObject B' S₁ hS' hR'mem'
        (Spec.map (CommRingCat.ofHom (algebraMap R R')) ≫ sR)).hom := by
    intro A
    apply ObjectProperty.hom_ext
    show Spec.map (CommRingCat.ofHom (algebraMap ↥A.unop.1 R')) ≫
        (Spec.map (CommRingCat.ofHom (algebraMap R ↥A.unop.1)) ≫ sR) =
      Spec.map (CommRingCat.ofHom (algebraMap R R')) ≫ sR
    exact calc Spec.map (CommRingCat.ofHom (algebraMap ↥A.unop.1 R')) ≫
          (Spec.map (CommRingCat.ofHom (algebraMap R ↥A.unop.1)) ≫ sR)
        = Spec.map (CommRingCat.ofHom
            ((algebraMap ↥A.unop.1 R').comp (algebraMap R ↥A.unop.1))) ≫ sR := by
                  rw [← CategoryTheory.Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
                _ = Spec.map (CommRingCat.ofHom (algebraMap R R')) ≫ sR :=
          congrArg (· ≫ sR) (congrArg Spec.map (congrArg CommRingCat.ofHom
            (RingHom.ext fun r => rfl)))
  let πterm : ∀ A : (FgSub R R')ᵒᵖ,
        (⟨Stacks.AlgebraicGeometry.siteObject B' S₁ hS' hR'mem'
          (Spec.map (CommRingCat.ofHom (algebraMap R R')) ≫ sR),
          inferInstanceAs (IsAffine (Spec (CommRingCat.of R')))⟩ :
          Stacks.AlgebraicGeometry.BigAffineFppf B' S₁ hS') ⟶ D'.obj A :=
    fun A => CategoryTheory.ObjectProperty.homMk
      (Over.homMk (ObjectProperty.homMk
        (Spec.map (CommRingCat.ofHom (algebraMap ↥A.unop.1 R')))) (hπw A))
  exact
      { pt := ⟨Stacks.AlgebraicGeometry.siteObject B' S₁ hS' hR'mem'
          (Spec.map (CommRingCat.ofHom (algebraMap R R')) ≫ sR),
          inferInstanceAs (IsAffine (Spec (CommRingCat.of R')))⟩
        π := CategoryTheory.NatTrans.mk πterm (fun A A' f => by
                apply ObjectProperty.hom_ext
                apply Over.OverMorphism.ext
                apply ObjectProperty.hom_ext
                show (𝟙 (Spec (CommRingCat.of R'))) ≫
                    Spec.map (CommRingCat.ofHom (algebraMap ↥A'.unop.1 R')) =
                  Spec.map (CommRingCat.ofHom (algebraMap ↥A.unop.1 R')) ≫
                    Spec.map (CommRingCat.ofHom
                      (Subalgebra.inclusion (leOfHom f.unop)).toRingHom)
                rw [CategoryTheory.Category.id_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
                exact (congrArg Spec.map (congrArg CommRingCat.ofHom
                  (RingHom.ext fun x => rfl))).symm) }

/-- fg cone is a limit (helper). -/
private noncomputable def isLimit_fgCone {S₁ : AlgebraicGeometry.Scheme.{u}} {B' : Stacks.AlgebraicGeometry.BigFppfSite.{u}}
    (hS' : B'.Contains S₁) {R : Type u} [CommRing R] {R' : Type u} [CommRing R'] [Algebra R R']
    (sR : AlgebraicGeometry.Spec (CommRingCat.of R) ⟶ S₁)
    (hcardA : ∀ A : Subalgebra R R', A.FG → B'.Contains (AlgebraicGeometry.Spec (CommRingCat.of ↥A)))
    (hR'mem' : B'.Contains (AlgebraicGeometry.Spec (CommRingCat.of R'))) :
    CategoryTheory.Limits.IsLimit ((Stacks.AlgebraicGeometry.BigAffineFppf.toScheme B' S₁ hS').mapCone (fgCone hS' sR hcardA hR'mem')) := by
  let D' := fgDiagram hS' sR hcardA
  let c' := fgCone hS' sR hcardA hR'mem'
  have hfun : fgDiagram hS' sR hcardA ⋙ Stacks.AlgebraicGeometry.BigAffineFppf.toScheme B' S₁ hS' =
      { obj := fun B => AlgebraicGeometry.Spec (CommRingCat.of B.unop.1)
        map := fun f => AlgebraicGeometry.Spec.map (CommRingCat.ofHom
          (Subalgebra.inclusion (show _ ≤ _ from leOfHom f.unop)).toRingHom)
        map_id := fun B => (congrArg AlgebraicGeometry.Spec.map (by ext x; rfl)).trans
          (AlgebraicGeometry.Spec.map_id _)
        map_comp := fun f g => (congrArg AlgebraicGeometry.Spec.map (by ext x; rfl)).trans
          (AlgebraicGeometry.Spec.map_comp _ _) } :=
    CategoryTheory.Functor.ext (fun A => rfl) (fun {A A'} f => by
      simp only [CategoryTheory.Functor.comp_map, CategoryTheory.ObjectProperty.ι_map,
        CategoryTheory.ObjectProperty.homMk_hom, Over.forget_map,
        Over.homMk_left, ObjectProperty.homMk_hom, eqToHom_refl,
        CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id]
      rfl)
  have hc := (spec_isLimit_fg_subalgebras R R').some
  convert hc using 1
  · have hcone : cast (congrArg CategoryTheory.Limits.Cone hfun)
        ((Stacks.AlgebraicGeometry.BigAffineFppf.toScheme B' S₁ hS').mapCone (fgCone hS' sR hcardA hR'mem')) =
        { pt := AlgebraicGeometry.Spec (CommRingCat.of R')
          π := { app := fun B => AlgebraicGeometry.Spec.map (CommRingCat.ofHom B.unop.1.val.toRingHom)
                 naturality := fun B C f => by
                   dsimp
                   rw [CategoryTheory.Category.id_comp, ← AlgebraicGeometry.Spec.map_comp]
                   rfl } } :=
      Eq.mp (CategoryTheory.Limits.Cone.mk.injEq _ _ _ _).symm
        ⟨rfl, heq_of_eq (CategoryTheory.NatTrans.ext (funext fun A => rfl))⟩
    exact (cast_heq _ _).symm.trans (heq_of_eq hcone)
/-- Strongly cartesian at terminal stage (helper). -/
private theorem isStronglyCartesian_aux {S₁ : AlgebraicGeometry.Scheme.{u}} {B' : Stacks.AlgebraicGeometry.BigFppfSite.{u}}
    (hS' : B'.Contains S₁)
    {R'obj' : Stacks.AlgebraicGeometry.BigFppfOver B' S₁ hS'} {FZ yval : Over (Over.mk (𝟙 (B'.obj hS')))} {π0 : R'obj' ⟶ yval.left}
    (hpF : (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B' S₁ hS' (Over.mk (𝟙 (B'.obj hS')))).val.p.obj FZ = R'obj')
    {γ : FZ ⟶ yval} (hγleft : γ.left = eqToHom hpF ≫ π0) :
    (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B' S₁ hS' (Over.mk (𝟙 (B'.obj hS')))).val.p.IsStronglyCartesian π0 γ := by
  have hγ : (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B' S₁ hS'
      (Over.mk (𝟙 (B'.obj hS')))).val.p.IsStronglyCartesian π0 γ := by
    haveI : (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B' S₁ hS'
        (Over.mk (𝟙 (B'.obj hS')))).val.p.IsHomLift π0 γ :=
      CategoryTheory.IsHomLift.of_fac' _ π0 γ hpF rfl (by
        have hf : (Over.forget (Over.mk (𝟙 (B'.obj hS')))).map γ = eqToHom hpF ≫ π0 := by
          rw [Over.forget_map, hγleft]
        exact hf.trans (CategoryTheory.Category.comp_id _).symm)
    refine ⟨fun {a'} g φ' hφ' => ?_⟩
    haveI := hφ'
    have hceq : eqToHom (CategoryTheory.IsHomLift.codomain_eq
        (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B' S₁ hS'
          (Over.mk (𝟙 (B'.obj hS')))).val.p (g ≫ π0) φ').symm = 𝟙 yval.left := by
      cases CategoryTheory.IsHomLift.codomain_eq
        (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B' S₁ hS'
          (Over.mk (𝟙 (B'.obj hS')))).val.p (g ≫ π0) φ'
      rfl
    have hfac' : φ'.left =
        eqToHom (CategoryTheory.IsHomLift.domain_eq
          (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B' S₁ hS'
            (Over.mk (𝟙 (B'.obj hS')))).val.p (g ≫ π0) φ') ≫ (g ≫ π0) ≫
          eqToHom (CategoryTheory.IsHomLift.codomain_eq
            (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B' S₁ hS'
              (Over.mk (𝟙 (B'.obj hS')))).val.p (g ≫ π0) φ').symm := by
      have h := CategoryTheory.IsHomLift.fac'
        (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B' S₁ hS'
          (Over.mk (𝟙 (B'.obj hS')))).val.p (g ≫ π0) φ'
      have hpmap : (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B' S₁ hS'
          (Over.mk (𝟙 (B'.obj hS')))).val.p.map φ' = φ'.left := rfl
      rw [hpmap] at h
      exact h
    have hdeq : eqToHom (CategoryTheory.IsHomLift.domain_eq
        (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B' S₁ hS'
          (Over.mk (𝟙 (B'.obj hS')))).val.p (g ≫ π0) φ') =
        𝟙 ((Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B' S₁ hS'
          (Over.mk (𝟙 (B'.obj hS')))).val.p.obj a') := by
      cases CategoryTheory.IsHomLift.domain_eq
        (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B' S₁ hS'
          (Over.mk (𝟙 (B'.obj hS')))).val.p (g ≫ π0) φ'
      rfl
    simp [hceq, hdeq] at hfac'
    have hfac'2 : φ'.left = g ≫ π0 := hfac'.trans (CategoryTheory.Category.comp_id (g ≫ π0))
    let χ : a' ⟶ FZ := Over.homMk (g ≫ eqToHom hpF.symm) (by
      have hw : eqToHom hpF.symm ≫ FZ.hom = π0 ≫ yval.hom := by
        have step1 : eqToHom hpF ≫ (eqToHom hpF.symm ≫ FZ.hom) = FZ.hom := by
          rw [← CategoryTheory.Category.assoc (eqToHom hpF) (eqToHom hpF.symm) FZ.hom,
            ← eqToIso.hom hpF, ← eqToIso.inv hpF, Iso.hom_inv_id]
          exact CategoryTheory.Category.id_comp _
        have step2 : FZ.hom = γ.left ≫ yval.hom := by
          simp only [γ.w, CategoryTheory.Category.comp_id]
        exact (CategoryTheory.cancel_epi (eqToHom hpF)).mp (step1.trans (step2.trans ((congrArg (· ≫ yval.hom) hγleft).trans
          (CategoryTheory.Category.assoc _ _ _))))
      show (g ≫ eqToHom hpF.symm) ≫ FZ.hom = a'.hom
      rw [CategoryTheory.Category.assoc g (eqToHom hpF.symm) FZ.hom, hw,
        ← CategoryTheory.Category.assoc, ← hfac'2]
      exact φ'.w)
    refine ⟨χ, ⟨?_, ?_⟩, ?_⟩
    · exact CategoryTheory.IsHomLift.of_fac' _ g χ rfl hpF (by
        show χ.left =
          eqToHom (rfl : a'.left = a'.left) ≫ g ≫ eqToHom hpF.symm
        show g ≫ eqToHom hpF.symm =
          eqToHom (rfl : a'.left = a'.left) ≫ g ≫ eqToHom hpF.symm
        simp only [eqToHom_refl, CategoryTheory.Category.id_comp] <;> rfl)
    · apply Over.OverMorphism.ext
      show (g ≫ eqToHom hpF.symm) ≫ γ.left = φ'.left
      rw [hγleft]
      rw [CategoryTheory.Category.assoc,
        ← CategoryTheory.Category.assoc (eqToHom hpF.symm) (eqToHom hpF) π0,
        ← eqToIso.inv hpF, ← eqToIso.hom hpF, Iso.inv_hom_id,
        CategoryTheory.Category.id_comp, ← hfac'2]
    · intro χ' ⟨hχ'lift, hχ'eq⟩
      apply Over.OverMorphism.ext
      have hfac'' : χ'.left =
          eqToHom (CategoryTheory.IsHomLift.domain_eq
            (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B' S₁ hS'
              (Over.mk (𝟙 (B'.obj hS')))).val.p g χ') ≫ g ≫
            eqToHom (CategoryTheory.IsHomLift.codomain_eq
              (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B' S₁ hS'
                (Over.mk (𝟙 (B'.obj hS')))).val.p g χ').symm := by
        have h := CategoryTheory.IsHomLift.fac'
          (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B' S₁ hS'
            (Over.mk (𝟙 (B'.obj hS')))).val.p g χ'
        have hpmap : (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B' S₁ hS'
            (Over.mk (𝟙 (B'.obj hS')))).val.p.map χ' = χ'.left := rfl
        rw [hpmap] at h
        exact h
      have hdeq' : eqToHom (CategoryTheory.IsHomLift.domain_eq
          (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B' S₁ hS'
            (Over.mk (𝟙 (B'.obj hS')))).val.p g χ') =
          𝟙 ((Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B' S₁ hS'
            (Over.mk (𝟙 (B'.obj hS')))).val.p.obj a') := by
        cases CategoryTheory.IsHomLift.domain_eq
          (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B' S₁ hS'
            (Over.mk (𝟙 (B'.obj hS')))).val.p g χ'
        rfl
      have hceq' : eqToHom (CategoryTheory.IsHomLift.codomain_eq
          (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B' S₁ hS'
            (Over.mk (𝟙 (B'.obj hS')))).val.p g χ').symm = eqToHom hpF.symm :=
        congrArg eqToHom (Subsingleton.elim _ _)
      simp [hdeq', hceq'] at hfac''
      show χ'.left = χ.left
      exact hfac''
  exact hγ

/-- The fibre component of a morphism in `ToBigFppfObj` is an isomorphism: every fibre of
`𝒳.X.toSchPseudofunctor` is a groupoid, so every fibre morphism is an isomorphism. -/
private theorem fiber_iso_of_toBigFppfHom {B' : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}}
    {hS' : B'.Contains S} {𝒳 : StackOver S} {X Y : ToBigFppfObj B' S hS' 𝒳}
    (f : X ⟶ Y) :
    Nonempty (X.fiber ≅ (𝒳.X.toSchPseudofunctor.map
      f.base.left.hom.op.toLoc).toFunctor.obj Y.fiber) := by
  have : IsIso f.fiber := inferInstance
  let fiberIso := asIso f.fiber
  exact ⟨fiberIso⟩

/-- Cone projection hom is the inclusion map (helper). -/
private theorem fgCone_map_left_hom {S : Scheme.{u}} {B' : Stacks.AlgebraicGeometry.BigFppfSite.{u}} (hS' : B'.Contains S)
    {R R' : Type u} [CommRing R] [CommRing R'] [Algebra R R']
    (sR : Spec (CommRingCat.of R) ⟶ S)
    (hcardA : ∀ A : Subalgebra R R', A.FG → B'.Contains (Spec (CommRingCat.of ↥A)))
    (hR'mem' : B'.Contains (Spec (CommRingCat.of R')))
    (i' : (FgSub R R')ᵒᵖ) :
    ((Stacks.AlgebraicGeometry.BigAffineFppf.inclusion B' S hS').map
      ((fgCone hS' sR hcardA hR'mem').π.app i')).left.hom =
    Spec.map (CommRingCat.ofHom (algebraMap ↥i'.unop.1 R')) := rfl

/-- Every finitely generated `R`-subalgebra of `R'` has spectrum in `B'` when `Spec R` does
(helper for `exists_fg_subalgebra_point`). -/
private theorem fg_subalgebra_contains_aux (B' : Stacks.AlgebraicGeometry.BigFppfSite.{u})
    {R R' : Type u} [CommRing R] [CommRing R'] [Algebra R R']
    (hRmem' : B'.Contains (Spec (CommRingCat.of R))) :
    ∀ A : Subalgebra R R', A.FG → B'.Contains (Spec (CommRingCat.of ↥A)) := by
  intro A hA
  apply contains_spec_of_mk_le B' hRmem'
  obtain ⟨t, htfin, ht⟩ := Subalgebra.fg_def.mp hA
  haveI := htfin.fintype
  have htcard : Cardinal.mk ↥t ≤ Cardinal.aleph0 := by
    rw [Cardinal.mk_fintype]
    exact le_of_lt Cardinal.natCast_lt_aleph0
  have h2 := Algebra.cardinalMk_adjoin_le R (s := t)
  rw [ht] at h2
  refine h2.trans ?_
  exact sup_le (sup_le (le_max_right _ _) (htcard.trans (le_max_left _ _))) (le_max_left _ _)

/-- Fac equation for `toCatFiberedInGroupoidsToObj` on a hom-lift (helper). -/
private theorem toBigFppfMap_fac_of_isHomLift_aux
    (B' : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS' : B'.Contains S) (𝒳 : StackOver S)
    {a₁ a₂ : (toCatFiberedInGroupoids B' S hS' 𝒳).val.obj} {δ : a₁ ⟶ a₂}
    {T₁ T₂ : Stacks.AlgebraicGeometry.BigFppfOver B' S hS'} {π : T₁ ⟶ T₂}
    (h₁ : ((toCatFiberedInGroupoidsToObj B' S hS' 𝒳).obj a₁).base = T₁)
    (h₂ : ((toCatFiberedInGroupoidsToObj B' S hS' 𝒳).obj a₂).base = T₂)
    (hlift : (toCatFiberedInGroupoids B' S hS' 𝒳).val.p.IsHomLift π δ) :
    (toBigFppfProj B' S hS' 𝒳).map ((toCatFiberedInGroupoidsToObj B' S hS' 𝒳).map δ) =
      eqToHom ((toBigFppfProj_obj B' S hS' 𝒳
        ((toCatFiberedInGroupoidsToObj B' S hS' 𝒳).obj a₁)).trans h₁) ≫ π ≫
        eqToHom (((toBigFppfProj_obj B' S hS' 𝒳
          ((toCatFiberedInGroupoidsToObj B' S hS' 𝒳).obj a₂)).trans h₂).symm) := by
  have hlift2 : ((toCatFiberedInGroupoidsToObj B' S hS' 𝒳) ⋙
      (toBigFppfProj B' S hS' 𝒳)).IsHomLift π δ :=
    (toCatFiberedInGroupoidsToObj_comp_proj B' S hS' 𝒳).symm ▸ hlift
  haveI := hlift2
  exact CategoryTheory.IsHomLift.fac'
    ((toCatFiberedInGroupoidsToObj B' S hS' 𝒳) ⋙ (toBigFppfProj B' S hS' 𝒳)) π δ

/-- Base of `toCatFiberedInGroupoidsToObj` on a morphism, from its fac equation (helper). -/
private theorem toBigFppfMap_base_of_fac_aux
    (B' : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS' : B'.Contains S) (𝒳 : StackOver S)
    {a₁ a₂ : (toCatFiberedInGroupoids B' S hS' 𝒳).val.obj} {δ : a₁ ⟶ a₂}
    {T₁ T₂ : Stacks.AlgebraicGeometry.BigFppfOver B' S hS'} {π : T₁ ⟶ T₂}
    (h₁ : ((toCatFiberedInGroupoidsToObj B' S hS' 𝒳).obj a₁).base = T₁)
    (h₂ : ((toCatFiberedInGroupoidsToObj B' S hS' 𝒳).obj a₂).base = T₂)
    (hfac : (toBigFppfProj B' S hS' 𝒳).map
        ((toCatFiberedInGroupoidsToObj B' S hS' 𝒳).map δ) =
      eqToHom ((toBigFppfProj_obj B' S hS' 𝒳
        ((toCatFiberedInGroupoidsToObj B' S hS' 𝒳).obj a₁)).trans h₁) ≫ π ≫
        eqToHom (((toBigFppfProj_obj B' S hS' 𝒳
          ((toCatFiberedInGroupoidsToObj B' S hS' 𝒳).obj a₂)).trans h₂).symm)) :
    ((toCatFiberedInGroupoidsToObj B' S hS' 𝒳).map δ).base =
      eqToHom h₁ ≫ π ≫ eqToHom h₂.symm := by
  have h2e : eqToHom (toBigFppfProj_obj B' S hS' 𝒳
        ((toCatFiberedInGroupoidsToObj B' S hS' 𝒳).obj a₁)) ≫
        ((toCatFiberedInGroupoidsToObj B' S hS' 𝒳).map δ).base ≫
        eqToHom (toBigFppfProj_obj B' S hS' 𝒳
          ((toCatFiberedInGroupoidsToObj B' S hS' 𝒳).obj a₂)).symm =
      eqToHom ((toBigFppfProj_obj B' S hS' 𝒳
        ((toCatFiberedInGroupoidsToObj B' S hS' 𝒳).obj a₁)).trans h₁) ≫ π ≫
        eqToHom (((toBigFppfProj_obj B' S hS' 𝒳
          ((toCatFiberedInGroupoidsToObj B' S hS' 𝒳).obj a₂)).trans h₂).symm) :=
    (toBigFppfProj_map B' S hS' 𝒳
      ((toCatFiberedInGroupoidsToObj B' S hS' 𝒳).map δ)).symm.trans hfac
  have h3 := congrArg (fun t => eqToHom (toBigFppfProj_obj B' S hS' 𝒳
        ((toCatFiberedInGroupoidsToObj B' S hS' 𝒳).obj a₁)).symm ≫ t ≫
      eqToHom (toBigFppfProj_obj B' S hS' 𝒳
        ((toCatFiberedInGroupoidsToObj B' S hS' 𝒳).obj a₂))) h2e
  simp only [CategoryTheory.Category.assoc, eqToHom_trans, eqToHom_refl,
    CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id] at h3
  simp only [← CategoryTheory.Category.assoc, eqToHom_trans, eqToHom_refl,
    CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id] at h3
  exact h3

/-- Final fibre-isomorphism assembly for `exists_fg_subalgebra_point` (helper). -/
private theorem fg_point_iso_of_homs_aux
    (B' : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS' : B'.Contains S) (𝒳 : StackOver S)
    (R R' : Type u) [CommRing R] [CommRing R'] [Algebra R R']
    (sR : Spec (CommRingCat.of R) ⟶ S)
    (hcardA : ∀ A : Subalgebra R R', A.FG → B'.Contains (Spec (CommRingCat.of ↥A)))
    (hR'mem' : B'.Contains (Spec (CommRingCat.of R')))
    (i' : (FgSub R R')ᵒᵖ)
    (xUpt : 𝒳.X.toSchPseudofunctor.obj ⟨op (((Stacks.AlgebraicGeometry.BigAffineFppf.inclusion B' S hS').obj (fgCone hS' sR hcardA hR'mem').pt).left.obj)⟩)
    (hxUpt : 𝒳.str xUpt = ((Stacks.AlgebraicGeometry.BigAffineFppf.inclusion B' S hS').obj (fgCone hS' sR hcardA hR'mem').pt).hom.hom)
    (xApt : 𝒳.X.toSchPseudofunctor.obj ⟨op (((Stacks.AlgebraicGeometry.BigAffineFppf.inclusion B' S hS').obj ((fgDiagram hS' sR hcardA).obj i')).left.obj)⟩)
    (hxApt : 𝒳.str xApt = ((Stacks.AlgebraicGeometry.BigAffineFppf.inclusion B' S hS').obj ((fgDiagram hS' sR hcardA).obj i')).hom.hom)
    (x' : 𝒳.X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of R'))⟩)
    (hx'str : 𝒳.str x' = Spec.map (CommRingCat.ofHom (algebraMap R R')) ≫ sR)
    (δobj : ToBigFppfHom ⟨⟨(Stacks.AlgebraicGeometry.BigAffineFppf.inclusion B' S hS').obj (fgCone hS' sR hcardA hR'mem').pt, xUpt⟩, hxUpt⟩ ⟨⟨(Stacks.AlgebraicGeometry.BigAffineFppf.inclusion B' S hS').obj ((fgDiagram hS' sR hcardA).obj i'), xApt⟩, hxApt⟩)
    (βobj : ToBigFppfHom ⟨⟨(Stacks.AlgebraicGeometry.BigAffineFppf.inclusion B' S hS').obj (fgCone hS' sR hcardA hR'mem').pt, xUpt⟩, hxUpt⟩ ⟨⟨Stacks.AlgebraicGeometry.siteObject B' S hS' hR'mem' (Spec.map (CommRingCat.ofHom (algebraMap R R')) ≫ sR), x'⟩, hx'str⟩)
    (hδbase : δobj.base = (Stacks.AlgebraicGeometry.BigAffineFppf.inclusion B' S hS').map ((fgCone hS' sR hcardA hR'mem').π.app i'))
    (hβbase : βobj.base = 𝟙 (Stacks.AlgebraicGeometry.siteObject B' S hS' hR'mem' (Spec.map (CommRingCat.ofHom (algebraMap R R')) ≫ sR))) :
    ∃ (A : Subalgebra R R') (_ : A.FG)
      (xA : 𝒳.X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of ↥A))⟩),
      𝒳.str xA = Spec.map (CommRingCat.ofHom (algebraMap R ↥A)) ≫ sR ∧
      Nonempty ((𝒳.X.toSchPseudofunctor.map
          (Spec.map (CommRingCat.ofHom (algebraMap ↥A R'))).op.toLoc).toFunctor.obj xA ≅ x') := by
  have hδhom : δobj.base.left.hom =
      Spec.map (CommRingCat.ofHom (algebraMap ↥i'.unop.1 R')) := by
    rw [hδbase]
    exact fgCone_map_left_hom hS' sR hcardA hR'mem' i'
  have hβhom : βobj.base.left.hom = 𝟙 (Spec (CommRingCat.of R')) :=
    congrArg (fun f => f.left.hom) hβbase
  obtain ⟨δiso⟩ := fiber_iso_of_toBigFppfHom δobj
  obtain ⟨βiso⟩ := fiber_iso_of_toBigFppfHom βobj
  have hmidIso : (𝒳.X.toSchPseudofunctor.map
      (𝟙 (Spec (CommRingCat.of R'))).op.toLoc).toFunctor.obj x' ≅ x' :=
    { hom := (𝒳.X.toSchPseudofunctor.mapId (⟨op (Spec (CommRingCat.of R'))⟩)).hom.toNatTrans.app x'
      inv := (𝒳.X.toSchPseudofunctor.mapId (⟨op (Spec (CommRingCat.of R'))⟩)).inv.toNatTrans.app x'
      hom_inv_id := by simp [← CategoryTheory.NatTrans.comp_app]
      inv_hom_id := by simp [← CategoryTheory.NatTrans.comp_app] }
  refine ⟨i'.unop.1, i'.unop.2, xApt, hxApt, ⟨?_⟩⟩
  exact (δiso.trans (eqToIso (congrArg (fun f =>
    (𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj xApt) hδhom))).symm.trans
    ((βiso.trans (eqToIso (congrArg (fun f =>
      (𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj x') hβhom))).trans
      hmidIso)

/-- **Point descent along finitely generated subalgebras.** A point of `𝒳` over `Spec R'`
descends to `Spec A` for a finitely generated `R`-subalgebra `A ⊆ R'`, by Stacks 06CU limit
preservation on objects of the structure morphism (StacksFrontier 0CMX), applied to the diagram
of spectra of finitely generated subalgebras. -/
private theorem exists_fg_subalgebra_point
    (B' : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS' : B'.Contains S) [IsLocallyNoetherian S]
    (𝒳 : StackOver S) (h𝒳 : IsAlgebraicStack 𝒳.X)
    (hA' : ∃ (A : SmoothAtlas 𝒳.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B'.Contains A.U ∧ B'.Contains π.U)
    (hft : dmFiniteTypeProperStacks.IsFiniteTypeStack 𝒳)
    (R : Type u) [CommRing R] [IsDomain R]
    (R' : Type u) [CommRing R'] [IsDomain R'] [Algebra R R']
    (sR : Spec (CommRingCat.of R) ⟶ S)
    (hRmem' : B'.Contains (Spec (CommRingCat.of R)))
    (hR'mem' : B'.Contains (Spec (CommRingCat.of R')))
    (x' : 𝒳.X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of R'))⟩)
    (hx'str : 𝒳.str x' = Spec.map (CommRingCat.ofHom (algebraMap R R')) ≫ sR) :
    ∃ (A : Subalgebra R R') (_ : A.FG)
      (xA : 𝒳.X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of ↥A))⟩),
      𝒳.str xA = Spec.map (CommRingCat.ofHom (algebraMap R ↥A)) ≫ sR ∧
      Nonempty ((𝒳.X.toSchPseudofunctor.map
          (Spec.map (CommRingCat.ofHom (algebraMap ↥A R'))).op.toLoc).toFunctor.obj xA ≅ x') := by
    classical
    have hcardA : ∀ A : Subalgebra R R', A.FG → B'.Contains (Spec (CommRingCat.of ↥A)) :=
      fg_subalgebra_contains_aux B' hRmem'
    let Fg := {A : Subalgebra R R' // A.FG}
    haveI : IsDirectedOrder Fg :=
      ⟨fun B C => ⟨⟨B.1 ⊔ C.1, Subalgebra.FG.sup B.2 C.2⟩,
        (le_sup_left : B.1 ≤ B.1 ⊔ C.1), (le_sup_right : C.1 ≤ B.1 ⊔ C.1)⟩⟩
    haveI : Nonempty Fg := ⟨⟨⊥, Subalgebra.fg_bot⟩⟩
    haveI : IsCofiltered Fgᵒᵖ := inferInstance
    let D' := fgDiagram hS' sR hcardA
    let c' := fgCone hS' sR hcardA hR'mem'
    have hlim : CategoryTheory.Limits.IsLimit ((Stacks.AlgebraicGeometry.BigAffineFppf.toScheme B' S hS').mapCone c') := isLimit_fgCone hS' sR hcardA hR'mem'
    let YB : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, u} B' S hS' :=
      ⟨toCatFiberedInGroupoids B' S hS' 𝒳,
        isAlgebraicStack_toCatFiberedInGroupoids.{u, u} B' S hS' 𝒳 h𝒳 hA'⟩
    have hYBdef : YB = ⟨toCatFiberedInGroupoids B' S hS' 𝒳,
        isAlgebraicStack_toCatFiberedInGroupoids.{u, u} B' S hS' 𝒳 h𝒳 hA'⟩ := rfl
    have hYBeq : YB = toAlgebraicStack.{u, u} B' S hS' 𝒳 h𝒳 hA' := by
      rw [hYBdef, toAlgebraicStack_eq]
    have hf : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsLocallyOfFinitePresentation.{u, u}
        B' S hS' (Stacks.AlgebraicGeometry.Stack.structureMorphism B' S hS' YB) := by
      rw [hYBeq]
      exact isLocallyOfFinitePresentation_structureMorphism_toAlgebraicStack.{u, u}
        B' S hS' 𝒳 h𝒳 hA' hft
    have hLP := Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.isLimitPreservingOnObjects_of_isLocallyOfFinitePresentation
      B' S hS' (Stacks.AlgebraicGeometry.Stack.structureMorphism B' S hS' YB) hf
    let R'obj' : Stacks.AlgebraicGeometry.BigFppfOver B' S hS' :=
      Stacks.AlgebraicGeometry.siteObject B' S hS' hR'mem' (Spec.map (CommRingCat.ofHom (algebraMap R R')) ≫ sR)
    let Zobj : ToBigFppfObj B' S hS' 𝒳 := ⟨⟨R'obj', x'⟩, hx'str⟩
    let Ztotal := toCatFiberedInGroupoidsObj B' S hS' Zobj
    have hpZ : YB.val.val.p.obj Ztotal = R'obj' :=
      toCatFiberedInGroupoids_p_obj B' S hS' Zobj
    let i0 : (FgSub R R')ᵒᵖ := op ⟨⊥, Subalgebra.fg_bot⟩
    let botObj' : Stacks.AlgebraicGeometry.BigFppfOver B' S hS' :=
      Stacks.AlgebraicGeometry.siteObject B' S hS' (hcardA ⊥ Subalgebra.fg_bot)
        (Spec.map (CommRingCat.ofHom (algebraMap R ↥(⊥ : Subalgebra R R'))) ≫ sR)
    let π0 : R'obj' ⟶ botObj' := (c'.π.app i0).hom
    let fcat := (Stacks.AlgebraicGeometry.Stack.structureMorphism B' S hS' YB).hom
    let FZ := fcat.hom.toFunctor.obj Ztotal
    have hpF : (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B' S hS'
        (Over.mk (𝟙 (B'.obj hS')))).val.p.obj FZ = R'obj' := by
      have h := congrArg (fun F : YB.val.val.obj ⥤ Stacks.AlgebraicGeometry.BigFppfOver B' S hS' =>
        F.obj Ztotal) fcat.hom.w
      simp only [CategoryTheory.Functor.comp_obj] at h
      exact h.trans hpZ
    let yval : CategoryTheory.Over (Over.mk (𝟙 (B'.obj hS'))) :=
      Over.mk (Over.homMk botObj'.hom (by simp))
    let γ : FZ ⟶ yval :=
      Over.homMk (eqToHom hpF ≫ π0) (Limits.IsTerminal.hom_ext Over.mkIdTerminal _ _)
    have hγ : (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B' S hS' (Over.mk (𝟙 (B'.obj hS')))).val.p.IsStronglyCartesian π0 γ :=
      isStronglyCartesian_aux hS' hpF rfl
    let hy : (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B' S hS'
        (Over.mk (𝟙 (B'.obj hS')))).val.p.Fiber ((Stacks.AlgebraicGeometry.BigAffineFppf.inclusion B' S hS').obj (D'.obj i0)) := ⟨yval, rfl⟩
    let hx : YB.val.val.p.Fiber ((Stacks.AlgebraicGeometry.BigAffineFppf.inclusion B' S hS').obj c'.pt) := ⟨Ztotal, hpZ⟩
    have hLPout := hLP (FgSub R R')ᵒᵖ D' c' (isLimit_fgCone hS' sR hcardA hR'mem') i0 hy hx γ hγ
    refine Exists.elim hLPout (fun i' hrest => ?_)
    · obtain ⟨j, xA, xU, δ, β, γ', hδ, hβlift, hβiso, hγ', hfac⟩ := hrest
      set XUobj : ToBigFppfObj B' S hS' 𝒳 :=
        (toCatFiberedInGroupoidsToObj B' S hS' 𝒳).obj xU.1 with hXUdef
      set XAobj : ToBigFppfObj B' S hS' 𝒳 :=
        (toCatFiberedInGroupoidsToObj B' S hS' 𝒳).obj xA.1 with hXAdef
      have hpXU : (toCatFiberedInGroupoids B' S hS' 𝒳).val.p.obj xU.1 =
          (Stacks.AlgebraicGeometry.BigAffineFppf.inclusion B' S hS').obj c'.pt := xU.2
      have hpXA : (toCatFiberedInGroupoids B' S hS' 𝒳).val.p.obj xA.1 =
          (Stacks.AlgebraicGeometry.BigAffineFppf.inclusion B' S hS').obj (D'.obj i') := xA.2
      have hXUbase : XUobj.base =
          (Stacks.AlgebraicGeometry.BigAffineFppf.inclusion B' S hS').obj c'.pt := by
        have h := congrArg (fun F => F.obj xU.1)
          (toCatFiberedInGroupoidsToObj_comp_proj B' S hS' 𝒳)
        simp only [CategoryTheory.Functor.comp_obj, toBigFppfProj_obj] at h
        exact h.trans hpXU
      have hXAbase : XAobj.base =
          (Stacks.AlgebraicGeometry.BigAffineFppf.inclusion B' S hS').obj (D'.obj i') := by
        have h := congrArg (fun F => F.obj xA.1)
          (toCatFiberedInGroupoidsToObj_comp_proj B' S hS' 𝒳)
        simp only [CategoryTheory.Functor.comp_obj, toBigFppfProj_obj] at h
        exact h.trans hpXA
      obtain ⟨⟨bU, xUpt⟩, hxUpt⟩ := XUobj
      obtain ⟨⟨bA, xApt⟩, hxApt⟩ := XAobj
      have hbU : bU = (Stacks.AlgebraicGeometry.BigAffineFppf.inclusion B' S hS').obj c'.pt := hXUbase
      have hbA : bA = (Stacks.AlgebraicGeometry.BigAffineFppf.inclusion B' S hS').obj (D'.obj i') := hXAbase
      subst hbU
      subst hbA
      have hXUbase' : ((toCatFiberedInGroupoidsToObj B' S hS' 𝒳).obj xU.1).base =
          (Stacks.AlgebraicGeometry.BigAffineFppf.inclusion B' S hS').obj c'.pt := by
        rw [← hXUdef]
      have hXAbase' : ((toCatFiberedInGroupoidsToObj B' S hS' 𝒳).obj xA.1).base =
          (Stacks.AlgebraicGeometry.BigAffineFppf.inclusion B' S hS').obj (D'.obj i') := by
        rw [← hXAdef]
      have hzbase : ((toCatFiberedInGroupoidsToObj B' S hS' 𝒳).obj Ztotal).base =
          (Stacks.AlgebraicGeometry.BigAffineFppf.inclusion B' S hS').obj c'.pt := by
        rw [toCatFiberedInGroupoidsToObj_obj]
        rfl
      haveI := hδ
      let δobj : ToBigFppfHom ⟨⟨(Stacks.AlgebraicGeometry.BigAffineFppf.inclusion B' S hS').obj c'.pt, xUpt⟩, hxUpt⟩
          ⟨⟨(Stacks.AlgebraicGeometry.BigAffineFppf.inclusion B' S hS').obj (D'.obj i'), xApt⟩, hxApt⟩ :=
        eqToHom hXUdef ≫ (toCatFiberedInGroupoidsToObj B' S hS' 𝒳).map δ ≫ eqToHom hXAdef.symm
      have hliftδ : (toCatFiberedInGroupoids B' S hS' 𝒳).val.p.IsHomLift
          ((Stacks.AlgebraicGeometry.BigAffineFppf.inclusion B' S hS').map (c'.π.app i')) δ := inferInstance
      have hδfac := toBigFppfMap_fac_of_isHomLift_aux B' S hS' 𝒳 hXUbase' hXAbase' hliftδ
      have hδbase0 : ((toCatFiberedInGroupoidsToObj B' S hS' 𝒳).map δ).base =
          eqToHom hXUbase' ≫
            ((Stacks.AlgebraicGeometry.BigAffineFppf.inclusion B' S hS').map (c'.π.app i')) ≫
            eqToHom hXAbase'.symm :=
        toBigFppfMap_base_of_fac_aux B' S hS' 𝒳 hXUbase' hXAbase' hδfac
      have hbase_eqToHom : ∀ {a b : ToBigFppfObj B' S hS' 𝒳} (h : a = b),
          (eqToHom h).base = eqToHom (congrArg (·.base) h) := fun h => by cases h; rfl
      have hδbase : δobj.base =
          (Stacks.AlgebraicGeometry.BigAffineFppf.inclusion B' S hS').map (c'.π.app i') := by
        show (eqToHom hXUdef ≫ (toCatFiberedInGroupoidsToObj B' S hS' 𝒳).map δ ≫
          eqToHom hXAdef.symm).base = _
        rw [show (eqToHom hXUdef ≫ (toCatFiberedInGroupoidsToObj B' S hS' 𝒳).map δ ≫
              eqToHom hXAdef.symm).base =
            (eqToHom hXUdef).base ≫ ((toCatFiberedInGroupoidsToObj B' S hS' 𝒳).map δ).base ≫
              (eqToHom hXAdef.symm).base from rfl]
        simp only [hbase_eqToHom, hδbase0, CategoryTheory.Category.assoc, eqToHom_trans, eqToHom_refl,
          CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id]
        simp only [← CategoryTheory.Category.assoc, eqToHom_trans, eqToHom_refl,
          CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id]
      let βobj : ToBigFppfHom ⟨⟨(Stacks.AlgebraicGeometry.BigAffineFppf.inclusion B' S hS').obj c'.pt, xUpt⟩, hxUpt⟩
          Zobj :=
        eqToHom hXUdef ≫ (toCatFiberedInGroupoidsToObj B' S hS' 𝒳).map β ≫
          eqToHom (toCatFiberedInGroupoidsToObj_obj B' S hS' Zobj)
      have hliftβ : (toCatFiberedInGroupoids B' S hS' 𝒳).val.p.IsHomLift
          (𝟙 ((Stacks.AlgebraicGeometry.BigAffineFppf.inclusion B' S hS').obj c'.pt)) β := hβlift
      have hβfac := toBigFppfMap_fac_of_isHomLift_aux B' S hS' 𝒳 hXUbase' hzbase hliftβ
      have hβbase0 : ((toCatFiberedInGroupoidsToObj B' S hS' 𝒳).map β).base =
          eqToHom hXUbase' ≫
            (𝟙 ((Stacks.AlgebraicGeometry.BigAffineFppf.inclusion B' S hS').obj c'.pt)) ≫
            eqToHom hzbase.symm :=
        toBigFppfMap_base_of_fac_aux B' S hS' 𝒳 hXUbase' hzbase hβfac
      have hid : ∀ {T : Stacks.AlgebraicGeometry.BigFppfOver B' S hS'} (p : T = T), eqToHom p = 𝟙 T := fun p => rfl
      have hβbase : βobj.base =
          𝟙 ((Stacks.AlgebraicGeometry.BigAffineFppf.inclusion B' S hS').obj c'.pt) := by
        show (eqToHom hXUdef ≫ (toCatFiberedInGroupoidsToObj B' S hS' 𝒳).map β ≫
          eqToHom (toCatFiberedInGroupoidsToObj_obj B' S hS' Zobj)).base = _
        rw [show (eqToHom hXUdef ≫ (toCatFiberedInGroupoidsToObj B' S hS' 𝒳).map β ≫
              eqToHom (toCatFiberedInGroupoidsToObj_obj B' S hS' Zobj)).base =
            (eqToHom hXUdef).base ≫ ((toCatFiberedInGroupoidsToObj B' S hS' 𝒳).map β).base ≫
              (eqToHom (toCatFiberedInGroupoidsToObj_obj B' S hS' Zobj)).base from rfl]
        simp only [hbase_eqToHom, hβbase0, CategoryTheory.Category.assoc, eqToHom_trans, eqToHom_refl,
          CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id]
        exact hid _
      have hβbase' : βobj.base =
          𝟙 (Stacks.AlgebraicGeometry.siteObject B' S hS' hR'mem' (Spec.map (CommRingCat.ofHom (algebraMap R R')) ≫ sR)) :=
        hβbase
      exact fg_point_iso_of_homs_aux B' S hS' 𝒳 R R' sR hcardA hR'mem' i'
        xUpt hxUpt xApt hxApt x' hx'str δobj βobj hδbase hβbase'

/-- Read affine stage descent of vertical morphisms as descent of an unmarked
isomorphism after enlarging an intermediate field. No algebraicity is required here;
the hypothesis is the library's categorical descent condition. -/
private theorem small_field_iso_of_descentHom
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (𝒳 : StackOver S)
    (K K' : Type u) [Field K] [Field K'] [Algebra K K']
    (F : IntermediateField K K')
    (hFmem : B.Contains (Spec (CommRingCat.of ↥F)))
    (hK'mem : B.Contains (Spec (CommRingCat.of K')))
    (y z : 𝒳.X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of ↥F))⟩)
    (hstr : 𝒳.str y = 𝒳.str z)
    (hiso : Nonempty ((𝒳.X.toSchPseudofunctor.map
        (Spec.map (CommRingCat.ofHom (algebraMap ↥F K'))).op.toLoc).toFunctor.obj y ≅
      (𝒳.X.toSchPseudofunctor.map
        (Spec.map (CommRingCat.ofHom (algebraMap ↥F K'))).op.toLoc).toFunctor.obj z))
    (hHom : Stacks.Deformation.Artin.DescentHom (toBigFppfProj B S hS 𝒳)
      ((fgDiagram hS (𝒳.str y) (fg_subalgebra_contains_aux B hFmem)) ⋙
        Stacks.AlgebraicGeometry.BigAffineFppf.inclusion B S hS)
      ((Stacks.AlgebraicGeometry.BigAffineFppf.inclusion B S hS).mapCone
        (fgCone hS (𝒳.str y) (fg_subalgebra_contains_aux B hFmem) hK'mem))) :
    ∃ (E : IntermediateField K K') (hFE : F ≤ E),
      Cardinal.mk ↥E ≤ max Cardinal.aleph0 (Cardinal.mk ↥F) ∧
      Nonempty ((𝒳.X.toSchPseudofunctor.map
          (Spec.map (CommRingCat.ofHom (IntermediateField.inclusion hFE).toRingHom)).op.toLoc).toFunctor.obj y ≅
        (𝒳.X.toSchPseudofunctor.map
          (Spec.map (CommRingCat.ofHom (IntermediateField.inclusion hFE).toRingHom)).op.toLoc).toFunctor.obj z) := by
  classical
  have isoComp : ∀ {T₁ T₂ T₃ : Type u} [CommRing T₁] [CommRing T₂] [CommRing T₃]
      (φ₁ : T₁ →+* T₂) (ψ : T₂ →+* T₃)
      (y : 𝒳.X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of T₁))⟩),
      Nonempty ((𝒳.X.toSchPseudofunctor.map
          (Spec.map (CommRingCat.ofHom ψ)).op.toLoc).toFunctor.obj
        ((𝒳.X.toSchPseudofunctor.map (Spec.map (CommRingCat.ofHom φ₁)).op.toLoc).toFunctor.obj y) ≅
        (𝒳.X.toSchPseudofunctor.map
          (Spec.map (CommRingCat.ofHom (ψ.comp φ₁))).op.toLoc).toFunctor.obj y) := by
    intro T₁ T₂ T₃ _ _ _ φ₁ ψ y
    refine ⟨(asIso ((𝒳.X.toSchPseudofunctor.mapComp (Spec.map (CommRingCat.ofHom φ₁)).op.toLoc (Spec.map (CommRingCat.ofHom ψ)).op.toLoc).hom.toNatTrans.app y)).symm.trans
      (eqToIso (congrArg (fun g : (⟨op (Spec (CommRingCat.of T₁))⟩ ⟶ ⟨op (Spec (CommRingCat.of T₃))⟩) => (𝒳.X.toSchPseudofunctor.map g).toFunctor.obj y)
        (show (Spec.map (CommRingCat.ofHom φ₁)).op.toLoc ≫ (Spec.map (CommRingCat.ofHom ψ)).op.toLoc =
          (Spec.map (CommRingCat.ofHom (ψ.comp φ₁))).op.toLoc from by
          simp only [← Quiver.Hom.comp_toLoc, ← CategoryTheory.op_comp, ← AlgebraicGeometry.Spec.map_comp,
            CommRingCat.ofHom_comp])))⟩
  obtain ⟨A, hAFG, ⟨eA⟩⟩ : ∃ (A : Subalgebra ↥F K'), A.FG ∧
      Nonempty ((𝒳.X.toSchPseudofunctor.map
          (Spec.map (CommRingCat.ofHom (algebraMap ↥F ↥A))).op.toLoc).toFunctor.obj y ≅
        (𝒳.X.toSchPseudofunctor.map
          (Spec.map (CommRingCat.ofHom (algebraMap ↥F ↥A))).op.toLoc).toFunctor.obj z) := by
    have hstrmap : ∀ {T₁ T₂ : Scheme.{u}} (θ : T₁ ⟶ T₂)
        (y : 𝒳.X.toSchPseudofunctor.obj ⟨op T₂⟩),
        𝒳.str ((𝒳.X.toSchPseudofunctor.map θ.op.toLoc).toFunctor.obj y) = θ ≫ 𝒳.str y := by
      intro T₁ T₂ θ y
      have heq : (𝒳.toBase.app ⟨op T₁⟩).toFunctor.obj
          ((𝒳.X.toSchPseudofunctor.map θ.op.toLoc).toFunctor.obj y) =
          ((schemeStack S).toSchPseudofunctor.map θ.op.toLoc).toFunctor.obj
            ((𝒳.toBase.app ⟨op T₂⟩).toFunctor.obj y) :=
        by exact congrArg ULift.up (congrArg Discrete.mk ((𝒳.toBase.naturality θ.op.toLoc).hom.toNatTrans.app y).eq)
      show pt (yoneda.obj S) ((𝒳.toBase.app ⟨op T₁⟩).toFunctor.obj
        ((𝒳.X.toSchPseudofunctor.map θ.op.toLoc).toFunctor.obj y)) = θ ≫ 𝒳.str y
      rw [heq]
      rfl
    let hcardA := fg_subalgebra_contains_aux B (R' := K') hFmem
    let D := fgDiagram hS (𝒳.str y) hcardA
    let c := fgCone hS (𝒳.str y) hcardA hK'mem
    let inc := Stacks.AlgebraicGeometry.BigAffineFppf.inclusion B S hS
    let i0 : (FgSub ↥F K')ᵒᵖ := op ⟨⊥, Subalgebra.fg_bot⟩
    let T0 := inc.obj (D.obj i0)
    let TU := inc.obj c.pt
    let y0 := (𝒳.X.toSchPseudofunctor.map
      (Spec.map (CommRingCat.ofHom (algebraMap ↥F ↥(⊥ : Subalgebra ↥F K')))).op.toLoc).toFunctor.obj y
    let z0 := (𝒳.X.toSchPseudofunctor.map
      (Spec.map (CommRingCat.ofHom (algebraMap ↥F ↥(⊥ : Subalgebra ↥F K')))).op.toLoc).toFunctor.obj z
    let yU := (𝒳.X.toSchPseudofunctor.map
      (Spec.map (CommRingCat.ofHom (algebraMap ↥F K'))).op.toLoc).toFunctor.obj y
    let zU := (𝒳.X.toSchPseudofunctor.map
      (Spec.map (CommRingCat.ofHom (algebraMap ↥F K'))).op.toLoc).toFunctor.obj z
    have hy0 : 𝒳.str y0 = T0.hom.hom := hstrmap _ y
    have hz0 : 𝒳.str z0 = T0.hom.hom := by
      rw [show 𝒳.str z0 = _ from hstrmap _ z, ← hstr]
      rfl
    have hyU : 𝒳.str yU = TU.hom.hom := hstrmap _ y
    have hzU : 𝒳.str zU = TU.hom.hom := by
      rw [show 𝒳.str zU = _ from hstrmap _ z, ← hstr]
      rfl
    let Y0 : ToBigFppfObj B S hS 𝒳 := ⟨⟨T0, y0⟩, hy0⟩
    let Z0 : ToBigFppfObj B S hS 𝒳 := ⟨⟨T0, z0⟩, hz0⟩
    let YU : ToBigFppfObj B S hS 𝒳 := ⟨⟨TU, yU⟩, hyU⟩
    let ZU : ToBigFppfObj B S hS 𝒳 := ⟨⟨TU, zU⟩, hzU⟩
    obtain ⟨ey0⟩ := isoComp (algebraMap ↥F ↥(⊥ : Subalgebra ↥F K'))
      (algebraMap ↥(⊥ : Subalgebra ↥F K') K') y
    obtain ⟨ez0⟩ := isoComp (algebraMap ↥F ↥(⊥ : Subalgebra ↥F K'))
      (algebraMap ↥(⊥ : Subalgebra ↥F K') K') z
    have hc0 : (algebraMap ↥(⊥ : Subalgebra ↥F K') K').comp
        (algebraMap ↥F ↥(⊥ : Subalgebra ↥F K')) = algebraMap ↥F K' := by
      ext f
      rfl
    rw [hc0] at ey0 ez0
    let δy : ToBigFppfHom YU Y0 :=
      ⟨inc.map (c.π.app i0), by
        change yU ⟶ (𝒳.X.toSchPseudofunctor.map
          (inc.map (c.π.app i0)).left.hom.op.toLoc).toFunctor.obj y0
        rw [fgCone_map_left_hom hS (𝒳.str y) hcardA hK'mem i0]
        exact ey0.inv⟩
    let δz : ToBigFppfHom ZU Z0 :=
      ⟨inc.map (c.π.app i0), by
        change zU ⟶ (𝒳.X.toSchPseudofunctor.map
          (inc.map (c.π.app i0)).left.hom.op.toLoc).toFunctor.obj z0
        rw [fgCone_map_left_hom hS (𝒳.str y) hcardA hK'mem i0]
        exact ez0.inv⟩
    let α : ToBigFppfHom YU ZU :=
      ⟨𝟙 TU, hiso.some.hom ≫
        (𝒳.X.toSchPseudofunctor.mapId ⟨op (Spec (CommRingCat.of K'))⟩).inv.toNatTrans.app zU⟩
    have hδy : (toBigFppfProj B S hS 𝒳).IsHomLift (inc.map (c.π.app i0)) δy := by
      rw [toBigFppfProj_def]
      exact IsHomLift.of_fac' _ _ _ rfl rfl (by
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        rfl)
    have hδz : (toBigFppfProj B S hS 𝒳).IsHomLift (inc.map (c.π.app i0)) δz := by
      rw [toBigFppfProj_def]
      exact IsHomLift.of_fac' _ _ _ rfl rfl (by
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        rfl)
    have hα : (toBigFppfProj B S hS 𝒳).IsHomLift (𝟙 TU) α := by
      rw [toBigFppfProj_def]
      exact IsHomLift.of_fac' _ _ _ rfl rfl (by
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        rfl)
    obtain ⟨k, σ, b₁, b₂, d₁, d₂, eps, m, hd₁, hd₂, heps, hm, -⟩ :=
      hHom i0
        ⟨Y0, toBigFppfProj_obj B S hS 𝒳 Y0⟩
        ⟨Z0, toBigFppfProj_obj B S hS 𝒳 Z0⟩
        ⟨YU, toBigFppfProj_obj B S hS 𝒳 YU⟩
        ⟨ZU, toBigFppfProj_obj B S hS 𝒳 ZU⟩ δy δz hδy hδz α hα
    have hb₁ : b₁.val.base = inc.obj (D.obj k) :=
      (toBigFppfProj_obj B S hS 𝒳 b₁.val).symm.trans b₁.property
    have hb₂ : b₂.val.base = inc.obj (D.obj k) :=
      (toBigFppfProj_obj B S hS 𝒳 b₂.val).symm.trans b₂.property
    rcases b₁ with ⟨⟨⟨T₁, x₁⟩, hx₁⟩, hp₁⟩
    rcases b₂ with ⟨⟨⟨T₂, x₂⟩, hx₂⟩, hp₂⟩
    dsimp only at hb₁ hb₂
    subst T₁
    subst T₂
    have hd₁base : d₁.base = inc.map (D.map σ) := by
      haveI : (toBigFppfProj B S hS 𝒳).IsHomLift (inc.map (D.map σ)) d₁ := by
        simpa only [Functor.comp_obj, Functor.comp_map] using hd₁
      have h := IsHomLift.fac' (toBigFppfProj B S hS 𝒳) (inc.map (D.map σ)) d₁
      rw [toBigFppfProj_map] at h
      have h' := congrArg (fun t =>
        eqToHom (toBigFppfProj_obj B S hS 𝒳 ⟨⟨inc.obj (D.obj k), x₁⟩, hx₁⟩).symm ≫ t ≫
          eqToHom (toBigFppfProj_obj B S hS 𝒳 Y0)) h
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id] at h'
      simp only [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id] at h'
      exact h'
    have hd₂base : d₂.base = inc.map (D.map σ) := by
      haveI : (toBigFppfProj B S hS 𝒳).IsHomLift (inc.map (D.map σ)) d₂ := by
        simpa only [Functor.comp_obj, Functor.comp_map] using hd₂
      have h := IsHomLift.fac' (toBigFppfProj B S hS 𝒳) (inc.map (D.map σ)) d₂
      rw [toBigFppfProj_map] at h
      have h' := congrArg (fun t =>
        eqToHom (toBigFppfProj_obj B S hS 𝒳 ⟨⟨inc.obj (D.obj k), x₂⟩, hx₂⟩).symm ≫ t ≫
          eqToHom (toBigFppfProj_obj B S hS 𝒳 Z0)) h
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id] at h'
      simp only [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id] at h'
      exact h'
    have hmbase : m.base = 𝟙 (inc.obj (D.obj k)) := by
      haveI : (toBigFppfProj B S hS 𝒳).IsHomLift (𝟙 (inc.obj (D.obj k))) m := by
        simpa only [Functor.comp_obj, Functor.comp_map] using hm
      have h := IsHomLift.fac' (toBigFppfProj B S hS 𝒳) (𝟙 (inc.obj (D.obj k))) m
      rw [toBigFppfProj_map] at h
      have h' := congrArg (fun t =>
        eqToHom (toBigFppfProj_obj B S hS 𝒳 ⟨⟨inc.obj (D.obj k), x₁⟩, hx₁⟩).symm ≫ t ≫
          eqToHom (toBigFppfProj_obj B S hS 𝒳 ⟨⟨inc.obj (D.obj k), x₂⟩, hx₂⟩)) h
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id] at h'
      simp only [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id] at h'
      exact h'
    have hmap : (inc.map (D.map σ)).left.hom =
        Spec.map (CommRingCat.ofHom
          (Subalgebra.inclusion (leOfHom σ.unop)).toRingHom) := rfl
    obtain ⟨e₁⟩ := fiber_iso_of_toBigFppfHom d₁
    obtain ⟨e₂⟩ := fiber_iso_of_toBigFppfHom d₂
    obtain ⟨em⟩ := fiber_iso_of_toBigFppfHom m
    rw [hd₁base, hmap] at e₁
    rw [hd₂base, hmap] at e₂
    rw [hmbase] at em
    let eid : (𝒳.X.toSchPseudofunctor.map
        (𝟙 (Spec (CommRingCat.of ↥k.unop.1))).op.toLoc).toFunctor.obj x₂ ≅ x₂ :=
      (Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId
        ⟨op (Spec (CommRingCat.of ↥k.unop.1))⟩)).app x₂
    obtain ⟨ey⟩ := isoComp (algebraMap ↥F ↥(⊥ : Subalgebra ↥F K'))
      (Subalgebra.inclusion (leOfHom σ.unop)).toRingHom y
    obtain ⟨ez⟩ := isoComp (algebraMap ↥F ↥(⊥ : Subalgebra ↥F K'))
      (Subalgebra.inclusion (leOfHom σ.unop)).toRingHom z
    have hc : (Subalgebra.inclusion (leOfHom σ.unop)).toRingHom.comp
        (algebraMap ↥F ↥(⊥ : Subalgebra ↥F K')) = algebraMap ↥F ↥k.unop.1 := by
      ext f
      rfl
    rw [hc] at ey ez
    exact ⟨k.unop.1, k.unop.2, ⟨(e₁.trans ey).symm.trans ((em.trans eid).trans (e₂.trans ez))⟩⟩
  obtain ⟨t, htfin, ht⟩ := Subalgebra.fg_def.mp hAFG
  let G : IntermediateField ↥F K' := IntermediateField.adjoin ↥F ↑t
  let E : IntermediateField K K' := G.restrictScalars K
  have hFE : F ≤ E := by
    intro f hf
    exact G.algebraMap_mem ⟨f, hf⟩
  have hAE : ∀ a : ↥A, a.val ∈ E := by
    intro a
    have ha : ∀ k ∈ Algebra.adjoin ↥F ↑t, k ∈ G := by
      intro k hk
      induction hk using Algebra.adjoin_induction with
      | mem k hk => exact IntermediateField.subset_adjoin ↥F _ hk
      | algebraMap f => exact G.algebraMap_mem f
      | add k l _ _ hk hl => exact G.add_mem hk hl
      | mul k l _ _ hk hl => exact G.mul_mem hk hl
    exact ha a.val (ht.symm ▸ a.property)
  let ψ : ↥A →+* ↥E :=
    { toFun := fun a => ⟨a.val, hAE a⟩
      map_one' := rfl
      map_mul' := fun a b => rfl
      map_zero' := rfl
      map_add' := fun a b => rfl }
  have hψ : ψ.comp (algebraMap ↥F ↥A) = (IntermediateField.inclusion hFE).toRingHom := by
    ext f
    rfl
  have htcard : Cardinal.mk ↥t ≤ Cardinal.aleph0 := by
    haveI : Finite ↥t := htfin
    exact Cardinal.mk_le_aleph0
  have hsize : Cardinal.mk ↥E ≤ max Cardinal.aleph0 (Cardinal.mk ↥F) := by
    exact (IntermediateField.cardinalMk_adjoin_le ↥F ↑t).trans
      (max_le (max_le (le_max_right _ _) (htcard.trans (le_max_left _ _)))
        (le_max_left _ _))
  obtain ⟨ey⟩ := isoComp (algebraMap ↥F ↥A) ψ y
  obtain ⟨ez⟩ := isoComp (algebraMap ↥F ↥A) ψ z
  rw [hψ] at ey ez
  exact ⟨E, hFE, hsize, ⟨ey.symm.trans (((𝒳.X.toSchPseudofunctor.map
    (Spec.map (CommRingCat.ofHom ψ)).op.toLoc).toFunctor.mapIso eA).trans ez)⟩⟩

/-- Isomorphic points over a field extension become isomorphic over a small intermediate
field containing their field of definition. The field is enlarged to include the isomorphism;
there is no assertion of descent to the original field. -/
private theorem exists_small_field_iso
    (S : Scheme.{u}) [IsLocallyNoetherian S] (𝒳 : StackOver S)
    (hft : dmFiniteTypeProperStacks.IsFiniteTypeStack 𝒳)
    (K K' : Type u) [Field K] [Field K'] [Algebra K K']
    (F : IntermediateField K K')
    (y z : 𝒳.X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of ↥F))⟩)
    (hstr : 𝒳.str y = 𝒳.str z)
    (hiso : Nonempty ((𝒳.X.toSchPseudofunctor.map
        (Spec.map (CommRingCat.ofHom (algebraMap ↥F K'))).op.toLoc).toFunctor.obj y ≅
      (𝒳.X.toSchPseudofunctor.map
        (Spec.map (CommRingCat.ofHom (algebraMap ↥F K'))).op.toLoc).toFunctor.obj z)) :
    ∃ (E : IntermediateField K K') (hFE : F ≤ E),
      Cardinal.mk ↥E ≤ max Cardinal.aleph0 (Cardinal.mk ↥F) ∧
      Nonempty ((𝒳.X.toSchPseudofunctor.map
          (Spec.map (CommRingCat.ofHom (IntermediateField.inclusion hFE).toRingHom)).op.toLoc).toFunctor.obj y ≅
        (𝒳.X.toSchPseudofunctor.map
          (Spec.map (CommRingCat.ofHom (IntermediateField.inclusion hFE).toRingHom)).op.toLoc).toFunctor.obj z) := by
  classical
  obtain ⟨A0, -, -⟩ := hft.exists_atlas
  have h𝒳 : IsAlgebraicStack 𝒳.X := hft.isAlgebraicStack
  obtain ⟨-, -, hrep⟩ := h𝒳.diagonal A0.U A0.map
  obtain ⟨R0, -⟩ := hrep A0.U A0.map
  obtain ⟨U0, a0, ha0⟩ := R0.isAlgebraicSpace.exists_etaleAtlas
  let π0 : EtalePresentation R0.space := ⟨U0, a0, ha0⟩
  let Ts : Set Scheme.{u} := {S, Spec (CommRingCat.of ↥F), Spec (CommRingCat.of K'), A0.U, π0.U}
  obtain ⟨κ, hκ, hsl, hcof, hκmem⟩ := Stacks.AlgebraicGeometry.exists_size_cutoff Ts
  let B : Stacks.AlgebraicGeometry.BigFppfSite.{u} := Stacks.AlgebraicGeometry.BigFppfSite.ofCutoff κ hκ hsl hcof Ts hκmem
  have hmem : ∀ T ∈ Ts, B.Contains T := fun T hT => hκmem T hT
  have hS : B.Contains S := hmem _ (by simp [Ts])
  have hFmem : B.Contains (Spec (CommRingCat.of ↥F)) := hmem _ (by simp [Ts])
  have hK'mem : B.Contains (Spec (CommRingCat.of K')) := hmem _ (by simp [Ts])
  have hA : ∃ (A : SmoothAtlas 𝒳.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U :=
    ⟨A0, R0, π0, hmem _ (by simp [Ts]), hmem _ (by simp [Ts])⟩
  let YB : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, u} B S hS :=
    ⟨toCatFiberedInGroupoids B S hS 𝒳,
      isAlgebraicStack_toCatFiberedInGroupoids.{u, u} B S hS 𝒳 h𝒳 hA⟩
  have hYB : YB = toAlgebraicStack.{u, u} B S hS 𝒳 h𝒳 hA := by
    dsimp only [YB]
    rw [toAlgebraicStack_eq]
  have hf : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsLocallyOfFinitePresentation B S hS
      (Stacks.AlgebraicGeometry.Stack.structureMorphism B S hS YB) := by
    rw [hYB]
    exact isLocallyOfFinitePresentation_structureMorphism_toAlgebraicStack.{u, u}
      B S hS 𝒳 h𝒳 hA hft
  let hcardA := fg_subalgebra_contains_aux B (R' := K') hFmem
  let D := fgDiagram hS (𝒳.str y) hcardA
  let c := fgCone hS (𝒳.str y) hcardA hK'mem
  haveI : IsDirectedOrder (FgSub ↥F K') :=
    ⟨fun A C => ⟨⟨A.1 ⊔ C.1, A.2.sup C.2⟩,
      (le_sup_left : A.1 ≤ A.1 ⊔ C.1), (le_sup_right : C.1 ≤ A.1 ⊔ C.1)⟩⟩
  haveI : Nonempty (FgSub ↥F K') := ⟨⟨⊥, Subalgebra.fg_bot⟩⟩
  haveI : IsCofiltered (FgSub ↥F K')ᵒᵖ := inferInstance
  letI : YB.val.val.p.IsFibered := YB.val.property.isFibered
  have hLP := (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.isLimitPreserving_of_isLocallyOfFinitePresentation
    B S hS YB hf).1
  letI := hLP (FgSub ↥F K')ᵒᵖ D c (isLimit_fgCone hS (𝒳.str y) hcardA hK'mem)
  have hD := Stacks.Deformation.Artin.descentHom_of_full YB.val.val.p YB.val.property
    (D ⋙ Stacks.AlgebraicGeometry.BigAffineFppf.inclusion B S hS) ((Stacks.AlgebraicGeometry.BigAffineFppf.inclusion B S hS).mapCone c)
  change Stacks.Deformation.Artin.DescentHom (toCatFiberedInGroupoids B S hS 𝒳).val.p _ _ at hD
  rw [toCatFiberedInGroupoids_val] at hD
  exact small_field_iso_of_descentHom B S hS 𝒳 K K' F hFmem hK'mem y z hstr hiso hD

/-- **Descent to a small subfield.** The extension `K'` of `hval`, with its point `x'`, descends
to a subfield `K''` of `K'` containing the finite data for both the point and its generic
isomorphism (Stacks 0CMX for the point and affine stage descent for the isomorphism).
The field is enlarged before constructing the smaller valuation ring
`R'' = R' ∩ K''` carries a point `x''` over `S` whose restriction to `K''` is isomorphic to
that of `x`, and `#K'' ≤ max(ℵ₀, #R)`. -/
private theorem exists_small_subfield_descends
    (S : Scheme.{u}) [IsLocallyNoetherian S] (𝒳 : StackOver S)
    (hft : dmFiniteTypeProperStacks.IsFiniteTypeStack 𝒳)
    (hΔ : dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal 𝒳.X)
    (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    (sR : Spec (CommRingCat.of R) ⟶ S)
    (x : 𝒳.X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of K))⟩)
    (hx : 𝒳.str x = Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ sR)
    (K' : Type u) [Field K'] [Algebra K K']
    (R' : Type u) [CommRing R'] [IsDomain R'] [ValuationRing R'] [Algebra R' K']
    [IsFractionRing R' K'] [Algebra R R'] [Algebra R K']
    [IsScalarTower R R' K'] [IsScalarTower R K K'] [IsLocalHom (algebraMap R R')]
    (x' : 𝒳.X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of R'))⟩)
    (hx'str : 𝒳.str x' = Spec.map (CommRingCat.ofHom (algebraMap R R')) ≫ sR)
    (hx'iso : Nonempty ((𝒳.X.toSchPseudofunctor.map
        (Spec.map (CommRingCat.ofHom (algebraMap R' K'))).op.toLoc).toFunctor.obj x' ≅
      (𝒳.X.toSchPseudofunctor.map
        (Spec.map (CommRingCat.ofHom (algebraMap K K'))).op.toLoc).toFunctor.obj x)) :
    ∃ (K'' : Type u) (_ : Field K'') (_ : Algebra K K'') (_ : Algebra K'' K')
      (R'' : Type u) (_ : CommRing R'') (_ : IsDomain R'') (_ : ValuationRing R'')
      (_ : Algebra R'' K'') (_ : IsFractionRing R'' K'') (_ : Algebra R'' K')
      (_ : Algebra R R'') (_ : Algebra R K'') (_ : Algebra R'' R')
      (_ : IsScalarTower R R'' K'') (_ : IsScalarTower R K K'')
      (_ : IsScalarTower R'' K'' K') (_ : IsScalarTower R R'' R')
      (_ : IsLocalHom (algebraMap R R'')) (_ : IsLocalHom (algebraMap R'' R'))
      (x'' : 𝒳.X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of R''))⟩),
      Cardinal.mk K'' ≤ max Cardinal.aleph0 (Cardinal.mk R) ∧
      𝒳.str x'' = Spec.map (CommRingCat.ofHom (algebraMap R R'')) ≫ sR ∧
      Nonempty ((𝒳.X.toSchPseudofunctor.map
          (Spec.map (CommRingCat.ofHom (algebraMap R'' K''))).op.toLoc).toFunctor.obj x'' ≅
        (𝒳.X.toSchPseudofunctor.map
          (Spec.map (CommRingCat.ofHom (algebraMap K K''))).op.toLoc).toFunctor.obj x) := by
  classical
  have isoComp : ∀ {T₁ T₂ T₃ : Type u} [CommRing T₁] [CommRing T₂] [CommRing T₃]
      (φ₁ : T₁ →+* T₂) (ψ : T₂ →+* T₃)
      (y : 𝒳.X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of T₁))⟩),
      Nonempty ((𝒳.X.toSchPseudofunctor.map
          (Spec.map (CommRingCat.ofHom ψ)).op.toLoc).toFunctor.obj
        ((𝒳.X.toSchPseudofunctor.map (Spec.map (CommRingCat.ofHom φ₁)).op.toLoc).toFunctor.obj y) ≅
        (𝒳.X.toSchPseudofunctor.map
          (Spec.map (CommRingCat.ofHom (ψ.comp φ₁))).op.toLoc).toFunctor.obj y) := by
    intro T₁ T₂ T₃ _ _ _ φ₁ ψ y
    refine ⟨(asIso ((𝒳.X.toSchPseudofunctor.mapComp (Spec.map (CommRingCat.ofHom φ₁)).op.toLoc (Spec.map (CommRingCat.ofHom ψ)).op.toLoc).hom.toNatTrans.app y)).symm.trans
      (eqToIso (congrArg (fun g : (⟨op (Spec (CommRingCat.of T₁))⟩ ⟶ ⟨op (Spec (CommRingCat.of T₃))⟩) => (𝒳.X.toSchPseudofunctor.map g).toFunctor.obj y)
        (show (Spec.map (CommRingCat.ofHom φ₁)).op.toLoc ≫ (Spec.map (CommRingCat.ofHom ψ)).op.toLoc =
          (Spec.map (CommRingCat.ofHom (ψ.comp φ₁))).op.toLoc from by
          simp only [← Quiver.Hom.comp_toLoc, ← CategoryTheory.op_comp, ← AlgebraicGeometry.Spec.map_comp,
            CommRingCat.ofHom_comp])))⟩
  have hstr : ∀ {T₁ T₂ : Scheme.{u}} (θ : T₁ ⟶ T₂)
      (y : 𝒳.X.toSchPseudofunctor.obj ⟨op T₂⟩),
      𝒳.str ((𝒳.X.toSchPseudofunctor.map θ.op.toLoc).toFunctor.obj y) = θ ≫ 𝒳.str y := by
    intro T₁ T₂ θ y
    have heq : (𝒳.toBase.app ⟨op T₁⟩).toFunctor.obj
        ((𝒳.X.toSchPseudofunctor.map θ.op.toLoc).toFunctor.obj y) =
        ((schemeStack S).toSchPseudofunctor.map θ.op.toLoc).toFunctor.obj
          ((𝒳.toBase.app ⟨op T₂⟩).toFunctor.obj y) :=
      by exact congrArg ULift.up (congrArg Discrete.mk ((𝒳.toBase.naturality θ.op.toLoc).hom.toNatTrans.app y).eq)
    show pt (yoneda.obj S) ((𝒳.toBase.app ⟨op T₁⟩).toFunctor.obj
      ((𝒳.X.toSchPseudofunctor.map θ.op.toLoc).toFunctor.obj y)) = θ ≫ 𝒳.str y
    rw [heq]
    rfl
  obtain ⟨A0, -, -⟩ := hft.exists_atlas
  have h𝒳 : IsAlgebraicStack 𝒳.X := hft.isAlgebraicStack
  obtain ⟨-, -, hrep⟩ := h𝒳.diagonal A0.U A0.map
  obtain ⟨R0, -⟩ := hrep A0.U A0.map
  obtain ⟨U0, a0, ha0⟩ := R0.isAlgebraicSpace.exists_etaleAtlas
  let π0 : EtalePresentation R0.space := ⟨U0, a0, ha0⟩
  obtain ⟨κ, hκ, hsl, hcof, hκmem⟩ := Stacks.AlgebraicGeometry.exists_size_cutoff
    ({S, Spec (CommRingCat.of R), Spec (CommRingCat.of R'), A0.U, π0.U} : Set Scheme.{u})
  let B' : Stacks.AlgebraicGeometry.BigFppfSite.{u} := Stacks.AlgebraicGeometry.BigFppfSite.ofCutoff κ hκ hsl hcof
    {S, Spec (CommRingCat.of R), Spec (CommRingCat.of R'), A0.U, π0.U} hκmem
  have hmem : ∀ X ∈ ({S, Spec (CommRingCat.of R), Spec (CommRingCat.of R'), A0.U, π0.U} :
      Set Scheme.{u}), B'.Contains X := fun X hX => hκmem X hX
  have hS' : B'.Contains S := hmem S (by simp)
  have hRmem' : B'.Contains (Spec (CommRingCat.of R)) := hmem _ (by simp)
  have hR'mem' : B'.Contains (Spec (CommRingCat.of R')) := hmem _ (by simp)
  have hA' : ∃ (A : SmoothAtlas 𝒳.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B'.Contains A.U ∧ B'.Contains π.U :=
    ⟨A0, R0, π0, hmem _ (by simp), hmem _ (by simp)⟩
  obtain ⟨A, hAFG, xA, hxAstr, ⟨hxAiso⟩⟩ := exists_fg_subalgebra_point B' S hS' 𝒳 h𝒳 hA'
    hft R R' sR hRmem' hR'mem' x' hx'str
  obtain ⟨t, htfin, ht⟩ := Subalgebra.fg_def.mp hAFG
  let F0 : IntermediateField K K' := IntermediateField.adjoin K ((algebraMap R' K') '' ↑t)
  letI : Algebra R ↥F0.toSubfield :=
    ((algebraMap K ↥F0).comp (algebraMap R K)).toAlgebra
  haveI : IsScalarTower R ↥F0.toSubfield K' := IsScalarTower.of_algebraMap_eq fun r => by
    show algebraMap R K' r = algebraMap ↥F0.toSubfield K' (algebraMap R ↥F0.toSubfield r)
    rw [show algebraMap ↥F0.toSubfield K' (algebraMap R ↥F0.toSubfield r) =
        algebraMap K K' (algebraMap R K r) from rfl,
      ← RingHom.comp_apply, IsScalarTower.algebraMap_eq R K K']
  have htcard : Cardinal.mk ↥((algebraMap R' K') '' ↑t) ≤ Cardinal.aleph0 := by
    refine Cardinal.mk_image_le.trans ?_
    haveI : Finite ↥t := htfin
    haveI : Countable ↥t := inferInstance
    exact Cardinal.mk_le_aleph0
  have hKcard : Cardinal.mk K ≤ max Cardinal.aleph0 (Cardinal.mk R) := by
    have hsurj : Function.Surjective
        (fun p : R × R => if h : p.2 ≠ 0 then algebraMap R K p.1 / algebraMap R K p.2 else 0) := by
      intro z
      obtain ⟨⟨a, b⟩, hb⟩ := IsLocalization.surj (nonZeroDivisors R) z
      refine ⟨⟨a, b.val⟩, ?_⟩
      have hb0 : b.val ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp b.property
      simp only [dif_pos hb0, div_eq_mul_inv]
      have hb0' : algebraMap R K b.val ≠ 0 :=
        fun h => hb0 ((IsFractionRing.injective R K) (by rw [h, map_zero]))
      rw [mul_inv_eq_iff_eq_mul₀ hb0']
      exact hb.symm
    refine (Cardinal.mk_le_of_surjective hsurj).trans ?_
    rw [Cardinal.mk_prod, Cardinal.lift_id']
    by_cases hR : Cardinal.aleph0 ≤ Cardinal.mk R
    · exact (Cardinal.mul_le_max _ _).trans (max_le (max_le (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _))
    · have hlt : Cardinal.mk R < Cardinal.aleph0 := lt_of_not_ge hR
      exact ((mul_le_mul hlt.le hlt.le zero_le zero_le).trans_eq Cardinal.aleph0_mul_aleph0).trans (le_max_left _ _)
  have hF0card : Cardinal.mk ↥F0 ≤ max Cardinal.aleph0 (Cardinal.mk R) := by
    refine (IntermediateField.cardinalMk_adjoin_le K _).trans ?_
    exact max_le (max_le hKcard (htcard.trans (le_max_left _ _))) (le_max_left _ _)
  have hKF0 : ∀ k : K, algebraMap K K' k ∈ F0 :=
    fun k => IntermediateField.adjoin.mono K ∅ _ (Set.empty_subset _) (by
      rw [IntermediateField.adjoin_empty]
      exact IntermediateField.mem_bot.mpr ⟨k, rfl⟩)
  have hAF0 : ∀ a : ↥A, algebraMap R' K' a.val ∈ F0 := by
    intro a
    have ha : ∀ x ∈ Algebra.adjoin R ↑t, algebraMap R' K' x ∈ F0 := by
      intro x hx
      induction hx using Algebra.adjoin_induction with
    | mem x hx => exact IntermediateField.subset_adjoin K _ ⟨x, hx, rfl⟩
    | algebraMap r =>
      rw [← IsScalarTower.algebraMap_apply R R' K' r]
      rw [IsScalarTower.algebraMap_apply R K K' r]
      exact hKF0 _
    | add x y _ _ ihx ihy => rw [map_add]; exact F0.add_mem ihx ihy
    | mul x y _ _ ihx ihy => rw [map_mul]; exact F0.mul_mem ihx ihy
    exact ha a.val (ht.symm ▸ a.property)
  let φ0 : ↥A →+* ↥F0 :=
    { toFun := fun a => ⟨algebraMap R' K' a.val, hAF0 a⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b => Subtype.ext (map_mul _ a.val b.val)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b => Subtype.ext (map_add _ a.val b.val) }
  let y0 := (𝒳.X.toSchPseudofunctor.map
    (Spec.map (CommRingCat.ofHom φ0)).op.toLoc).toFunctor.obj xA
  let z0 := (𝒳.X.toSchPseudofunctor.map
    (Spec.map (CommRingCat.ofHom (algebraMap K ↥F0))).op.toLoc).toFunctor.obj x
  have hφ0R : φ0.comp (algebraMap R ↥A) =
      (algebraMap K ↥F0).comp (algebraMap R K) := by
    ext r
    exact (IsScalarTower.algebraMap_apply R R' K' r).symm.trans
      (IsScalarTower.algebraMap_apply R K K' r)
  have hyzstr : 𝒳.str y0 = 𝒳.str z0 := by
    dsimp only [y0, z0]
    rw [hstr, hstr, hxAstr, hx]
    simp only [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hφ0R]
  obtain ⟨e0⟩ := isoComp φ0 (algebraMap ↥F0 K') xA
  obtain ⟨eA⟩ := isoComp (algebraMap ↥A R') (algebraMap R' K') xA
  obtain ⟨eK⟩ := isoComp (algebraMap K ↥F0) (algebraMap ↥F0 K') x
  have e0A : (algebraMap ↥F0 K').comp φ0 =
      (algebraMap R' K').comp (algebraMap ↥A R') := by
    ext a
    rfl
  have e0K : (algebraMap ↥F0 K').comp (algebraMap K ↥F0) =
      algebraMap K K' := by
    ext k
    rfl
  have hyziso : Nonempty ((𝒳.X.toSchPseudofunctor.map
        (Spec.map (CommRingCat.ofHom (algebraMap ↥F0 K'))).op.toLoc).toFunctor.obj y0 ≅
      (𝒳.X.toSchPseudofunctor.map
        (Spec.map (CommRingCat.ofHom (algebraMap ↥F0 K'))).op.toLoc).toFunctor.obj z0) := by
    refine ⟨e0.trans ?_⟩
    rw [e0A]
    refine eA.symm.trans (((𝒳.X.toSchPseudofunctor.map
      (Spec.map (CommRingCat.ofHom (algebraMap R' K'))).op.toLoc).toFunctor.mapIso hxAiso).trans
      (hx'iso.some.trans ?_))
    rw [e0K] at eK
    exact eK.symm
  obtain ⟨F, hF0F, hFsize, ⟨eF⟩⟩ := exists_small_field_iso S 𝒳 hft K K' F0 y0 z0 hyzstr hyziso
  have hFcard : Cardinal.mk ↥F ≤ max Cardinal.aleph0 (Cardinal.mk R) :=
    hFsize.trans (max_le (le_max_left _ _) hF0card)
  letI : Algebra R ↥F.toSubfield :=
    ((algebraMap K ↥F).comp (algebraMap R K)).toAlgebra
  haveI : IsScalarTower R ↥F.toSubfield K' := IsScalarTower.of_algebraMap_eq fun r => by
    exact IsScalarTower.algebraMap_apply R K K' r
  have hAF : ∀ a : ↥A, algebraMap R' K' a.val ∈ F := fun a => hF0F (hAF0 a)
  obtain ⟨R'', hR''crm, hR''dom, hR''val, hR''Falg, hR''Ffr, hR''K'alg, hRR''alg, hR''R'alg,
    hTol1, hTol2, hTol3, hTol4, hloc1, hloc2, -, hcomp2⟩ :=
    exists_valuationRing_comap_subfield (K' := K') (R' := R') F.toSubfield (R := R)
  letI := hR''crm
  letI := hR''dom
  letI := hR''val
  letI := hR''Falg
  letI := hR''Ffr
  letI := hR''K'alg
  letI := hRR''alg
  letI := hR''R'alg
  letI := hTol1
  letI := hTol2
  letI := hTol3
  letI := hTol4
  letI := hloc1
  letI := hloc2
  have e2 : ∀ y : R'', algebraMap R' K' (algebraMap R'' R' y) =
      algebraMap ↥F K' (algebraMap R'' ↥F y) := by
    intro y
    have h := RingHom.ext_iff.mp hcomp2 y
    simp only [RingHom.comp_apply] at h
    exact h.symm
  have hinjK' : Function.Injective (algebraMap ↥F K') := fun a b hab => Subtype.ext hab
  have hinjψ : Function.Injective (algebraMap R'' R') := by
    intro a b hab
    apply IsFractionRing.injective R'' ↥F
    apply hinjK'
    rw [← e2 a, ← e2 b, hab]
  have hdich : ∀ z : ↥F, z ∈ (algebraMap R'' ↥F).range ∨ z⁻¹ ∈ (algebraMap R'' ↥F).range := by
    intro z
    rcases le_total (ValuationRing.valuation R'' ↥F z) 1 with h | h
    · exact Or.inl ((ValuationRing.mem_integer_iff R'' ↥F z).mp h)
    · refine Or.inr ((ValuationRing.mem_integer_iff R'' ↥F z⁻¹).mp ?_)
      show ValuationRing.valuation R'' ↥F z⁻¹ ≤ 1
      rw [map_inv₀]
      exact inv_le_one_of_one_le₀ h
  have hex : ∀ a : ↥A, ∃ y : R'', algebraMap R'' R' y = a.val := by
    intro a
    by_cases ha0 : a.val = 0
    · exact ⟨0, by rw [map_zero, ha0]⟩
    set zF : ↥F := ⟨algebraMap R' K' a.val, hAF a⟩ with hzFdef
    have hzsub : algebraMap ↥F K' zF = algebraMap R' K' a.val := rfl
    rcases hdich zF with ⟨y, hy⟩ | ⟨y, hy⟩
    · refine ⟨y, ?_⟩
      apply IsFractionRing.injective R' K'
      rw [e2 y, hy, hzsub]
    · have hunit : algebraMap R'' R' y * a.val = 1 := by
        apply IsFractionRing.injective R' K'
        rw [map_one, map_mul, e2 y, hy, map_inv₀, hzsub]
        exact inv_mul_cancel₀ ((map_ne_zero_iff _ (IsFractionRing.injective R' K')).mpr ha0)
      have hu : IsUnit y := IsUnit.of_map (algebraMap R'' R') y ⟨⟨algebraMap R'' R' y, a.val, hunit, by rw [mul_comm]; exact hunit⟩, rfl⟩
      obtain ⟨u, rfl⟩ := hu
      refine ⟨↑u⁻¹, ?_⟩
      apply IsFractionRing.injective R' K'
      rw [e2]
      have hFF : algebraMap R'' ↥F (↑u⁻¹) = zF := by
        have h1 : algebraMap R'' ↥F (↑u) * algebraMap R'' ↥F (↑u⁻¹) = 1 := by
          rw [← map_mul, Units.mul_inv, map_one]
        rw [hy] at h1
        have h2 := congrArg Inv.inv (inv_eq_of_mul_eq_one_left h1)
        simpa using h2
      rw [hFF, hzsub]
  let φ : ↥A →+* R'' := {
    toFun := fun a => Classical.choose (hex a)
    map_one' := hinjψ (by rw [Classical.choose_spec (hex 1)]; exact (map_one _).symm)
    map_mul' := fun a b => hinjψ (by
      have e := Classical.choose_spec (hex (a * b))
      have ea := Classical.choose_spec (hex a)
      have eb := Classical.choose_spec (hex b)
      calc algebraMap R'' R' (Classical.choose (hex (a * b)))
          = (a * b).val := e
        _ = a.val * b.val := rfl
        _ = algebraMap R'' R' (Classical.choose (hex a)) *
            algebraMap R'' R' (Classical.choose (hex b)) := by rw [ea, eb]
        _ = algebraMap R'' R' (Classical.choose (hex a) * Classical.choose (hex b)) := by
          rw [map_mul])
    map_zero' := hinjψ (by rw [Classical.choose_spec (hex 0)]; exact (map_zero _).symm)
    map_add' := fun a b => hinjψ (by
      have e := Classical.choose_spec (hex (a + b))
      have ea := Classical.choose_spec (hex a)
      have eb := Classical.choose_spec (hex b)
      calc algebraMap R'' R' (Classical.choose (hex (a + b)))
          = (a + b).val := e
        _ = a.val + b.val := rfl
        _ = algebraMap R'' R' (Classical.choose (hex a)) +
            algebraMap R'' R' (Classical.choose (hex b)) := by rw [ea, eb]
        _ = algebraMap R'' R' (Classical.choose (hex a) + Classical.choose (hex b)) := by
          rw [map_add]) }
  have hφspec : ∀ a : ↥A, algebraMap R'' R' (φ a) = a.val :=
    fun a => Classical.choose_spec (hex a)
  have hφR : ∀ r : R, φ (algebraMap R ↥A r) = algebraMap R R'' r := by
    intro r
    apply hinjψ
    calc algebraMap R'' R' (φ (algebraMap R ↥A r))
        = (algebraMap R ↥A r).val := hφspec _
      _ = algebraMap R R' r := rfl
      _ = algebraMap R'' R' (algebraMap R R'' r) :=
        IsScalarTower.algebraMap_apply R R'' R' r
  let x'' : 𝒳.X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of R''))⟩ :=
    (𝒳.X.toSchPseudofunctor.map (Spec.map (CommRingCat.ofHom φ)).op.toLoc).toFunctor.obj xA
  have hx''str : 𝒳.str x'' = Spec.map (CommRingCat.ofHom (algebraMap R R'')) ≫ sR := by
    show 𝒳.str ((𝒳.X.toSchPseudofunctor.map (Spec.map (CommRingCat.ofHom φ)).op.toLoc).toFunctor.obj xA) = _
    rw [hstr, hxAstr]
    simp only [← CategoryTheory.Category.assoc, ← AlgebraicGeometry.Spec.map_comp,
      ← CommRingCat.ofHom_comp]
    exact congrArg (· ≫ sR) (congrArg AlgebraicGeometry.Spec.map
      (congrArg CommRingCat.ofHom (RingHom.ext fun r => hφR r)))
  obtain ⟨eleft⟩ := isoComp φ (algebraMap R'' ↥F) xA
  obtain ⟨emid⟩ := isoComp φ0 (IntermediateField.inclusion hF0F).toRingHom xA
  obtain ⟨eright⟩ := isoComp (algebraMap K ↥F0)
    (IntermediateField.inclusion hF0F).toRingHom x
  have hleft : (algebraMap R'' ↥F).comp φ =
      (IntermediateField.inclusion hF0F).toRingHom.comp φ0 := by
    ext a
    change algebraMap ↥F K' (algebraMap R'' ↥F (φ a)) = algebraMap R' K' a.val
    rw [← e2, hφspec]
  have hright : (IntermediateField.inclusion hF0F).toRingHom.comp
      (algebraMap K ↥F0) = algebraMap K ↥F := by
    ext k
    rfl
  have hisoK'' : Nonempty ((𝒳.X.toSchPseudofunctor.map
        (Spec.map (CommRingCat.ofHom (algebraMap R'' ↥F))).op.toLoc).toFunctor.obj x'' ≅
      (𝒳.X.toSchPseudofunctor.map
        (Spec.map (CommRingCat.ofHom (algebraMap K ↥F))).op.toLoc).toFunctor.obj x) := by
    rw [hleft] at eleft
    rw [hright] at eright
    exact ⟨eleft.trans (emid.symm.trans (eF.trans eright))⟩
  refine ⟨↥F, inferInstance, inferInstance, RingHom.toAlgebra F.subtype, R'', hR''crm, hR''dom, hR''val, hR''Falg,
    hR''Ffr, hR''K'alg, hRR''alg, ((algebraMap K ↥F).comp (algebraMap R K)).toAlgebra, hR''R'alg, hTol1, (IsScalarTower.of_algebraMap_eq fun r => rfl), hTol3, hTol2, hloc1, hloc2, x'',
    hFcard, hx''str, hisoK''⟩

/-- **Size reduction of the valuative extension.** Over a locally Noetherian `S`, for a
finite-type algebraic stack with quasi-compact and quasi-separated diagonal, the discrete valuative
existence hypothesis yields, for a discrete valuation ring `R` and fraction field `K` whose spectra
lie in `B`, an extension `K'` and dominating valuation ring `R'` whose spectra also lie in `B`. -/
private theorem exists_small_valuativeExtension
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) [IsLocallyNoetherian S]
    (𝒳 : StackOver S)
    (hft : dmFiniteTypeProperStacks.IsFiniteTypeStack 𝒳)
    (hΔ : dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal 𝒳.X)
    (hval : ∀ (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
        (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
        (sR : Spec (CommRingCat.of R) ⟶ S)
        (x : 𝒳.X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of K))⟩),
        𝒳.str x = Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ sR →
        ∃ (K' : Type u) (_ : Field K') (_ : Algebra K K')
          (R' : Type u) (_ : CommRing R') (_ : IsDomain R')
          (_ : ValuationRing R') (_ : Algebra R' K') (_ : IsFractionRing R' K')
          (_ : Algebra R R') (_ : Algebra R K')
          (_ : IsScalarTower R R' K') (_ : IsScalarTower R K K')
          (_ : IsLocalHom (algebraMap R R'))
          (x' : 𝒳.X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of R'))⟩),
          𝒳.str x' = Spec.map (CommRingCat.ofHom (algebraMap R R')) ≫ sR ∧
          Nonempty ((𝒳.X.toSchPseudofunctor.map
              (Spec.map (CommRingCat.ofHom (algebraMap R' K'))).op.toLoc).toFunctor.obj x' ≅
            (𝒳.X.toSchPseudofunctor.map
              (Spec.map (CommRingCat.ofHom (algebraMap K K'))).op.toLoc).toFunctor.obj x)) :
    ∀ (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
        (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K],
        B.Contains (Spec (CommRingCat.of R)) → B.Contains (Spec (CommRingCat.of K)) →
        ∀ (sR : Spec (CommRingCat.of R) ⟶ S)
        (x : 𝒳.X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of K))⟩),
        𝒳.str x = Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ sR →
        ∃ (K' : Type u) (_ : Field K') (_ : Algebra K K')
          (R' : Type u) (_ : CommRing R') (_ : IsDomain R')
          (_ : ValuationRing R') (_ : Algebra R' K') (_ : IsFractionRing R' K')
          (_ : Algebra R R') (_ : Algebra R K')
          (_ : IsScalarTower R R' K') (_ : IsScalarTower R K K')
          (_ : IsLocalHom (algebraMap R R'))
          (x' : 𝒳.X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of R'))⟩),
          B.Contains (Spec (CommRingCat.of R')) ∧ B.Contains (Spec (CommRingCat.of K')) ∧
          𝒳.str x' = Spec.map (CommRingCat.ofHom (algebraMap R R')) ≫ sR ∧
          Nonempty ((𝒳.X.toSchPseudofunctor.map
              (Spec.map (CommRingCat.ofHom (algebraMap R' K'))).op.toLoc).toFunctor.obj x' ≅
            (𝒳.X.toSchPseudofunctor.map
              (Spec.map (CommRingCat.ofHom (algebraMap K K'))).op.toLoc).toFunctor.obj x) := by
  intro R _ _ _ K _ _ _ hR hK sR x hx
  obtain ⟨K', hK'fld, hK'alg, R', hR'crm, hR'dom, hR'val, hR'K'alg, hR'K'fr,
    hRR'alg, hRK'alg, hTol1, hTol2, hloc, x', hx'str, hx'iso⟩ := hval R K sR x hx
  letI := hK'fld
  letI := hK'alg
  letI := hR'crm
  letI := hR'dom
  letI := hR'val
  letI := hR'K'alg
  letI := hR'K'fr
  letI := hRR'alg
  letI := hRK'alg
  letI := hTol1
  letI := hTol2
  letI := hloc
  obtain ⟨K'', hK''fld, hK''algK, hK''algK', R'', hR''crm, hR''dom, hR''val,
    hR''K''alg, hR''K''fr, hR''K'alg, hRR''alg, hRK''alg, hR''R'alg,
    hTolRR''K'', hTolRKK'', hTolR''K''K', hTolRR''R', hlocRR'', hlocR''R', x'',
    hcard, hx''str, hx''iso⟩ :=
    exists_small_subfield_descends S 𝒳 hft hΔ R K sR x hx K' R' x' hx'str hx'iso
  letI := hK''fld
  letI := hK''algK
  letI := hK''algK'
  letI := hR''crm
  letI := hR''dom
  letI := hR''val
  letI := hR''K''alg
  letI := hR''K''fr
  letI := hR''K'alg
  letI := hRR''alg
  letI := hRK''alg
  letI := hR''R'alg
  letI := hTolRR''K''
  letI := hTolRKK''
  letI := hTolR''K''K'
  letI := hTolRR''R'
  letI := hlocRR''
  letI := hlocR''R'
  have hK''mem : B.Contains (Spec (CommRingCat.of K'')) :=
    contains_spec_of_mk_le B hR hcard
  have hR''le : Cardinal.mk R'' ≤ max Cardinal.aleph0 (Cardinal.mk R) :=
    (Cardinal.mk_le_of_injective (f := algebraMap R'' K'')
      (IsFractionRing.injective R'' K'')).trans hcard
  have hR''mem : B.Contains (Spec (CommRingCat.of R'')) :=
    contains_spec_of_mk_le B hR hR''le
  exact ⟨K'', hK''fld, hK''algK, R'', hR''crm, hR''dom, hR''val, hR''K''alg, hR''K''fr,
    hRR''alg, hRK''alg, hTolRR''K'', hTolRKK'', hlocRR'', x'', hR''mem, hK''mem,
    hx''str, hx''iso⟩

/-- **Packaging a small valuative extension as a StacksFrontier dotted arrow.** If every
`K`-point of `𝒳` over a DVR `R → K` over `S` (both spectra in `B`) extends, after a field extension
`K → K'` and a dominating valuation ring `R → R' ⊆ K'` whose spectra lie in `B`, to an `R'`-point
of `𝒳`, then the structure morphism of `toAlgebraicStack B S hS 𝒳` satisfies StacksFrontier's
`ValuativeCriterion.DiscreteExistence`. -/
private theorem discreteExistence_of_small
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (𝒳 : StackOver S) (h𝒳 : IsAlgebraicStack 𝒳.X)
    (hA : ∃ (A : SmoothAtlas 𝒳.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U)
    (hsmall : ∀ (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
        (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K],
        B.Contains (Spec (CommRingCat.of R)) → B.Contains (Spec (CommRingCat.of K)) →
        ∀ (sR : Spec (CommRingCat.of R) ⟶ S)
        (x : 𝒳.X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of K))⟩),
        𝒳.str x = Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ sR →
        ∃ (K' : Type u) (_ : Field K') (_ : Algebra K K')
          (R' : Type u) (_ : CommRing R') (_ : IsDomain R')
          (_ : ValuationRing R') (_ : Algebra R' K') (_ : IsFractionRing R' K')
          (_ : Algebra R R') (_ : Algebra R K')
          (_ : IsScalarTower R R' K') (_ : IsScalarTower R K K')
          (_ : IsLocalHom (algebraMap R R'))
          (x' : 𝒳.X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of R'))⟩),
          B.Contains (Spec (CommRingCat.of R')) ∧ B.Contains (Spec (CommRingCat.of K')) ∧
          𝒳.str x' = Spec.map (CommRingCat.ofHom (algebraMap R R')) ≫ sR ∧
          Nonempty ((𝒳.X.toSchPseudofunctor.map
              (Spec.map (CommRingCat.ofHom (algebraMap R' K'))).op.toLoc).toFunctor.obj x' ≅
            (𝒳.X.toSchPseudofunctor.map
              (Spec.map (CommRingCat.ofHom (algebraMap K K'))).op.toLoc).toFunctor.obj x)) :
    Stacks.AlgebraicGeometry.Stack.ValuativeCriterion.DiscreteExistence B S hS
      (Stacks.AlgebraicGeometry.Stack.structureMorphism B S hS
        (toAlgebraicStack.{u, w} B S hS 𝒳 h𝒳 hA)) := by
  rw [toAlgebraicStack_eq B S hS 𝒳 h𝒳 hA]
  intro q hqdiscr
  haveI := hqdiscr
  letI := q.commRing
  letI := q.domain
  letI := q.valuationRing
  letI := q.field
  letI := q.algebra
  letI := q.isFractionRing
  -- The generic point of `q`, read at the identity of the slice over `Spec K`.
  let Kobj : Stacks.AlgebraicGeometry.BigFppfOver B S hS := Stacks.AlgebraicGeometry.siteObject B S hS q.field_mem
    (Spec.map (CommRingCat.ofHom (algebraMap q.R q.K)) ≫ q.base)
  let X0total : (toCatFiberedInGroupoids B S hS 𝒳).val.obj :=
    q.x.hom.toFunctor.obj (Over.mk (𝟙 Kobj))
  set X0 : ToBigFppfObj B S hS 𝒳 :=
    (toCatFiberedInGroupoidsToObj B S hS 𝒳).obj X0total with hX0def
  have hpX0 : (toCatFiberedInGroupoids B S hS 𝒳).val.p.obj X0total = Kobj := by
    have h := congrArg (fun F : (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS Kobj).val.obj ⥤
        Stacks.AlgebraicGeometry.BigFppfOver B S hS => F.obj (Over.mk (𝟙 Kobj))) q.x.hom.w
    exact h
  have hX0base : X0.base = Kobj := by
    have h := congrArg (fun F => F.obj X0total)
      (toCatFiberedInGroupoidsToObj_comp_proj B S hS 𝒳)
    simp only [Functor.comp_obj, toBigFppfProj_obj] at h
    exact h.trans hpX0
  obtain ⟨⟨b0, x0⟩, hx0⟩ := X0
  have hb0 : b0 = Kobj := hX0base
  subst hb0
  obtain ⟨K', hK'fld, hK'alg, R', hR'crm, hR'dom, hR'val, hR'K'alg, hR'K'fr,
    hRR'alg, hRK'alg, hTol1, hTol2, hloc, x', hR'mem, hK'mem, hx'str, ⟨hx'iso⟩⟩ :=
    hsmall q.R q.K q.ring_mem q.field_mem q.base x0 hx0
  letI := hK'fld
  letI := hK'alg
  letI := hR'crm
  letI := hR'dom
  letI := hR'val
  letI := hR'K'alg
  letI := hR'K'fr
  letI := hRR'alg
  letI := hRK'alg
  letI := hTol1
  letI := hTol2
  have hfrac : (algebraMap R' K').comp (algebraMap q.R R') =
      (algebraMap q.K K').comp (algebraMap q.R q.K) := by
    ext r
    simp only [RingHom.comp_apply]
    rw [← IsScalarTower.algebraMap_apply q.R R' K' r,
      ← IsScalarTower.algebraMap_apply q.R q.K K' r]
  let w : Spec (CommRingCat.of R') ⟶ S :=
    Spec.map (CommRingCat.ofHom (algebraMap q.R R')) ≫ q.base
  let wg : Spec (CommRingCat.of K') ⟶ S :=
    Spec.map (CommRingCat.ofHom (algebraMap R' K')) ≫ w
  let R'obj : Stacks.AlgebraicGeometry.BigFppfOver B S hS := Stacks.AlgebraicGeometry.siteObject B S hS hR'mem w
  let K'obj : Stacks.AlgebraicGeometry.BigFppfOver B S hS := Stacks.AlgebraicGeometry.siteObject B S hS hK'mem wg
  have hspec : Spec.map (CommRingCat.ofHom (algebraMap q.K K')) ≫
        (Spec.map (CommRingCat.ofHom (algebraMap q.R q.K)) ≫ q.base) =
      Spec.map (CommRingCat.ofHom (algebraMap R' K')) ≫
        (Spec.map (CommRingCat.ofHom (algebraMap q.R R')) ≫ q.base) := by
    simp only [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hfrac]
  let specialOver : R'obj ⟶ Stacks.AlgebraicGeometry.siteObject B S hS q.ring_mem q.base :=
    Over.homMk (ObjectProperty.homMk
      (Spec.map (CommRingCat.ofHom (algebraMap q.R R')))) (ObjectProperty.hom_ext _ rfl)
  let genericOver : K'obj ⟶ Stacks.AlgebraicGeometry.siteObject B S hS q.field_mem
      (Spec.map (CommRingCat.ofHom (algebraMap q.R q.K)) ≫ q.base) :=
    Over.homMk (ObjectProperty.homMk
      (Spec.map (CommRingCat.ofHom (algebraMap q.K K')))) (ObjectProperty.hom_ext _ hspec)
  let genericMapOver : K'obj ⟶ R'obj :=
    Over.homMk (ObjectProperty.homMk
      (Spec.map (CommRingCat.ofHom (algebraMap R' K')))) (ObjectProperty.hom_ext _ rfl)
  let j' : Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS K'obj ⟶
      Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS R'obj :=
    Stacks.AlgebraicGeometry.Stack.schemeFibredCategoryMap B S hS genericMapOver
  let a' : Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS R'obj ⟶
      Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS
        (Stacks.AlgebraicGeometry.siteObject B S hS q.ring_mem q.base) :=
    Stacks.AlgebraicGeometry.Stack.schemeFibredCategoryMap B S hS specialOver
  let k' : Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS K'obj ⟶
      Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS Kobj :=
    Stacks.AlgebraicGeometry.Stack.schemeFibredCategoryMap B S hS genericOver
  have hj' : j'.hom.toFunctor = Over.map genericMapOver := rfl
  have ha' : a'.hom.toFunctor = Over.map specialOver := rfl
  have hk' : k'.hom.toFunctor = Over.map genericOver := rfl
  have hOver : genericMapOver ≫ specialOver = genericOver ≫ q.genericMap := by
    apply Over.OverMorphism.ext
    apply ObjectProperty.hom_ext
    change (genericMapOver.left ≫ specialOver.left).hom =
      (genericOver.left ≫ q.genericMap.left).hom
    have e1 : (genericMapOver.left ≫ specialOver.left).hom =
        Spec.map (CommRingCat.ofHom (algebraMap R' K')) ≫
          Spec.map (CommRingCat.ofHom (algebraMap q.R R')) := rfl
    have e2 : (genericOver.left ≫ q.genericMap.left).hom =
        Spec.map (CommRingCat.ofHom (algebraMap q.K K')) ≫
          Spec.map (CommRingCat.ofHom (algebraMap q.R q.K)) := by
      show genericOver.left.hom ≫ q.genericMap.left.hom = _
      rw [show genericOver.left.hom =
            Spec.map (CommRingCat.ofHom (algebraMap q.K K')) from rfl,
        show q.genericMap.left.hom =
            Spec.map (CommRingCat.ofHom (algebraMap q.R q.K)) from q.genericMap_left]
    rw [e1, e2]
    simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp, hfrac]
  have hcomp : j' ≫ a' = k' ≫ q.j := by
    apply Bicategory.InducedBicategory.hom_ext
    apply Stacks.CategoryTheory.BasedCategory.BasedFunctor.ext'
    have e1 : (j' ≫ a').hom.toFunctor =
        Over.map genericMapOver ⋙ Over.map specialOver := rfl
    have e2 : (k' ≫ q.j).hom.toFunctor =
        Over.map genericOver ⋙ Over.map q.genericMap := by
      show k'.hom.toFunctor ⋙ q.j.hom.toFunctor = _
      exact congrArg₂ Functor.comp hk' q.j_canonical
    rw [e1, e2, ← Over.mapComp_eq, ← Over.mapComp_eq, hOver]
  let commute : (j' ≫ a') ⟶ (k' ≫ q.j) := eqToHom hcomp
  refine Stacks.AlgebraicGeometry.Stack.ValuativeSquare.exists_of_rebase B S hS q R' K'
    (algebraMap q.R R') (algebraMap q.K K') hloc hfrac hR'mem hK'mem w rfl wg rfl
    specialOver rfl genericOver rfl genericMapOver rfl j' hj' a' ha' k' hk' commute ?_
  -- The dotted arrow: the `R'`-point `x'`, over `Spec R'`, as the diagonal.
  let Zobj : ToBigFppfObj B S hS 𝒳 := ⟨⟨R'obj, x'⟩, hx'str⟩
  let Ztotal : (toCatFiberedInGroupoids B S hS 𝒳).val.obj :=
    toCatFiberedInGroupoidsObj B S hS Zobj
  have hpZ : (toCatFiberedInGroupoids B S hS 𝒳).val.p.obj Ztotal = R'obj :=
    toCatFiberedInGroupoids_p_obj B S hS Zobj
  let S0total : (toCatFiberedInGroupoids B S hS 𝒳).val.obj :=
    (k' ≫ q.x).hom.toFunctor.obj (Over.mk (𝟙 K'obj))
  set S0 : ToBigFppfObj B S hS 𝒳 :=
    (toCatFiberedInGroupoidsToObj B S hS 𝒳).obj S0total with hS0def
  have hpS0 : (toCatFiberedInGroupoids B S hS 𝒳).val.p.obj S0total = K'obj := by
    have h := congrArg (fun F : (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS K'obj).val.obj ⥤
        Stacks.AlgebraicGeometry.BigFppfOver B S hS => F.obj (Over.mk (𝟙 K'obj))) (k' ≫ q.x).hom.w
    exact h
  have hS0base : S0.base = K'obj := by
    have h := congrArg (fun F => F.obj S0total)
      (toCatFiberedInGroupoidsToObj_comp_proj B S hS 𝒳)
    simp only [Functor.comp_obj, toBigFppfProj_obj] at h
    exact h.trans hpS0
  obtain ⟨⟨bS, xS⟩, hxS⟩ := S0
  have hbS : bS = K'obj := hS0base
  subst hbS
  let v : (Over.map genericOver).obj (Over.mk (𝟙 K'obj)) ⟶ Over.mk (𝟙 Kobj) :=
    Over.mkIdTerminal.from _
  let φtotal : S0total ⟶ X0total := q.x.hom.toFunctor.map v
  let φobj0 : ToBigFppfHom ⟨⟨K'obj, xS⟩, hxS⟩
      ((toCatFiberedInGroupoidsToObj B S hS 𝒳).obj X0total) :=
    eqToHom hS0def ≫ (toCatFiberedInGroupoidsToObj B S hS 𝒳).map φtotal
  have hv : (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS Kobj).val.p.IsHomLift
      genericOver v := by
    refine CategoryTheory.IsHomLift.of_fac' _ genericOver v rfl rfl ?_
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    change v.left = genericOver
    rw [show v.left = ((Over.map genericOver).obj (Over.mk (𝟙 K'obj))).hom from
      Over.mkIdTerminal_from_left _, Over.map_obj_hom]
    simp
  have hlift : (toCatFiberedInGroupoids B S hS 𝒳).val.p.IsHomLift genericOver φtotal := by
    haveI := hv
    exact q.x.hom.preserves_isHomLift genericOver v
  have hpX0base : ((toCatFiberedInGroupoidsToObj B S hS 𝒳).obj X0total).base = Kobj := by
    rw [← hX0def]
  have hS0base' : ((toCatFiberedInGroupoidsToObj B S hS 𝒳).obj S0total).base = K'obj := by
    rw [← hS0def]
  have hlift2 : ((toCatFiberedInGroupoidsToObj B S hS 𝒳) ⋙
      (toBigFppfProj B S hS 𝒳)).IsHomLift genericOver φtotal :=
    (toCatFiberedInGroupoidsToObj_comp_proj B S hS 𝒳).symm ▸ hlift
  have hGtbasefac : (toBigFppfProj B S hS 𝒳).map
        ((toCatFiberedInGroupoidsToObj B S hS 𝒳).map φtotal) =
      eqToHom ((toBigFppfProj_obj B S hS 𝒳
        ((toCatFiberedInGroupoidsToObj B S hS 𝒳).obj S0total)).trans hS0base') ≫ genericOver ≫
        eqToHom (((toBigFppfProj_obj B S hS 𝒳
          ((toCatFiberedInGroupoidsToObj B S hS 𝒳).obj X0total)).trans hpX0base).symm) := by
    haveI := hlift2
    exact CategoryTheory.IsHomLift.fac'
      ((toCatFiberedInGroupoidsToObj B S hS 𝒳) ⋙ (toBigFppfProj B S hS 𝒳)) genericOver φtotal
  have hid : ∀ {T : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (p : T = T), eqToHom p = 𝟙 T := fun p => rfl
  have hGtbase : ((toCatFiberedInGroupoidsToObj B S hS 𝒳).map φtotal).base =
      eqToHom hS0base' ≫ genericOver ≫ eqToHom hpX0base.symm := by
    have h2 : eqToHom (toBigFppfProj_obj B S hS 𝒳
          ((toCatFiberedInGroupoidsToObj B S hS 𝒳).obj S0total)) ≫
          ((toCatFiberedInGroupoidsToObj B S hS 𝒳).map φtotal).base ≫
          eqToHom (toBigFppfProj_obj B S hS 𝒳
            ((toCatFiberedInGroupoidsToObj B S hS 𝒳).obj X0total)).symm =
        eqToHom ((toBigFppfProj_obj B S hS 𝒳
          ((toCatFiberedInGroupoidsToObj B S hS 𝒳).obj S0total)).trans hS0base') ≫ genericOver ≫
          eqToHom (((toBigFppfProj_obj B S hS 𝒳
            ((toCatFiberedInGroupoidsToObj B S hS 𝒳).obj X0total)).trans hpX0base).symm) :=
      (toBigFppfProj_map B S hS 𝒳
        ((toCatFiberedInGroupoidsToObj B S hS 𝒳).map φtotal)).symm.trans hGtbasefac
    have h3 := congrArg (fun t => eqToHom (toBigFppfProj_obj B S hS 𝒳
        ((toCatFiberedInGroupoidsToObj B S hS 𝒳).obj S0total)).symm ≫ t ≫
      eqToHom (toBigFppfProj_obj B S hS 𝒳
        ((toCatFiberedInGroupoidsToObj B S hS 𝒳).obj X0total))) h2
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp,
      Category.comp_id] at h3
    simp only [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp,
      Category.comp_id] at h3
    exact h3
  let φobj : ToBigFppfHom ⟨⟨K'obj, xS⟩, hxS⟩ ⟨⟨Kobj, x0⟩, hx0⟩ :=
    φobj0 ≫ eqToHom hX0def.symm
  have hbase_eqToHom : ∀ {a b : ToBigFppfObj B S hS 𝒳} (h : a = b),
      (eqToHom h).base = eqToHom (congrArg (·.base) h) := fun h => by cases h; rfl
  have hφbase : φobj.base = genericOver := by
    show (φobj0 ≫ eqToHom hX0def.symm).base = genericOver
    rw [show (φobj0 ≫ eqToHom hX0def.symm).base =
        φobj0.base ≫ (eqToHom hX0def.symm).base from rfl,
      show φobj0.base = (eqToHom hS0def).base ≫
          ((toCatFiberedInGroupoidsToObj B S hS 𝒳).map φtotal).base from rfl,
      hbase_eqToHom, hGtbase, hbase_eqToHom]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp,
      Category.comp_id]
    simp only [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp,
      Category.comp_id]
  let φfiber : xS ⟶ (𝒳.X.toSchPseudofunctor.map
      (Spec.map (CommRingCat.ofHom (algebraMap q.K K'))).op.toLoc).toFunctor.obj x0 :=
    φobj.fiber ≫ eqToHom (congrArg (fun f =>
      (𝒳.X.toSchPseudofunctor.map f.left.hom.op.toLoc).toFunctor.obj x0) hφbase)
  let mobj : ToBigFppfHom ⟨⟨K'obj, xS⟩, hxS⟩ Zobj := ⟨genericMapOver, φfiber ≫ hx'iso.inv⟩
  have hmobj : (toBigFppfProj B S hS 𝒳).IsHomLift genericMapOver mobj := by
    refine CategoryTheory.IsHomLift.of_fac' _ genericMapOver mobj
      (toBigFppfProj_obj B S hS 𝒳 ⟨⟨K'obj, xS⟩, hxS⟩)
      (toBigFppfProj_obj B S hS 𝒳 Zobj) ?_
    rw [toBigFppfProj_map]
  let mtotal : S0total ⟶ Ztotal :=
    (Functor.FullyFaithful.ofFullyFaithful
      (toCatFiberedInGroupoidsToObj B S hS 𝒳)).preimage
      ((eqToIso hS0def.symm).hom ≫ mobj ≫
        (eqToIso (toCatFiberedInGroupoidsToObj_obj B S hS Zobj)).inv)
  have hm : (toCatFiberedInGroupoids B S hS 𝒳).val.p.IsHomLift genericMapOver mtotal := by
    have key : ((toCatFiberedInGroupoidsToObj B S hS 𝒳) ⋙
        (toBigFppfProj B S hS 𝒳)).IsHomLift genericMapOver mtotal := by
      apply CategoryTheory.IsHomLift.of_fac'
        ((toCatFiberedInGroupoidsToObj B S hS 𝒳) ⋙ (toBigFppfProj B S hS 𝒳))
        genericMapOver mtotal
        (by rw [toCatFiberedInGroupoidsToObj_comp_proj]; exact hpS0)
        (by rw [toCatFiberedInGroupoidsToObj_comp_proj]; exact hpZ)
      rw [Functor.comp_map,
        (Functor.FullyFaithful.ofFullyFaithful
          (toCatFiberedInGroupoidsToObj B S hS 𝒳)).map_preimage]
      haveI := hmobj
      have hfac := CategoryTheory.IsHomLift.fac' (toBigFppfProj B S hS 𝒳) genericMapOver mobj
      have heqIsoHom : ∀ {X Y : ToBigFppfObj B S hS 𝒳} (h : X = Y),
          (eqToIso h).hom = eqToHom h := fun h => rfl
      have heqIsoInv : ∀ {X Y : ToBigFppfObj B S hS 𝒳} (h : X = Y),
          (eqToIso h).inv = eqToHom h.symm := fun h => rfl
      simp only [Functor.map_comp, heqIsoHom, heqIsoInv, eqToHom_map, Category.assoc,
        eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id, toBigFppfProj_obj,
        hfac]
      simp only [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp,
        Category.comp_id]
    exact Eq.mp (congrArg (fun F => F.IsHomLift genericMapOver mtotal)
      (toCatFiberedInGroupoidsToObj_comp_proj B S hS 𝒳)) key
  let fcat := (Stacks.AlgebraicGeometry.Stack.structureMorphism B S hS
    (⟨toCatFiberedInGroupoids B S hS 𝒳,
      isAlgebraicStack_toCatFiberedInGroupoids.{u, w} B S hS 𝒳 h𝒳 hA⟩ :
        Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, w} B S hS)).hom
  let Y0total : (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS
      (Over.mk (𝟙 (B.obj hS)))).val.obj :=
    (a' ≫ q.y).hom.toFunctor.obj (Over.mk (𝟙 R'obj))
  let FZ : (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS
      (Over.mk (𝟙 (B.obj hS)))).val.obj :=
    fcat.hom.toFunctor.obj Ztotal
  have hpY : (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS
      (Over.mk (𝟙 (B.obj hS)))).val.p.obj Y0total = R'obj := by
    have h := congrArg (fun F : (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS
        R'obj).val.obj ⥤ Stacks.AlgebraicGeometry.BigFppfOver B S hS => F.obj (Over.mk (𝟙 R'obj))) (a' ≫ q.y).hom.w
    exact h
  have hpF : (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS
      (Over.mk (𝟙 (B.obj hS)))).val.p.obj FZ = R'obj := by
    have h := congrArg (fun F : (toCatFiberedInGroupoids B S hS 𝒳).val.obj ⥤
        Stacks.AlgebraicGeometry.BigFppfOver B S hS => F.obj Ztotal) fcat.hom.w
    simp only [Functor.comp_obj] at h
    exact h.trans hpZ
  let b : Y0total ⟶ FZ :=
    Over.homMk (eqToHom (hpY.trans hpF.symm))
      (Limits.IsTerminal.hom_ext Over.mkIdTerminal _ _)
  have hb : (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS
      (Over.mk (𝟙 (B.obj hS)))).val.p.IsHomLift (𝟙 R'obj) b := by
    refine CategoryTheory.IsHomLift.of_fac' _ (𝟙 R'obj) b hpY hpF ?_
    show b.left = eqToHom hpY ≫ 𝟙 R'obj ≫ eqToHom hpF.symm
    rw [show b.left = eqToHom (hpY.trans hpF.symm) from rfl]
    simp only [Category.id_comp, Category.assoc, eqToHom_trans]
    rfl
  have hpS0' : (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS
      (Over.mk (𝟙 (B.obj hS)))).val.p.obj
        (((k' ≫ q.x) ≫ fcat).hom.toFunctor.obj (Over.mk (𝟙 K'obj))) = K'obj := by
    have h := congrArg (fun F : (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS
        K'obj).val.obj ⥤ Stacks.AlgebraicGeometry.BigFppfOver B S hS => F.obj (Over.mk (𝟙 K'obj)))
      ((k' ≫ q.x) ≫ fcat).hom.w
    exact h
  haveI := hm
  have hffac : (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS
        (Over.mk (𝟙 (B.obj hS)))).val.p.map (fcat.hom.toFunctor.map mtotal) =
      eqToHom hpS0' ≫ genericMapOver ≫ eqToHom hpF.symm := by
    haveI : (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS
        (Over.mk (𝟙 (B.obj hS)))).val.p.IsHomLift genericMapOver
        (fcat.hom.toFunctor.map mtotal) :=
      fcat.hom.preserves_isHomLift genericMapOver mtotal
    exact CategoryTheory.IsHomLift.fac' _ genericMapOver _
  have hpYdom : (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS
      (Over.mk (𝟙 (B.obj hS)))).val.p.obj
        ((a' ≫ q.y).hom.toFunctor.obj
          (j'.hom.toFunctor.obj (Over.mk (𝟙 K'obj)))) = K'obj := by
    have h := congrArg (fun F : (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS
        R'obj).val.obj ⥤ Stacks.AlgebraicGeometry.BigFppfOver B S hS =>
        F.obj (j'.hom.toFunctor.obj (Over.mk (𝟙 K'obj)))) (a' ≫ q.y).hom.w
    exact h
  have hyfac : (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS
        (Over.mk (𝟙 (B.obj hS)))).val.p.map
        ((a' ≫ q.y).hom.toFunctor.map
          (Over.mkIdTerminal.from (j'.hom.toFunctor.obj (Over.mk (𝟙 K'obj))))) =
      eqToHom hpYdom ≫ genericMapOver ≫ eqToHom hpY.symm := by
    haveI : (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS
        (Over.mk (𝟙 (B.obj hS)))).val.p.IsHomLift genericMapOver
        ((a' ≫ q.y).hom.toFunctor.map
          (Over.mkIdTerminal.from (j'.hom.toFunctor.obj (Over.mk (𝟙 K'obj))))) := by
      have hc := Stacks.CategoryTheory.Functor.TwoYoneda.isHomLift_map_slice
        (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS
          (Over.mk (𝟙 (B.obj hS)))).val.p (G := (a' ≫ q.y).hom)
        (Over.mkIdTerminal.from (j'.hom.toFunctor.obj (Over.mk (𝟙 K'obj))))
      have hleft : Over.Hom.left (Over.mkIdTerminal.from
          (j'.hom.toFunctor.obj (Over.mk (𝟙 K'obj)))) = genericMapOver := by
        have e1 : (Over.mkIdTerminal.from
            (j'.hom.toFunctor.obj (Over.mk (𝟙 K'obj)))).left =
            ((Over.map genericMapOver).obj (Over.mk (𝟙 K'obj))).hom :=
          Over.mkIdTerminal_from_left _
        show (Over.mkIdTerminal.from
          (j'.hom.toFunctor.obj (Over.mk (𝟙 K'obj)))).left = genericMapOver
        rw [e1, Over.map_obj_hom]
        show (𝟙 K'obj) ≫ genericMapOver = genericMapOver
        exact Category.id_comp _
      rw [hleft] at hc
      exact hc
    exact CategoryTheory.IsHomLift.fac' _ genericMapOver _
  have hbfac : (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS
        (Over.mk (𝟙 (B.obj hS)))).val.p.map b =
      eqToHom hpY ≫ 𝟙 R'obj ≫ eqToHom hpF.symm := by
    haveI := hb
    exact CategoryTheory.IsHomLift.fac' _ (𝟙 R'obj) b
  have hpγdom : ∀ (γ : (j' ≫ (a' ≫ q.y)) ⟶ ((k' ≫ q.x) ≫ fcat)),
      (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS
        (Over.mk (𝟙 (B.obj hS)))).val.p.obj
          ((j' ≫ (a' ≫ q.y)).hom.toFunctor.obj (Over.mk (𝟙 K'obj))) = K'obj := fun γ => by
    have h := congrArg (fun F : (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS
        K'obj).val.obj ⥤ Stacks.AlgebraicGeometry.BigFppfOver B S hS => F.obj (Over.mk (𝟙 K'obj)))
      (j' ≫ (a' ≫ q.y)).hom.w
    exact h
  have hpγcod : ∀ (γ : (j' ≫ (a' ≫ q.y)) ⟶ ((k' ≫ q.x) ≫ fcat)),
      (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS
        (Over.mk (𝟙 (B.obj hS)))).val.p.obj
          (((k' ≫ q.x) ≫ fcat).hom.toFunctor.obj (Over.mk (𝟙 K'obj))) = K'obj := fun γ => by
    have h := congrArg (fun F : (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS
        K'obj).val.obj ⥤ Stacks.AlgebraicGeometry.BigFppfOver B S hS => F.obj (Over.mk (𝟙 K'obj)))
      ((k' ≫ q.x) ≫ fcat).hom.w
    exact h
  have hγfac : ∀ (γ : (j' ≫ (a' ≫ q.y)) ⟶ ((k' ≫ q.x) ≫ fcat)),
      (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS
        (Over.mk (𝟙 (B.obj hS)))).val.p.map (γ.hom.toNatTrans.app (Over.mk (𝟙 K'obj))) =
      eqToHom (hpγdom γ) ≫ 𝟙 K'obj ≫ eqToHom (hpγcod γ).symm := fun γ => by
    haveI : (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS
        (Over.mk (𝟙 (B.obj hS)))).val.p.IsHomLift (𝟙 K'obj)
        (γ.hom.toNatTrans.app (Over.mk (𝟙 K'obj))) :=
      Stacks.CategoryTheory.CatFiberedInGroupoids.isHomLift_app γ (Over.mk (𝟙 K'obj))
    exact CategoryTheory.IsHomLift.fac' _ (𝟙 K'obj) _
  refine Stacks.CategoryTheory.CatFiberedInGroupoids.nonempty_dottedArrow_of_fiberObj genericMapOver hj'
    Ztotal hpZ mtotal hm b hb ?_
  apply Over.OverMorphism.ext
  show (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS
      (Over.mk (𝟙 (B.obj hS)))).val.p.map
      (((α_ j' a' q.y).inv ≫ (commute ▷ q.y) ≫ (α_ k' q.j q.y).hom ≫ (k' ◁ q.γ) ≫
        (α_ k' q.x fcat).inv).hom.app (Over.mk (𝟙 K'obj)) ≫
        fcat.hom.toFunctor.map mtotal) =
    (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS
      (Over.mk (𝟙 (B.obj hS)))).val.p.map
      ((a' ≫ q.y).hom.toFunctor.map
        (Over.mkIdTerminal.from (j'.hom.toFunctor.obj (Over.mk (𝟙 K'obj)))) ≫ b)
  rw [Functor.map_comp]
  have hL : (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS
        (Over.mk (𝟙 (B.obj hS)))).val.p.map
        (((α_ j' a' q.y).inv ≫ (commute ▷ q.y) ≫ (α_ k' q.j q.y).hom ≫ (k' ◁ q.γ) ≫
          (α_ k' q.x fcat).inv).hom.app (Over.mk (𝟙 K'obj)) ≫
          fcat.hom.toFunctor.map mtotal) =
      (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS
        (Over.mk (𝟙 (B.obj hS)))).val.p.map
        (((α_ j' a' q.y).inv ≫ (commute ▷ q.y) ≫ (α_ k' q.j q.y).hom ≫ (k' ◁ q.γ) ≫
          (α_ k' q.x fcat).inv).hom.toNatTrans.app (Over.mk (𝟙 K'obj))) ≫
        (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS
          (Over.mk (𝟙 (B.obj hS)))).val.p.map (fcat.hom.toFunctor.map mtotal) :=
    Functor.map_comp _ _ _
  refine Eq.trans hL ?_
  refine Eq.trans (congrArg₂ CategoryStruct.comp (hγfac _) hffac) ?_
  refine Eq.trans ?_ (congrArg₂ CategoryStruct.comp hyfac hbfac).symm
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp,
    Category.comp_id]
  simp only [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp,
    Category.comp_id]
  rfl

/-- The discrete valuative existence hypothesis of `valuative_existence_to_universallyClosed`
implies `StacksFrontier`'s `ValuativeCriterion.DiscreteExistence` for the structure morphism of
`toAlgebraicStack B S hS 𝒳`. -/
@[blueprint "def.stack_layer.stacks_bridge.discrete_existence"]
theorem discreteExistence_toAlgebraicStack
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) [IsLocallyNoetherian S]
    (𝒳 : StackOver S)
    (hft : dmFiniteTypeProperStacks.IsFiniteTypeStack 𝒳)
    (hΔ : dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal 𝒳.X)
    (hA : ∃ (A : SmoothAtlas 𝒳.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U)
    (hval : ∀ (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
        (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
        (sR : Spec (CommRingCat.of R) ⟶ S)
        (x : 𝒳.X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of K))⟩),
        𝒳.str x = Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ sR →
        ∃ (K' : Type u) (_ : Field K') (_ : Algebra K K')
          (R' : Type u) (_ : CommRing R') (_ : IsDomain R')
          (_ : ValuationRing R') (_ : Algebra R' K') (_ : IsFractionRing R' K')
          (_ : Algebra R R') (_ : Algebra R K')
          (_ : IsScalarTower R R' K') (_ : IsScalarTower R K K')
          (_ : IsLocalHom (algebraMap R R'))
          (x' : 𝒳.X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of R'))⟩),
          𝒳.str x' = Spec.map (CommRingCat.ofHom (algebraMap R R')) ≫ sR ∧
          Nonempty ((𝒳.X.toSchPseudofunctor.map
              (Spec.map (CommRingCat.ofHom (algebraMap R' K'))).op.toLoc).toFunctor.obj x' ≅
            (𝒳.X.toSchPseudofunctor.map
              (Spec.map (CommRingCat.ofHom (algebraMap K K'))).op.toLoc).toFunctor.obj x)) :
    Stacks.AlgebraicGeometry.Stack.ValuativeCriterion.DiscreteExistence B S hS
      (Stacks.AlgebraicGeometry.Stack.structureMorphism B S hS
        (toAlgebraicStack.{u, w} B S hS 𝒳 hft.isAlgebraicStack hA)) :=
  discreteExistence_of_small.{u, w} B S hS 𝒳 hft.isAlgebraicStack hA
    (exists_small_valuativeExtension B S 𝒳 hft hΔ hval)

end HodgeAtoms.Stack.StacksBridge






