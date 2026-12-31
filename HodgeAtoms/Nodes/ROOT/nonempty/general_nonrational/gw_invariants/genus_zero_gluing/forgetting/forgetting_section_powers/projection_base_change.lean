module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Scheme
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_inclusion
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans.liftStrongTrans_api
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift.catULift_map_api
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.isoP.api

public noncomputable section

open CategoryTheory CategoryTheory.Limits Bicategory AlgebraicGeometry Opposite
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option cleanup.letToHave false

/-- Pulling back a fibre inclusion along `f : V ⟶ T` agrees with the fibre inclusion of the
slice pullback along `Over.homMk f rfl`. -/
theorem inclFibre_pull_eq {S : Scheme.{0}}
    (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, 1})
    {V T : Scheme.{0}} (f : V ⟶ T) (g : T ⟶ S) (x : F.obj ⟨op (Over.mk g)⟩) :
    @Eq ((sliceExtension F).obj ⟨op V⟩)
      ((inclFibre (F := F) V (f ≫ g)).obj
        ((F.map (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g).op.toLoc).toFunctor.obj x))
      (((sliceExtension F).map f.op.toLoc).toFunctor.obj ((inclFibre (F := F) T g).obj x)) :=
  pullObj_mk (F := F) (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g) x

set_option backward.isDefEq.respectTransparency false in
/-- Naturality along a base-change arrow `Over.homMk f rfl` for the composite of the projection
2-isomorphism `hπ` and the pointwise lift comparison `eM`, over arbitrary target pseudofunctors
`X` and `N`. -/
theorem sliceProjection_hπ_nat
    {S : Scheme.{0}}
    {U₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    {M₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {X : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    {N : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {U : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (q : U₀ ⟶ M₀.comp catULift.{1})
    (iU : U₀ ⟶ (Over.forget S).op.toPseudofunctor.comp X)
    (iM : M₀ ⟶ (Over.forget S).op.toPseudofunctor.comp N)
    (jM : M₀.comp catULift.{1} ⟶
      (Over.forget S).op.toPseudofunctor.comp (N.comp catULift.{1}))
    (eU : X ⟶ U.comp catULift.{1})
    (π0 : U ⟶ N)
    (hπ : (iU ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft eU) ≫
        (Over.forget S).op.toPseudofunctor.whiskerLeft (liftStrongTrans.{1} π0) ≅
      q ≫ jM)
    (eM : ∀ T, jM.app T ≅ (liftStrongTrans.{1} iM).app T)
    (heM_nat : ∀ {a b : LocallyDiscrete (Over S)ᵒᵖ} (f : a ⟶ b),
      (M₀.comp catULift.{1}).map f ◁ (eM b).hom ≫ ((liftStrongTrans.{1} iM).naturality f).hom =
        (jM.naturality f).hom ≫ (eM a).hom ▷
          ((Over.forget S).op.toPseudofunctor.comp (N.comp catULift.{1})).map f)
    {V T : Scheme.{0}} (f : V ⟶ T) (g : T ⟶ S) (x : U₀.obj ⟨op (Over.mk g)⟩) :
    let fOver : Over.mk (f ≫ g) ⟶ Over.mk g := Over.homMk f rfl
    let uLoc : (⟨op (Over.mk g)⟩ : LocallyDiscrete (Over S)ᵒᵖ) ⟶
        ⟨op (Over.mk (f ≫ g))⟩ := fOver.op.toLoc
    let x' := (U₀.map uLoc).toFunctor.obj x
    ((hπ.hom.as.app ⟨op (Over.mk (f ≫ g))⟩).toNatTrans.app x').down ≫
      ((eM ⟨op (Over.mk (f ≫ g))⟩).hom.toNatTrans.app ((q.app ⟨op (Over.mk (f ≫ g))⟩).toFunctor.obj x')).down ≫
      (iM.app ⟨op (Over.mk (f ≫ g))⟩).toFunctor.map ((q.naturality uLoc).hom.toNatTrans.app x).down ≫
      (iM.naturality uLoc).hom.toNatTrans.app
        (ULiftHom.objDown.{1,1} ((q.app ⟨op (Over.mk g)⟩).toFunctor.obj x)) =
    (π0.app ⟨op V⟩).toFunctor.map
        ((eU.app ⟨op V⟩).toFunctor.map ((iU.naturality uLoc).hom.toNatTrans.app x)).down ≫
      (π0.app ⟨op V⟩).toFunctor.map
        ((eU.naturality f.op.toLoc).hom.toNatTrans.app ((iU.app ⟨op (Over.mk g)⟩).toFunctor.obj x)).down ≫
      (π0.naturality f.op.toLoc).hom.toNatTrans.app
        (ULiftHom.objDown.{1,1} ((eU.app ⟨op T⟩).toFunctor.obj ((iU.app ⟨op (Over.mk g)⟩).toFunctor.obj x))) ≫
      (N.map f.op.toLoc).toFunctor.map
        (((hπ.hom.as.app ⟨op (Over.mk g)⟩).toNatTrans.app x).down ≫
          ((eM ⟨op (Over.mk g)⟩).hom.toNatTrans.app ((q.app ⟨op (Over.mk g)⟩).toFunctor.obj x)).down) := by
  let abs := (Over.forget S).op.toPseudofunctor
  let fOver : Over.mk (f ≫ g) ⟶ Over.mk g := Over.homMk f rfl
  let uLoc : (⟨op (Over.mk g)⟩ : LocallyDiscrete (Over S)ᵒᵖ) ⟶
      ⟨op (Over.mk (f ≫ g))⟩ := fOver.op.toLoc
  let x' := (U₀.map uLoc).toFunctor.obj x
  have hlift_nat : ∀ {B : Type 1} [Bicategory.{0, 0} B] {F G : B ⥤ᵖ Cat.{0, 1}}
      (η : F ⟶ G) {a b : B} (u : a ⟶ b) (w : ULiftHom.{1} (F.obj a)),
      (((liftStrongTrans.{1} η).naturality u).hom.toNatTrans.app w).down =
        (η.naturality u).hom.toNatTrans.app (ULiftHom.objDown.{1,1} w) := by
    intro B _ F G η a b u w
    rw [liftStrongTrans_naturality]
    have h1 : ((catULift.{1}.mapComp (F.map u) (η.app b)).inv.toNatTrans.app w).down = 𝟙 _ :=
      congrArg ULift.down (catULift_mapComp_inv_app.{1} (F.map u) (η.app b) w)
    have h2 : ((catULift.{1}.map₂ (η.naturality u).hom).toNatTrans.app w).down =
        (η.naturality u).hom.toNatTrans.app (ULiftHom.objDown.{1,1} w) :=
      congrArg ULift.down (catULift_map₂_app.{1} (η.naturality u).hom w)
    have h3 : ((catULift.{1}.mapComp (η.app a) (G.map u)).hom.toNatTrans.app w).down = 𝟙 _ :=
      congrArg ULift.down (catULift_mapComp_hom_app.{1} (η.app a) (G.map u) w)
    change ((catULift.{1}.mapComp (F.map u) (η.app b)).inv.toNatTrans.app w).down ≫
        ((catULift.{1}.map₂ (η.naturality u).hom).toNatTrans.app w).down ≫
        ((catULift.{1}.mapComp (η.app a) (G.map u)).hom.toNatTrans.app w).down = _
    rw [h1, h2, h3, Category.id_comp, Category.comp_id]
  have hdown : ∀ {a b c : ULiftHom.{1} (N.obj ⟨op V⟩)}
      (u : a ⟶ b) (v : b ⟶ c), (u ≫ v).down = u.down ≫ v.down := fun _ _ => rfl
  have hmapM : ∀ {a b : ULiftHom.{1} (N.obj ⟨op T⟩)} (u : a ⟶ b),
      (((abs.comp (N.comp catULift.{1})).map uLoc).toFunctor.map u).down =
        (N.map f.op.toLoc).toFunctor.map u.down := fun _ => rfl
  have hhπ_nat :
      ((hπ.hom.as.app ⟨op (Over.mk (f ≫ g))⟩).toNatTrans.app x').down ≫
        ((jM.app ⟨op (Over.mk (f ≫ g))⟩).toFunctor.map ((q.naturality uLoc).hom.toNatTrans.app x)).down ≫
        ((jM.naturality uLoc).hom.toNatTrans.app ((q.app ⟨op (Over.mk g)⟩).toFunctor.obj x)).down =
      (π0.app ⟨op V⟩).toFunctor.map
          ((eU.app ⟨op V⟩).toFunctor.map ((iU.naturality uLoc).hom.toNatTrans.app x)).down ≫
        (π0.app ⟨op V⟩).toFunctor.map
          ((eU.naturality f.op.toLoc).hom.toNatTrans.app ((iU.app ⟨op (Over.mk g)⟩).toFunctor.obj x)).down ≫
        (π0.naturality f.op.toLoc).hom.toNatTrans.app
          (ULiftHom.objDown.{1,1} ((eU.app ⟨op T⟩).toFunctor.obj ((iU.app ⟨op (Over.mk g)⟩).toFunctor.obj x))) ≫
        (N.map f.op.toLoc).toFunctor.map
          ((hπ.hom.as.app ⟨op (Over.mk g)⟩).toNatTrans.app x).down := by
    have h := congrArg (fun τ => (τ.toNatTrans.app x).down) (hπ.hom.as.naturality uLoc)
    simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app] at h
    rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app,
      Pseudofunctor.StrongTrans.comp_naturality_hom_app,
      Pseudofunctor.StrongTrans.comp_naturality_hom_app] at h
    have hW1 : ((abs.whiskerLeft eU).naturality uLoc).hom.toNatTrans.app
          ((iU.app ⟨op (Over.mk g)⟩).toFunctor.obj x) =
        (eU.naturality f.op.toLoc).hom.toNatTrans.app
          ((iU.app ⟨op (Over.mk g)⟩).toFunctor.obj x) := by
      rw [Pseudofunctor.whiskerLeft_naturality]; rfl
    have hW2 : ((abs.whiskerLeft (liftStrongTrans.{1} π0)).naturality uLoc).hom.toNatTrans.app
          (((iU ≫ abs.whiskerLeft eU).app ⟨op (Over.mk g)⟩).toFunctor.obj x) =
        ((liftStrongTrans.{1} π0).naturality f.op.toLoc).hom.toNatTrans.app
          ((eU.app ⟨op T⟩).toFunctor.obj ((iU.app ⟨op (Over.mk g)⟩).toFunctor.obj x)) := by
      rw [Pseudofunctor.whiskerLeft_naturality]; rfl
    rw [hW1, hW2, CategoryTheory.Functor.map_comp] at h
    have hmapπ : ∀ {a b : ULiftHom.{1} (U.obj ⟨op V⟩)} (u : a ⟶ b),
        (((abs.whiskerLeft (liftStrongTrans.{1} π0)).app ⟨op (Over.mk (f ≫ g))⟩).toFunctor.map u).down =
          (π0.app ⟨op V⟩).toFunctor.map u.down := fun _ => rfl
    have hmapeU : ∀ {a b : X.obj ⟨op V⟩} (u : a ⟶ b),
        ((abs.whiskerLeft eU).app ⟨op (Over.mk (f ≫ g))⟩).toFunctor.map u =
          (eU.app ⟨op V⟩).toFunctor.map u := fun _ => rfl
    rw [hdown, hdown, hdown, hdown, hdown, hmapπ, hmapπ, hmapeU, hmapM] at h
    rw [hlift_nat π0 f.op.toLoc
      ((eU.app ⟨op T⟩).toFunctor.obj ((iU.app ⟨op (Over.mk g)⟩).toFunctor.obj x))] at h
    simpa only [Category.assoc] using h
  have heM_app :
      ((eM ⟨op (Over.mk (f ≫ g))⟩).hom.toNatTrans.app
          (((M₀.comp catULift.{1}).map uLoc).toFunctor.obj ((q.app ⟨op (Over.mk g)⟩).toFunctor.obj x))).down ≫
        (iM.naturality uLoc).hom.toNatTrans.app
          (ULiftHom.objDown.{1,1} ((q.app ⟨op (Over.mk g)⟩).toFunctor.obj x)) =
      ((jM.naturality uLoc).hom.toNatTrans.app ((q.app ⟨op (Over.mk g)⟩).toFunctor.obj x)).down ≫
        (N.map f.op.toLoc).toFunctor.map
          ((eM ⟨op (Over.mk g)⟩).hom.toNatTrans.app ((q.app ⟨op (Over.mk g)⟩).toFunctor.obj x)).down := by
    have h := congrArg (fun τ => (τ.toNatTrans.app ((q.app ⟨op (Over.mk g)⟩).toFunctor.obj x)).down)
      (heM_nat uLoc)
    simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app] at h
    rw [hdown, hdown, hmapM, hlift_nat iM uLoc ((q.app ⟨op (Over.mk g)⟩).toFunctor.obj x)] at h
    exact h
  have heM_q :
      ((jM.app ⟨op (Over.mk (f ≫ g))⟩).toFunctor.map ((q.naturality uLoc).hom.toNatTrans.app x)).down ≫
        ((eM ⟨op (Over.mk (f ≫ g))⟩).hom.toNatTrans.app
          (((M₀.comp catULift.{1}).map uLoc).toFunctor.obj ((q.app ⟨op (Over.mk g)⟩).toFunctor.obj x))).down =
      ((eM ⟨op (Over.mk (f ≫ g))⟩).hom.toNatTrans.app ((q.app ⟨op (Over.mk (f ≫ g))⟩).toFunctor.obj x')).down ≫
        (iM.app ⟨op (Over.mk (f ≫ g))⟩).toFunctor.map
          ((q.naturality uLoc).hom.toNatTrans.app x).down :=
    congrArg ULift.down
      ((eM ⟨op (Over.mk (f ≫ g))⟩).hom.toNatTrans.naturality ((q.naturality uLoc).hom.toNatTrans.app x))
  calc
    ((hπ.hom.as.app ⟨op (Over.mk (f ≫ g))⟩).toNatTrans.app x').down ≫
        ((eM ⟨op (Over.mk (f ≫ g))⟩).hom.toNatTrans.app ((q.app ⟨op (Over.mk (f ≫ g))⟩).toFunctor.obj x')).down ≫
        (iM.app ⟨op (Over.mk (f ≫ g))⟩).toFunctor.map ((q.naturality uLoc).hom.toNatTrans.app x).down ≫
        (iM.naturality uLoc).hom.toNatTrans.app
          (ULiftHom.objDown.{1,1} ((q.app ⟨op (Over.mk g)⟩).toFunctor.obj x))
      = ((hπ.hom.as.app ⟨op (Over.mk (f ≫ g))⟩).toNatTrans.app x').down ≫
          ((((eM ⟨op (Over.mk (f ≫ g))⟩).hom.toNatTrans.app ((q.app ⟨op (Over.mk (f ≫ g))⟩).toFunctor.obj x')).down ≫
            (iM.app ⟨op (Over.mk (f ≫ g))⟩).toFunctor.map ((q.naturality uLoc).hom.toNatTrans.app x).down) ≫
          (iM.naturality uLoc).hom.toNatTrans.app
            (ULiftHom.objDown.{1,1} ((q.app ⟨op (Over.mk g)⟩).toFunctor.obj x))) := by
        simp only [Category.assoc]
    _ = ((hπ.hom.as.app ⟨op (Over.mk (f ≫ g))⟩).toNatTrans.app x').down ≫
          ((jM.app ⟨op (Over.mk (f ≫ g))⟩).toFunctor.map ((q.naturality uLoc).hom.toNatTrans.app x)).down ≫
          (((eM ⟨op (Over.mk (f ≫ g))⟩).hom.toNatTrans.app
              (((M₀.comp catULift.{1}).map uLoc).toFunctor.obj ((q.app ⟨op (Over.mk g)⟩).toFunctor.obj x))).down ≫
            (iM.naturality uLoc).hom.toNatTrans.app
              (ULiftHom.objDown.{1,1} ((q.app ⟨op (Over.mk g)⟩).toFunctor.obj x))) := by
        rw [← heM_q, Category.assoc]
    _ = (((hπ.hom.as.app ⟨op (Over.mk (f ≫ g))⟩).toNatTrans.app x').down ≫
          ((jM.app ⟨op (Over.mk (f ≫ g))⟩).toFunctor.map ((q.naturality uLoc).hom.toNatTrans.app x)).down ≫
          ((jM.naturality uLoc).hom.toNatTrans.app ((q.app ⟨op (Over.mk g)⟩).toFunctor.obj x)).down) ≫
          (N.map f.op.toLoc).toFunctor.map
            ((eM ⟨op (Over.mk g)⟩).hom.toNatTrans.app ((q.app ⟨op (Over.mk g)⟩).toFunctor.obj x)).down := by
        rw [heM_app]; simp only [Category.assoc]
    _ = _ := by
        rw [hhπ_nat, CategoryTheory.Functor.map_comp]; simp only [Category.assoc]; rfl

set_option backward.isDefEq.respectTransparency false in
/-- Abstract version of `sliceProjection_iso_baseChange` over arbitrary target pseudofunctors
`X` and `N`, avoiding unfolding `sliceExtension` during the diagram chase. -/
theorem sliceProjection_iso_baseChange_abstract
    {S : Scheme.{0}}
    {U₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    {M₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {X : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    {N : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {U : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (q : U₀ ⟶ M₀.comp catULift.{1})
    (iU : U₀ ⟶ (Over.forget S).op.toPseudofunctor.comp X)
    (iM : M₀ ⟶ (Over.forget S).op.toPseudofunctor.comp N)
    (jM : M₀.comp catULift.{1} ⟶
      (Over.forget S).op.toPseudofunctor.comp (N.comp catULift.{1}))
    (eU : X ⟶ U.comp catULift.{1})
    (π0 : U ⟶ N)
    (incU : ∀ T : Over S, U₀.obj ⟨op T⟩ ⥤ X.obj ⟨op T.left⟩)
    (incM : ∀ T : Over S, M₀.obj ⟨op T⟩ ⥤ N.obj ⟨op T.left⟩)
    (hiU : ∀ T : Over S, (iU.app ⟨op T⟩).toFunctor = incU T)
    (hiM : ∀ T : Over S, (iM.app ⟨op T⟩).toFunctor = incM T)
    (pullU : ∀ {V T : Scheme.{0}} (f : V ⟶ T) (g : T ⟶ S) (x : U₀.obj ⟨op (Over.mk g)⟩),
      (incU (Over.mk (f ≫ g))).obj
        ((U₀.map (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g).op.toLoc).toFunctor.obj x) ⟶
      (X.map f.op.toLoc).toFunctor.obj ((incU (Over.mk g)).obj x))
    (pullM : ∀ {V T : Scheme.{0}} (f : V ⟶ T) (g : T ⟶ S) (y : M₀.obj ⟨op (Over.mk g)⟩),
      (incM (Over.mk (f ≫ g))).obj
        ((M₀.map (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g).op.toLoc).toFunctor.obj y) ⟶
      (N.map f.op.toLoc).toFunctor.obj ((incM (Over.mk g)).obj y))
    (hiU_nat : ∀ {V T : Scheme.{0}} (f : V ⟶ T) (g : T ⟶ S) (x : U₀.obj ⟨op (Over.mk g)⟩),
      (iU.naturality (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g).op.toLoc).hom.toNatTrans.app x =
        eqToHom (congrArg (fun F => F.obj
          ((U₀.map (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g).op.toLoc).toFunctor.obj x))
          (hiU (Over.mk (f ≫ g)))) ≫
        pullU f g x ≫
        (X.map f.op.toLoc).toFunctor.map
          (eqToHom (congrArg (fun F => F.obj x) (hiU (Over.mk g)).symm)))
    (hiM_nat : ∀ {V T : Scheme.{0}} (f : V ⟶ T) (g : T ⟶ S) (y : M₀.obj ⟨op (Over.mk g)⟩),
      (iM.naturality (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g).op.toLoc).hom.toNatTrans.app y =
        eqToHom (congrArg (fun F => F.obj
          ((M₀.map (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g).op.toLoc).toFunctor.obj y))
          (hiM (Over.mk (f ≫ g)))) ≫
        pullM f g y ≫
        (N.map f.op.toLoc).toFunctor.map
          (eqToHom (congrArg (fun F => F.obj y) (hiM (Over.mk g)).symm)))
    (hπ : (iU ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft eU) ≫
        (Over.forget S).op.toPseudofunctor.whiskerLeft (liftStrongTrans.{1} π0) ≅
      q ≫ jM)
    (eM : ∀ T, jM.app T ≅ (liftStrongTrans.{1} iM).app T)
    (heM_nat : ∀ {a b : LocallyDiscrete (Over S)ᵒᵖ} (f : a ⟶ b),
      (M₀.comp catULift.{1}).map f ◁ (eM b).hom ≫ ((liftStrongTrans.{1} iM).naturality f).hom =
        (jM.naturality f).hom ≫ (eM a).hom ▷
          ((Over.forget S).op.toPseudofunctor.comp (N.comp catULift.{1})).map f) :
    ∃ projIso : ∀ (T : Over S) (x : U₀.obj ⟨op T⟩),
      @Iso (N.obj ⟨op T.left⟩) _
        ((π0.app ⟨op T.left⟩).toFunctor.obj
          (ULiftHom.objDown.{1,1} ((eU.app ⟨op T.left⟩).toFunctor.obj
            ((incU T).obj x))))
        ((incM T).obj
          (ULiftHom.objDown.{1,1} ((q.app ⟨op T⟩).toFunctor.obj x))),
      (∀ (T : Over S) {x y : U₀.obj ⟨op T⟩} (ψ : x ⟶ y),
        (π0.app ⟨op T.left⟩).toFunctor.map
          ((eU.app ⟨op T.left⟩).toFunctor.map ((incU T).map ψ)).down ≫
          (projIso T y).hom =
          (projIso T x).hom ≫
            (incM T).map ((q.app ⟨op T⟩).toFunctor.map ψ).down) ∧
      (∀ {V T : Scheme.{0}} (f : V ⟶ T) (g : T ⟶ S) (x : U₀.obj ⟨op (Over.mk g)⟩),
        let fOver : Over.mk (f ≫ g) ⟶ Over.mk g := Over.homMk f rfl
        let x' := (U₀.map fOver.op.toLoc).toFunctor.obj x
        let z := (incU (Over.mk g)).obj x
        (π0.app ⟨op V⟩).toFunctor.map
            ((eU.app ⟨op V⟩).toFunctor.map (pullU f g x)).down ≫
          (π0.app ⟨op V⟩).toFunctor.map
            ((eU.naturality f.op.toLoc).hom.toNatTrans.app z).down ≫
          (π0.naturality f.op.toLoc).hom.toNatTrans.app
            (ULiftHom.objDown.{1,1} ((eU.app ⟨op T⟩).toFunctor.obj z)) ≫
          (N.map f.op.toLoc).toFunctor.map (projIso (Over.mk g) x).hom =
          (projIso (Over.mk (f ≫ g)) x').hom ≫
            (incM (Over.mk (f ≫ g))).map ((q.naturality fOver.op.toLoc).hom.toNatTrans.app x).down ≫
            pullM f g
              (ULiftHom.objDown.{1,1} ((q.app ⟨op (Over.mk g)⟩).toFunctor.obj x))) := by
  let e0 (T : Over S) (x : U₀.obj ⟨op T⟩) :
      @Iso (N.obj ⟨op T.left⟩) _
        ((π0.app ⟨op T.left⟩).toFunctor.obj
          (ULiftHom.objDown.{1,1} ((eU.app ⟨op T.left⟩).toFunctor.obj
            ((incU T).obj x))))
        ((π0.app ⟨op T.left⟩).toFunctor.obj
          (ULiftHom.objDown.{1,1} ((eU.app ⟨op T.left⟩).toFunctor.obj
            ((iU.app ⟨op T⟩).toFunctor.obj x)))) :=
    { hom := (π0.app ⟨op T.left⟩).toFunctor.map
        ((eU.app ⟨op T.left⟩).toFunctor.map (eqToHom (congrArg (fun F => F.obj x) (hiU T).symm))).down
      inv := (π0.app ⟨op T.left⟩).toFunctor.map
        ((eU.app ⟨op T.left⟩).toFunctor.map (eqToHom (congrArg (fun F => F.obj x) (hiU T)))).down
      hom_inv_id := by
        rw [← CategoryTheory.Functor.map_comp]
        change (π0.app ⟨op T.left⟩).toFunctor.map
          (((eU.app ⟨op T.left⟩).toFunctor.map (eqToHom (congrArg (fun F => F.obj x) (hiU T).symm)) ≫
            (eU.app ⟨op T.left⟩).toFunctor.map (eqToHom (congrArg (fun F => F.obj x) (hiU T)))).down) = _
        rw [← CategoryTheory.Functor.map_comp, eqToHom_trans, eqToHom_refl,
          CategoryTheory.Functor.map_id]
        exact CategoryTheory.Functor.map_id _ _
      inv_hom_id := by
        rw [← CategoryTheory.Functor.map_comp]
        change (π0.app ⟨op T.left⟩).toFunctor.map
          (((eU.app ⟨op T.left⟩).toFunctor.map (eqToHom (congrArg (fun F => F.obj x) (hiU T))) ≫
            (eU.app ⟨op T.left⟩).toFunctor.map (eqToHom (congrArg (fun F => F.obj x) (hiU T).symm))).down) = _
        rw [← CategoryTheory.Functor.map_comp, eqToHom_trans, eqToHom_refl,
          CategoryTheory.Functor.map_id]
        exact CategoryTheory.Functor.map_id _ _ }
  let e1 (T : Over S) (x : U₀.obj ⟨op T⟩) :
      @Iso (N.obj ⟨op T.left⟩) _
        ((π0.app ⟨op T.left⟩).toFunctor.obj
          (ULiftHom.objDown.{1,1} ((eU.app ⟨op T.left⟩).toFunctor.obj
            ((iU.app ⟨op T⟩).toFunctor.obj x))))
        (ULiftHom.objDown.{1,1} ((jM.app ⟨op T⟩).toFunctor.obj ((q.app ⟨op T⟩).toFunctor.obj x))) :=
    { hom := ((hπ.hom.as.app ⟨op T⟩).toNatTrans.app x).down
      inv := ((hπ.inv.as.app ⟨op T⟩).toNatTrans.app x).down
      hom_inv_id := congrArg (fun τ => ((τ.as.app ⟨op T⟩).toNatTrans.app x).down) hπ.hom_inv_id
      inv_hom_id := congrArg (fun τ => ((τ.as.app ⟨op T⟩).toNatTrans.app x).down) hπ.inv_hom_id }
  let e2 (T : Over S) (x : U₀.obj ⟨op T⟩) :
      @Iso (N.obj ⟨op T.left⟩) _
        (ULiftHom.objDown.{1,1} ((jM.app ⟨op T⟩).toFunctor.obj ((q.app ⟨op T⟩).toFunctor.obj x)))
        ((iM.app ⟨op T⟩).toFunctor.obj (ULiftHom.objDown.{1,1} ((q.app ⟨op T⟩).toFunctor.obj x))) :=
    { hom := ((eM ⟨op T⟩).hom.toNatTrans.app ((q.app ⟨op T⟩).toFunctor.obj x)).down
      inv := ((eM ⟨op T⟩).inv.toNatTrans.app ((q.app ⟨op T⟩).toFunctor.obj x)).down
      hom_inv_id := congrArg (fun τ => (τ.toNatTrans.app ((q.app ⟨op T⟩).toFunctor.obj x)).down)
        (eM ⟨op T⟩).hom_inv_id
      inv_hom_id := congrArg (fun τ => (τ.toNatTrans.app ((q.app ⟨op T⟩).toFunctor.obj x)).down)
        (eM ⟨op T⟩).inv_hom_id }
  let e3 (T : Over S) (x : U₀.obj ⟨op T⟩) :
      @Iso (N.obj ⟨op T.left⟩) _
        ((iM.app ⟨op T⟩).toFunctor.obj (ULiftHom.objDown.{1,1} ((q.app ⟨op T⟩).toFunctor.obj x)))
        ((incM T).obj (ULiftHom.objDown.{1,1} ((q.app ⟨op T⟩).toFunctor.obj x))) :=
    eqToIso (congrArg (fun F => F.obj (ULiftHom.objDown.{1,1} ((q.app ⟨op T⟩).toFunctor.obj x))) (hiM T))
  let projIso (T : Over S) (x : U₀.obj ⟨op T⟩) :=
    e0 T x ≪≫ e1 T x ≪≫ e2 T x ≪≫ e3 T x
  have heq_nat1 : ∀ {A B : Type 1} [Category.{1} A] [Category.{1} B]
      {F₁ F₂ : A ⥤ B} (he : F₁ = F₂) {a b : A} (ψ : a ⟶ b),
      F₁.map ψ ≫ eqToHom (congrArg (fun F => F.obj b) he) =
        eqToHom (congrArg (fun F => F.obj a) he) ≫ F₂.map ψ := by
    rintro _ _ _ _ _ _ rfl _ _ _; simp
  have heq_nat0 : ∀ {A B : Type 1} [Category.{0} A] [Category.{0} B]
      {F₁ F₂ : A ⥤ B} (he : F₁ = F₂) {a b : A} (ψ : a ⟶ b),
      F₁.map ψ ≫ eqToHom (congrArg (fun F => F.obj b) he) =
        eqToHom (congrArg (fun F => F.obj a) he) ≫ F₂.map ψ := by
    rintro _ _ _ _ _ _ rfl _ _ _; simp
  refine ⟨projIso, ?_, ?_⟩
  · intro T x y ψ
    have h0 : (π0.app ⟨op T.left⟩).toFunctor.map
          ((eU.app ⟨op T.left⟩).toFunctor.map ((incU T).map ψ)).down ≫
          (e0 T y).hom =
        (e0 T x).hom ≫ (π0.app ⟨op T.left⟩).toFunctor.map
          ((eU.app ⟨op T.left⟩).toFunctor.map ((iU.app ⟨op T⟩).toFunctor.map ψ)).down := by
      dsimp only [e0]
      rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
      change (π0.app ⟨op T.left⟩).toFunctor.map
          (((eU.app ⟨op T.left⟩).toFunctor.map ((incU T).map ψ) ≫
            (eU.app ⟨op T.left⟩).toFunctor.map (eqToHom (congrArg (fun F => F.obj y) (hiU T).symm))).down) =
        (π0.app ⟨op T.left⟩).toFunctor.map
          (((eU.app ⟨op T.left⟩).toFunctor.map (eqToHom (congrArg (fun F => F.obj x) (hiU T).symm)) ≫
            (eU.app ⟨op T.left⟩).toFunctor.map ((iU.app ⟨op T⟩).toFunctor.map ψ)).down)
      rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
        heq_nat1 (hiU T).symm ψ]
    have h1 : (π0.app ⟨op T.left⟩).toFunctor.map
          ((eU.app ⟨op T.left⟩).toFunctor.map ((iU.app ⟨op T⟩).toFunctor.map ψ)).down ≫
          (e1 T y).hom =
        (e1 T x).hom ≫ ((jM.app ⟨op T⟩).toFunctor.map ((q.app ⟨op T⟩).toFunctor.map ψ)).down :=
      congrArg ULift.down ((hπ.hom.as.app ⟨op T⟩).toNatTrans.naturality ψ)
    have h2 : ((jM.app ⟨op T⟩).toFunctor.map ((q.app ⟨op T⟩).toFunctor.map ψ)).down ≫
          (e2 T y).hom =
        (e2 T x).hom ≫ (iM.app ⟨op T⟩).toFunctor.map ((q.app ⟨op T⟩).toFunctor.map ψ).down :=
      congrArg ULift.down
        ((eM ⟨op T⟩).hom.toNatTrans.naturality ((q.app ⟨op T⟩).toFunctor.map ψ))
    have h3 : (iM.app ⟨op T⟩).toFunctor.map ((q.app ⟨op T⟩).toFunctor.map ψ).down ≫ (e3 T y).hom =
        (e3 T x).hom ≫ (incM T).map ((q.app ⟨op T⟩).toFunctor.map ψ).down :=
      heq_nat0 (hiM T) ((q.app ⟨op T⟩).toFunctor.map ψ).down
    simp only [projIso, Iso.trans_hom]
    rw [← Category.assoc, h0, Category.assoc, ← Category.assoc _ (e1 T y).hom, h1,
      Category.assoc, ← Category.assoc _ (e2 T y).hom, h2, Category.assoc, h3]
    simp only [Category.assoc]
  · intro V T f g x
    let fOver : Over.mk (f ≫ g) ⟶ Over.mk g := Over.homMk f rfl
    let uLoc : (⟨op (Over.mk g)⟩ : LocallyDiscrete (Over S)ᵒᵖ) ⟶
        ⟨op (Over.mk (f ≫ g))⟩ := fOver.op.toLoc
    let x' := (U₀.map uLoc).toFunctor.obj x
    let z := (incU (Over.mk g)).obj x
    have hHnat := @sliceProjection_hπ_nat S U₀ M₀ X N U
      q iU iM jM eU π0 hπ eM heM_nat V T f g x
    dsimp only at hHnat
    let eUa := eqToHom (congrArg (fun F => F.obj x) (hiU (Over.mk g)).symm)
    let eUb_symm := eqToHom (congrArg (fun F => F.obj x') (hiU (Over.mk (f ≫ g))).symm)
    let eMa_symm := eqToHom (congrArg (fun F => F.obj (ULiftHom.objDown.{1,1} ((q.app ⟨op (Over.mk g)⟩).toFunctor.obj x))) (hiM (Over.mk g)).symm)
    have hMb_comm :
        (iM.app ⟨op (Over.mk (f ≫ g))⟩).toFunctor.map ((q.naturality uLoc).hom.toNatTrans.app x).down ≫
          eqToHom (congrArg (fun F => F.obj ((M₀.map uLoc).toFunctor.obj
              (ULiftHom.objDown.{1,1} ((q.app ⟨op (Over.mk g)⟩).toFunctor.obj x))))
            (hiM (Over.mk (f ≫ g)))) =
        (e3 (Over.mk (f ≫ g)) x').hom ≫
          (incM (Over.mk (f ≫ g))).map ((q.naturality uLoc).hom.toNatTrans.app x).down :=
      heq_nat0 (hiM (Over.mk (f ≫ g))) ((q.naturality uLoc).hom.toNatTrans.app x).down
    have hcancel_M :
        (N.map f.op.toLoc).toFunctor.map eMa_symm ≫
          (N.map f.op.toLoc).toFunctor.map (e3 (Over.mk g) x).hom = 𝟙 _ := by
      dsimp only [e3, eqToIso.hom]
      rw [← CategoryTheory.Functor.map_comp, eqToHom_trans, eqToHom_refl,
        CategoryTheory.Functor.map_id]
    have hdownU : ∀ {a b c : ULiftHom.{1} (U.obj ⟨op V⟩)} (u : a ⟶ b) (v : b ⟶ c),
        (u ≫ v).down = u.down ≫ v.down := fun _ _ => rfl
    have hcancel_U :
        (e0 (Over.mk (f ≫ g)) x').hom ≫
          (π0.app ⟨op V⟩).toFunctor.map
            ((eU.app ⟨op V⟩).toFunctor.map ((iU.naturality uLoc).hom.toNatTrans.app x)).down =
        (π0.app ⟨op V⟩).toFunctor.map
            ((eU.app ⟨op V⟩).toFunctor.map (pullU f g x)).down ≫
          (π0.app ⟨op V⟩).toFunctor.map
            ((eU.app ⟨op V⟩).toFunctor.map
              ((X.map f.op.toLoc).toFunctor.map eUa)).down := by
      have h1 : eUb_symm ≫ (iU.naturality uLoc).hom.toNatTrans.app x =
          pullU f g x ≫ (X.map f.op.toLoc).toFunctor.map eUa := by
        rw [hiU_nat f g x, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
      have h2 := congrArg (fun k =>
        (π0.app ⟨op V⟩).toFunctor.map ((eU.app ⟨op V⟩).toFunctor.map k).down) h1
      rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
        hdownU, hdownU, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp] at h2
      exact h2
    have heU_down :
        (π0.app ⟨op V⟩).toFunctor.map
            ((eU.app ⟨op V⟩).toFunctor.map ((X.map f.op.toLoc).toFunctor.map eUa)).down ≫
          (π0.app ⟨op V⟩).toFunctor.map
            ((eU.naturality f.op.toLoc).hom.toNatTrans.app ((iU.app ⟨op (Over.mk g)⟩).toFunctor.obj x)).down =
        (π0.app ⟨op V⟩).toFunctor.map ((eU.naturality f.op.toLoc).hom.toNatTrans.app z).down ≫
          (π0.app ⟨op V⟩).toFunctor.map
            ((U.map f.op.toLoc).toFunctor.map
              ((eU.app ⟨op T⟩).toFunctor.map eUa).down) := by
      have h1 := (eU.naturality f.op.toLoc).hom.toNatTrans.naturality eUa
      have h2 := congrArg (fun k => (π0.app ⟨op V⟩).toFunctor.map k.down) h1
      rw [hdownU, hdownU, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp] at h2
      have hmapU : (((U.comp catULift.{1}).map f.op.toLoc).toFunctor.map
          ((eU.app ⟨op T⟩).toFunctor.map eUa)).down =
          (U.map f.op.toLoc).toFunctor.map ((eU.app ⟨op T⟩).toFunctor.map eUa).down :=
        congrArg ULift.down
          (catULift_map_map.{1} (U.map f.op.toLoc) ((eU.app ⟨op T⟩).toFunctor.map eUa))
      change _ ≫ _ = _ ≫ (π0.app ⟨op V⟩).toFunctor.map
        (((U.comp catULift.{1}).map f.op.toLoc).toFunctor.map
          ((eU.app ⟨op T⟩).toFunctor.map eUa)).down at h2
      rw [hmapU] at h2
      exact h2
    have hπ0_nat_eUa :
        (π0.app ⟨op V⟩).toFunctor.map
            ((U.map f.op.toLoc).toFunctor.map
              ((eU.app ⟨op T⟩).toFunctor.map eUa).down) ≫
          (π0.naturality f.op.toLoc).hom.toNatTrans.app
            (ULiftHom.objDown.{1,1} ((eU.app ⟨op T⟩).toFunctor.obj ((iU.app ⟨op (Over.mk g)⟩).toFunctor.obj x))) =
        (π0.naturality f.op.toLoc).hom.toNatTrans.app
            (ULiftHom.objDown.{1,1} ((eU.app ⟨op T⟩).toFunctor.obj z)) ≫
          (N.map f.op.toLoc).toFunctor.map (e0 (Over.mk g) x).hom :=
      (π0.naturality f.op.toLoc).hom.toNatTrans.naturality ((eU.app ⟨op T⟩).toFunctor.map eUa).down
    have hmap_proj :
        (N.map f.op.toLoc).toFunctor.map (projIso (Over.mk g) x).hom =
          (N.map f.op.toLoc).toFunctor.map (e0 (Over.mk g) x).hom ≫
          (N.map f.op.toLoc).toFunctor.map
            ((e1 (Over.mk g) x).hom ≫ (e2 (Over.mk g) x).hom) ≫
          (N.map f.op.toLoc).toFunctor.map (e3 (Over.mk g) x).hom := by
      have h1 : (projIso (Over.mk g) x).hom =
          (e0 (Over.mk g) x).hom ≫ ((e1 (Over.mk g) x).hom ≫ (e2 (Over.mk g) x).hom) ≫
            (e3 (Over.mk g) x).hom := by
        dsimp only [projIso, Iso.trans_hom]
        rw [Category.assoc]
      rw [h1, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
    have hfinal : ∀ {C : Type 1} [Category.{0} C]
        {X00 X0 X1 X2 X3 X4 X5 Y1 Y2 Y3 Y4 Y5 Y5' Y6 Y7 : C}
        (pU : X00 ⟶ X0) (eUz : X0 ⟶ X1) (πz : X1 ⟶ X2) (me0 : X2 ⟶ X3) (me12 : X3 ⟶ X4) (me3 : X4 ⟶ X5)
        (e0' : X00 ⟶ Y1) (e1' : Y1 ⟶ Y2) (e2' : Y2 ⟶ Y3) (iMq : Y3 ⟶ Y4) (iMn : Y4 ⟶ X4)
        (e3' : Y3 ⟶ Y5) (incq : Y5 ⟶ Y5') (pM : Y5' ⟶ X5)
        (piU : Y1 ⟶ Y6) (eUiU : Y6 ⟶ Y7) (πiU : Y7 ⟶ X3)
        (eUa1 : X0 ⟶ Y6) (eUa2 : X1 ⟶ Y7)
        (iM1 : Y4 ⟶ Y5') (iM2 : X5 ⟶ X4)
        (hπ0 : eUa2 ≫ πiU = πz ≫ me0)
        (heU : eUa1 ≫ eUiU = eUz ≫ eUa2)
        (hcU : e0' ≫ piU = pU ≫ eUa1)
        (hH : e1' ≫ e2' ≫ iMq ≫ iMn = piU ≫ eUiU ≫ πiU ≫ me12)
        (hiM : iMn = iM1 ≫ pM ≫ iM2)
        (hMb : iMq ≫ iM1 = e3' ≫ incq)
        (hcM : iM2 ≫ me3 = 𝟙 X5),
        pU ≫ eUz ≫ πz ≫ me0 ≫ me12 ≫ me3 = (e0' ≫ e1' ≫ e2' ≫ e3') ≫ incq ≫ pM := by
      intro C _ X00 X0 X1 X2 X3 X4 X5 Y1 Y2 Y3 Y4 Y5 Y5' Y6 Y7
        pU eUz πz me0 me12 me3 e0' e1' e2' iMq iMn e3' incq pM piU eUiU πiU eUa1 eUa2 iM1 iM2
        hπ0 heU hcU hH hiM hMb hcM
      calc
        pU ≫ eUz ≫ πz ≫ me0 ≫ me12 ≫ me3
          = pU ≫ eUz ≫ (πz ≫ me0) ≫ me12 ≫ me3 := by simp only [Category.assoc]
        _ = pU ≫ (eUz ≫ eUa2) ≫ πiU ≫ me12 ≫ me3 := by rw [← hπ0]; simp only [Category.assoc]
        _ = (pU ≫ eUa1) ≫ eUiU ≫ πiU ≫ me12 ≫ me3 := by rw [← heU]; simp only [Category.assoc]
        _ = e0' ≫ (piU ≫ eUiU ≫ πiU ≫ me12) ≫ me3 := by rw [← hcU]; simp only [Category.assoc]
        _ = e0' ≫ (e1' ≫ e2' ≫ iMq ≫ iMn) ≫ me3 := by rw [← hH]
        _ = (e0' ≫ e1' ≫ e2' ≫ (iMq ≫ iM1) ≫ pM) ≫ (iM2 ≫ me3) := by
            rw [hiM]; simp only [Category.assoc]
        _ = (e0' ≫ e1' ≫ e2' ≫ e3') ≫ incq ≫ pM := by
            rw [hMb, hcM, Category.comp_id]; simp only [Category.assoc]
    dsimp only
    rw [hmap_proj]
    exact hfinal
      ((π0.app ⟨op V⟩).toFunctor.map ((eU.app ⟨op V⟩).toFunctor.map (pullU f g x)).down)
      ((π0.app ⟨op V⟩).toFunctor.map ((eU.naturality f.op.toLoc).hom.toNatTrans.app z).down)
      ((π0.naturality f.op.toLoc).hom.toNatTrans.app
        (ULiftHom.objDown.{1,1} ((eU.app ⟨op T⟩).toFunctor.obj z)))
      ((N.map f.op.toLoc).toFunctor.map (e0 (Over.mk g) x).hom)
      ((N.map f.op.toLoc).toFunctor.map ((e1 (Over.mk g) x).hom ≫ (e2 (Over.mk g) x).hom))
      ((N.map f.op.toLoc).toFunctor.map (e3 (Over.mk g) x).hom)
      (e0 (Over.mk (f ≫ g)) x').hom
      (e1 (Over.mk (f ≫ g)) x').hom
      (e2 (Over.mk (f ≫ g)) x').hom
      ((iM.app ⟨op (Over.mk (f ≫ g))⟩).toFunctor.map ((q.naturality uLoc).hom.toNatTrans.app x).down)
      ((iM.naturality uLoc).hom.toNatTrans.app
        (ULiftHom.objDown.{1,1} ((q.app ⟨op (Over.mk g)⟩).toFunctor.obj x)))
      (e3 (Over.mk (f ≫ g)) x').hom
      ((incM (Over.mk (f ≫ g))).map ((q.naturality uLoc).hom.toNatTrans.app x).down)
      (pullM f g (ULiftHom.objDown.{1,1} ((q.app ⟨op (Over.mk g)⟩).toFunctor.obj x)))
      ((π0.app ⟨op V⟩).toFunctor.map
        ((eU.app ⟨op V⟩).toFunctor.map ((iU.naturality uLoc).hom.toNatTrans.app x)).down)
      ((π0.app ⟨op V⟩).toFunctor.map
        ((eU.naturality f.op.toLoc).hom.toNatTrans.app ((iU.app ⟨op (Over.mk g)⟩).toFunctor.obj x)).down)
      ((π0.naturality f.op.toLoc).hom.toNatTrans.app
        (ULiftHom.objDown.{1,1} ((eU.app ⟨op T⟩).toFunctor.obj ((iU.app ⟨op (Over.mk g)⟩).toFunctor.obj x))))
      ((π0.app ⟨op V⟩).toFunctor.map
        ((eU.app ⟨op V⟩).toFunctor.map ((X.map f.op.toLoc).toFunctor.map eUa)).down)
      ((π0.app ⟨op V⟩).toFunctor.map
        ((U.map f.op.toLoc).toFunctor.map ((eU.app ⟨op T⟩).toFunctor.map eUa).down))
      (eqToHom (congrArg (fun F => F.obj ((M₀.map uLoc).toFunctor.obj
        (ULiftHom.objDown.{1,1} ((q.app ⟨op (Over.mk g)⟩).toFunctor.obj x))))
        (hiM (Over.mk (f ≫ g)))))
      ((N.map f.op.toLoc).toFunctor.map eMa_symm)
      hπ0_nat_eUa heU_down hcancel_U hHnat
      (hiM_nat f g (ULiftHom.objDown.{1,1} ((q.app ⟨op (Over.mk g)⟩).toFunctor.obj x)))
      hMb_comm hcancel_M

set_option backward.isDefEq.respectTransparency false in
/-- Along `Over.homMk f rfl`, the naturality cell of a slice inclusion factors through
`eqToHom (inclFibre_pull_eq ...)`. -/
theorem isSliceInclusion_naturality_eqToHom {S : Scheme.{0}}
    (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, 1})
    (iF : F ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension F))
    (hF : IsSliceInclusion.{1, 0, w, 1} F iF)
    {V T : Scheme.{0}} (f : V ⟶ T) (g : T ⟶ S) (x : F.obj ⟨op (Over.mk g)⟩) :
    let fOver : Over.mk (f ≫ g) ⟶ Over.mk g := Over.homMk f rfl
    (iF.naturality fOver.op.toLoc).hom.toNatTrans.app x =
      eqToHom (congrArg (fun E => E.obj ((F.map fOver.op.toLoc).toFunctor.obj x))
        (hF.choose (Over.mk (f ≫ g)))) ≫
      eqToHom (inclFibre_pull_eq F f g x) ≫
      ((sliceExtension F).map f.op.toLoc).toFunctor.map
        (eqToHom (congrArg (fun E => E.obj x) (hF.choose (Over.mk g)).symm)) := by
  intro fOver
  have h1 := hF.choose_spec (c := g) (c' := f ≫ g) fOver x
  dsimp only at h1
  rw [isoP_homMk_hom (F := F) f x] at h1
  rw [eqToHom_refl]
  exact h1

/-- Universe-lifted version of `inclFibre_pull_eq` matching the codomain of a lifted
naturality morphism without unfolding `F.map`. -/
theorem inclFibre_pull_eq_down {S : Scheme.{0}}
    (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1})
    {V T : Scheme.{0}} (f : V ⟶ T) (g : T ⟶ S)
    (x : (F.comp catULift.{1}).obj ⟨op (Over.mk g)⟩) :
    @Eq ((sliceExtension F).obj ⟨op V⟩)
      ((inclFibre (F := F) V (f ≫ g)).obj
        (ULiftHom.objDown.{1, 1}
          (((F.comp catULift.{1}).map
            (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g).op.toLoc).toFunctor.obj x)))
      (((sliceExtension F).map f.op.toLoc).toFunctor.obj
        ((inclFibre (F := F) T g).obj (ULiftHom.objDown.{1, 1} x))) :=
  inclFibre_pull_eq F f g (ULiftHom.objDown.{1, 1} x)

/-- General base-change compatibility for projection comparison isomorphisms of a slice
presentation `(U₀, M₀, U, q, iU, iM, jM, eU, π0)`. -/
theorem sliceProjection_iso_baseChange
    {S : Scheme.{0}}
    {U₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    {M₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {U : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (q : U₀ ⟶ M₀.comp catULift.{1})
    (iU : U₀ ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension U₀))
    (iM : M₀ ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension M₀))
    (jM : M₀.comp catULift.{1} ⟶
      (Over.forget S).op.toPseudofunctor.comp ((sliceExtension M₀).comp catULift.{1}))
    (eU : sliceExtension U₀ ⟶ U.comp catULift.{1})
    (π0 : U ⟶ sliceExtension M₀)
    (hiU_all : IsSliceInclusion.{1, 0, 1, 1} U₀ iU)
    (hiM_all : IsSliceInclusion.{1, 0, 0, 1} M₀ iM)
    (hπ : (iU ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft eU) ≫
        (Over.forget S).op.toPseudofunctor.whiskerLeft (liftStrongTrans.{1} π0) ≅
      q ≫ jM)
    (eM : ∀ T, jM.app T ≅ (liftStrongTrans.{1} iM).app T)
    (heM_nat : ∀ {a b : LocallyDiscrete (Over S)ᵒᵖ} (f : a ⟶ b),
      (M₀.comp catULift.{1}).map f ◁ (eM b).hom ≫ ((liftStrongTrans.{1} iM).naturality f).hom =
        (jM.naturality f).hom ≫ (eM a).hom ▷
          ((Over.forget S).op.toPseudofunctor.comp ((sliceExtension M₀).comp catULift.{1})).map f) :
    ∃ projIso : ∀ (T : Over S) (x : U₀.obj ⟨op T⟩),
      @Iso ((sliceExtension M₀).obj ⟨op T.left⟩) _
        ((π0.app ⟨op T.left⟩).toFunctor.obj
          (ULiftHom.objDown.{1,1} ((eU.app ⟨op T.left⟩).toFunctor.obj
            ((inclFibre (F := U₀) T.left T.hom).obj x))))
        ((inclFibre (F := M₀) T.left T.hom).obj
          (ULiftHom.objDown.{1,1} ((q.app ⟨op T⟩).toFunctor.obj x))),
      (∀ (T : Over S) {x y : U₀.obj ⟨op T⟩} (ψ : x ⟶ y),
        (π0.app ⟨op T.left⟩).toFunctor.map
          ((eU.app ⟨op T.left⟩).toFunctor.map
            ((inclFibre (F := U₀) T.left T.hom).map ψ)).down ≫
          (projIso T y).hom =
          (projIso T x).hom ≫
            (inclFibre (F := M₀) T.left T.hom).map ((q.app ⟨op T⟩).toFunctor.map ψ).down) ∧
      (∀ {V T : Scheme.{0}} (f : V ⟶ T) (g : T ⟶ S) (x : U₀.obj ⟨op (Over.mk g)⟩),
        let fOver : Over.mk (f ≫ g) ⟶ Over.mk g := Over.homMk f rfl
        let x' := (U₀.map fOver.op.toLoc).toFunctor.obj x
        let z := (inclFibre (F := U₀) T g).obj x
        (π0.app ⟨op V⟩).toFunctor.map
            ((eU.app ⟨op V⟩).toFunctor.map (eqToHom (inclFibre_pull_eq U₀ f g x))).down ≫
          (π0.app ⟨op V⟩).toFunctor.map
            ((eU.naturality f.op.toLoc).hom.toNatTrans.app z).down ≫
          (π0.naturality f.op.toLoc).hom.toNatTrans.app
            (ULiftHom.objDown.{1,1} ((eU.app ⟨op T⟩).toFunctor.obj z)) ≫
          ((sliceExtension M₀).map f.op.toLoc).toFunctor.map (projIso (Over.mk g) x).hom =
          (projIso (Over.mk (f ≫ g)) x').hom ≫
            (inclFibre (F := M₀) V (f ≫ g)).map ((q.naturality fOver.op.toLoc).hom.toNatTrans.app x).down ≫
            eqToHom (inclFibre_pull_eq_down M₀ f g ((q.app ⟨op (Over.mk g)⟩).toFunctor.obj x))) :=
  @sliceProjection_iso_baseChange_abstract S U₀ M₀
    (sliceExtension U₀) (sliceExtension M₀) U
    q iU iM jM eU π0
    (fun T => inclFibre (F := U₀) T.left T.hom)
    (fun T => inclFibre (F := M₀) T.left T.hom)
    hiU_all.choose hiM_all.choose
    (fun f g x => eqToHom (inclFibre_pull_eq U₀ f g x))
    (fun f g y => eqToHom (inclFibre_pull_eq M₀ f g y))
    (fun f g x => isSliceInclusion_naturality_eqToHom U₀ iU hiU_all f g x)
    (fun f g y => isSliceInclusion_naturality_eqToHom M₀ iM hiM_all f g y)
    hπ eM heM_nat

end HodgeAtoms.Stack
