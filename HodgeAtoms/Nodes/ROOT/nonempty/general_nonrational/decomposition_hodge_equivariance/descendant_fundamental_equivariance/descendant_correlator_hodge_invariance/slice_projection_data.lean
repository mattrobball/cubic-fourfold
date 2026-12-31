module

public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans
import HodgeAtoms.Nodes.«def».stack_layer.lifted_square_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.slice_extension_point_over_mk

public section

open CategoryTheory Opposite Bicategory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- A projection square on the slice gives full functors covering the absolute family,
with a natural comparison over the base compatible with restriction. The functors
are those induced by the specified inclusion and equivalence. -/
theorem exists_sliceData_of_projection_square
    (S : Scheme.{0}) (M₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1})
    (U : SchPseudofunctor.{0}) (hU : ∀ b, IsGroupoid (U.obj b))
    (hM : ∀ b, IsGroupoid ((sliceExtension M₀).obj b))
    (π : U ⟶ sliceExtension M₀)
    (iM : M₀ ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension M₀))
    (jM : M₀.comp catULift.{1} ⟶
      (Over.forget S).op.toPseudofunctor.comp ((sliceExtension M₀).comp catULift.{1}))
    (U₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1})
    (p₀ : U₀ ⟶ M₀.comp catULift.{1})
    (iU : U₀ ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension U₀))
    (eU : sliceExtension U₀ ⟶ U.comp catULift.{1})
    (hiU : ∀ d : Over S, (iU.app ⟨op d⟩).toFunctor = inclFibre (F := U₀) d.left d.hom)
    (heU : ∀ T : Scheme.{0}, (eU.app ⟨op T⟩).toFunctor.IsEquivalence)
    (eM : ∀ T, jM.app T ≅ (liftStrongTrans.{1} iM).app T)
    (heM : ∀ {a b : LocallyDiscrete (Over S)ᵒᵖ} (f : a ⟶ b),
      (M₀.comp catULift.{1}).map f ◁ (eM b).hom ≫ ((liftStrongTrans.{1} iM).naturality f).hom =
        (jM.naturality f).hom ≫ (eM a).hom ▷
          ((Over.forget S).op.toPseudofunctor.comp ((sliceExtension M₀).comp catULift.{1})).map f)
    (sq : (iU ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft eU) ≫
        (Over.forget S).op.toPseudofunctor.whiskerLeft (liftStrongTrans.{1} π) ≅ p₀ ≫ jM) :
    let F₁ : ∀ d : Over S, U₀.obj ⟨op d⟩ ⥤ ULiftHom.{1} (U.obj ⟨op d.left⟩) := fun d =>
      (iU.app ⟨op d⟩).toFunctor ⋙ (eU.app ⟨op d.left⟩).toFunctor
    let J : ∀ d : Over S, U₀.obj ⟨op d⟩ ⥤ U.obj ⟨op d.left⟩ := fun d => F₁ d ⋙ ULiftHom.down
    (∀ d, (J d).Full) ∧
    (∀ (W : Scheme.{0}) (u : U.obj ⟨op W⟩), ∃ (a : W ⟶ S)
      (x : U₀.obj ⟨op (Over.mk a)⟩), Nonempty ((J (Over.mk a)).obj x ≅ u)) ∧
    ∃ θ : ∀ (d : Over S) (x : U₀.obj ⟨op d⟩),
        (π.app ⟨op d.left⟩).toFunctor.obj ((J d).obj x) ≅
          (iM.app ⟨op d⟩).toFunctor.obj
            (ULiftHom.objDown.{1, 1} ((p₀.app ⟨op d⟩).toFunctor.obj x)),
      (∀ (d : Over S) (x y : U₀.obj ⟨op d⟩) (χ : x ⟶ y),
        (π.app ⟨op d.left⟩).toFunctor.map ((J d).map χ) ≫ (θ d y).hom =
          (θ d x).hom ≫
            (iM.app ⟨op d⟩).toFunctor.map ((p₀.app ⟨op d⟩).toFunctor.map χ).down) ∧
      (∀ (W V : Scheme.{0}) (v : V ⟶ W) (a : W ⟶ S) (x : U₀.obj ⟨op (Over.mk a)⟩),
        ∃ κ : (J (Over.mk (v ≫ a))).obj
            ((U₀.map (Over.homMk v : Over.mk (v ≫ a) ⟶ Over.mk a).op.toLoc).toFunctor.obj x) ≅
            (U.map v.op.toLoc).toFunctor.obj ((J (Over.mk a)).obj x),
          (π.app ⟨op V⟩).toFunctor.map κ.hom ≫
              (π.naturality v.op.toLoc).hom.toNatTrans.app ((J (Over.mk a)).obj x) ≫
              ((sliceExtension M₀).map v.op.toLoc).toFunctor.map (θ (Over.mk a) x).hom =
            (θ (Over.mk (v ≫ a))
                ((U₀.map (Over.homMk v : Over.mk (v ≫ a) ⟶ Over.mk a).op.toLoc).toFunctor.obj
                  x)).hom ≫
              (iM.app ⟨op (Over.mk (v ≫ a))⟩).toFunctor.map
                ((p₀.naturality
                  (Over.homMk v : Over.mk (v ≫ a) ⟶ Over.mk a).op.toLoc).hom.toNatTrans.app
                    x).down ≫
              (iM.naturality
                (Over.homMk v : Over.mk (v ≫ a) ⟶ Over.mk a).op.toLoc).hom.toNatTrans.app
                  (ULiftHom.objDown.{1, 1} ((p₀.app ⟨op (Over.mk a)⟩).toFunctor.obj x))) := by
  intro F₁ J
  let P₀ : ∀ d : Over S, U₀.obj ⟨op d⟩ ⥤ ULiftHom.{1} (M₀.obj ⟨op d⟩) := fun d =>
    (p₀.app ⟨op d⟩).toFunctor
  let N : ∀ d : Over S, ULiftHom.{1} (M₀.obj ⟨op d⟩) ⥤
      ULiftHom.{1} ((sliceExtension M₀).obj ⟨op d.left⟩) := fun d => (jM.app ⟨op d⟩).toFunctor
  let I₁ : ∀ d : Over S, ULiftHom.{1} (M₀.obj ⟨op d⟩) ⥤
      ULiftHom.{1} ((sliceExtension M₀).obj ⟨op d.left⟩) := fun d =>
    ULiftHom.down ⋙ (iM.app ⟨op d⟩).toFunctor ⋙ ULiftHom.up
  let Lπ : ∀ W : Scheme.{0}, ULiftHom.{1} (U.obj ⟨op W⟩) ⥤
      ULiftHom.{1} ((sliceExtension M₀).obj ⟨op W⟩) := fun W =>
    ULiftHom.down ⋙ (π.app ⟨op W⟩).toFunctor ⋙ ULiftHom.up
  let sqc : ∀ (d : Over S) (x : U₀.obj ⟨op d⟩),
      (Lπ d.left).obj ((F₁ d).obj x) ⟶ (N d).obj ((P₀ d).obj x) := fun d x =>
    (sq.hom.as.app ⟨op d⟩).toNatTrans.app x
  have sqc_nat : ∀ (d : Over S) (x y : U₀.obj ⟨op d⟩) (χ : x ⟶ y),
      (Lπ d.left).map ((F₁ d).map χ) ≫ sqc d y = sqc d x ≫ (N d).map ((P₀ d).map χ) :=
    fun d x y χ => (sq.hom.as.app ⟨op d⟩).toNatTrans.naturality χ
  let eMc : ∀ (d : Over S) (y : ULiftHom.{1} (M₀.obj ⟨op d⟩)), (N d).obj y ⟶ (I₁ d).obj y :=
    fun d y => (eM ⟨op d⟩).hom.toNatTrans.app y
  have eMc_nat : ∀ (d : Over S) (y y' : ULiftHom.{1} (M₀.obj ⟨op d⟩)) (f : y ⟶ y'),
      (N d).map f ≫ eMc d y' = eMc d y ≫ (I₁ d).map f :=
    fun d y y' f => (eM ⟨op d⟩).hom.toNatTrans.naturality f
  have hiUfull : ∀ d : Over S, (iU.app ⟨op d⟩).toFunctor.Full := fun d => by
    rw [hiU d]; exact inclFibre_full _ _
  have heUF : ∀ W : Scheme.{0}, ((eU.app ⟨op W⟩).toFunctor :
      (sliceExtension U₀).obj ⟨op W⟩ ⥤ ULiftHom.{1} (U.obj ⟨op W⟩)).IsEquivalence :=
    fun W => heU W
  have hJ : ∀ d, (J d).Full := fun d => by
    have := hiUfull d
    have := heUF d.left
    have h1 : (F₁ d).Full := Functor.Full.comp (C := U₀.obj ⟨op d⟩)
      (D := (sliceExtension U₀).obj ⟨op d.left⟩) (E := ULiftHom.{1} (U.obj ⟨op d.left⟩))
      (iU.app ⟨op d⟩).toFunctor (eU.app ⟨op d.left⟩).toFunctor
    have h2 : (ULiftHom.down : ULiftHom.{1} (U.obj ⟨op d.left⟩) ⥤ U.obj ⟨op d.left⟩).Full :=
      { map_surjective := fun f => ⟨ULift.up f, rfl⟩ }
    exact Functor.Full.comp (F₁ d) (ULiftHom.down :
      ULiftHom.{1} (U.obj ⟨op d.left⟩) ⥤ U.obj ⟨op d.left⟩)
  have hess : ∀ (W : Scheme.{0}) (u : U.obj ⟨op W⟩), ∃ (a : W ⟶ S)
      (x : U₀.obj ⟨op (Over.mk a)⟩), Nonempty ((J (Over.mk a)).obj x ≅ u) := by
    intro W u
    have := heUF W
    let E : (sliceExtension U₀).obj ⟨op W⟩ ⥤ ULiftHom.{1} (U.obj ⟨op W⟩) :=
      (eU.app ⟨op W⟩).toFunctor
    have : E.IsEquivalence := heUF W
    obtain ⟨a, x, ⟨e⟩⟩ := sliceExtension_point_over_mk W (E.objPreimage (ULiftHom.objUp u))
    have e₁ : (iU.app ⟨op (Over.mk a)⟩).toFunctor.obj x = (inclFibre (F := U₀) W a).obj x :=
      congrArg (fun F : _ ⥤ _ => F.obj x) (hiU (Over.mk a))
    exact ⟨a, x, ⟨ULiftHom.down.mapIso (E.mapIso (eqToIso e₁ ≪≫ e.symm) ≪≫
      E.objObjPreimageIso (ULiftHom.objUp u))⟩⟩
  let τ : ∀ (d : Over S) (x : U₀.obj ⟨op d⟩),
      (π.app ⟨op d.left⟩).toFunctor.obj ((J d).obj x) ⟶
        (iM.app ⟨op d⟩).toFunctor.obj (ULiftHom.objDown.{1, 1} ((P₀ d).obj x)) := fun d x =>
    (sqc d x ≫ eMc d ((P₀ d).obj x)).down
  have hτ : ∀ d x, IsIso (τ d x) := fun d x => by
    have := hM ⟨op d.left⟩
    exact IsGroupoid.all_isIso (C := (sliceExtension M₀).obj ⟨op d.left⟩) (τ d x)
  refine ⟨hJ, hess, fun d x => @asIso _ _ _ _ (τ d x) (hτ d x), ?_, ?_⟩
  · intro d x y χ
    have key : (Lπ d.left).map ((F₁ d).map χ) ≫ sqc d y ≫ eMc d ((P₀ d).obj y) =
        (sqc d x ≫ eMc d ((P₀ d).obj x)) ≫ (I₁ d).map ((P₀ d).map χ) := by
      rw [reassoc_of% (sqc_nat d x y χ), eMc_nat, Category.assoc]
    exact congrArg ULift.down key
  · intro W V v a x
    have := hU ⟨op V⟩
    let fv : Over.mk (v ≫ a) ⟶ Over.mk a := Over.homMk v
    let k := (((iU ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft eU).naturality
        fv.op.toLoc).hom.toNatTrans.app x).down
    refine ⟨@asIso _ _ _ _ k (IsGroupoid.all_isIso k), ?_⟩
    exact liftedSquare_restriction (Over.forget S).op.toPseudofunctor
      (iU ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft eU) π p₀ jM iM sq.hom eM heM
      (fun d x => τ d.as.unop x) (fun _ _ => rfl) fv.op.toLoc x

end HodgeAtoms.Stack
