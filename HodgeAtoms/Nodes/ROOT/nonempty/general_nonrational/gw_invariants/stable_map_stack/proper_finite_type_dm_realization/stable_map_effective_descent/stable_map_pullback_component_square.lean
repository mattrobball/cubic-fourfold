module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».concept.stable_map_polarization
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import TauCeti.AlgebraicGeometry.RelativeProj.Basic
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.Pullback
public import TauCeti.AlgebraicGeometry.LineBundle.Power
public import HodgeAtoms.Nodes.def.stack_layer.stable_map_slice_pseudofunctor
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor.is_prestack

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory

universe u

namespace HodgeAtoms.HilbertGraph

private lemma markedComponent_isPullback {B0 Y1 : Scheme.{u}} (sY : Y1 ⟶ B0) (n : ℕ)
    {T T' : Over B0} (a : T' ⟶ T) (X : MarkedMapObject sY T.hom n)
    (Z : MarkedMapObject sY T'.hom n) (ψ : Z ⟶ (markedMapPull sY n a).obj X) :
    IsPullback (ψ.iso.hom.hom.curve.hom ≫ pullback.fst X.of.obj.curve.toBase a.left)
      Z.of.obj.curve.toBase X.of.obj.curve.toBase a.left := by
  let e : Z.of.obj.curve.total ≅ pullback X.of.obj.curve.toBase a.left :=
    { hom := ψ.iso.hom.hom.curve.hom
      inv := ψ.iso.inv.hom.curve.hom
      hom_inv_id := MarkedMapPrestack.curve_hom_inv ψ
      inv_hom_id := MarkedMapPrestack.curve_inv_hom ψ }
  have hsnd : e.hom ≫ pullback.snd X.of.obj.curve.toBase a.left =
      Z.of.obj.curve.toBase := ψ.iso.hom.hom.curve.hom_comp_toBase
  refine IsPullback.of_iso_pullback ⟨?_⟩ e rfl hsnd
  exact (Category.assoc _ _ _).trans ((congrArg (e.hom ≫ ·) pullback.condition).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ a.left) hsnd)))

private lemma markedComponent_marking {B0 Y1 : Scheme.{u}} (sY : Y1 ⟶ B0) (n : ℕ)
    {T T' : Over B0} (a : T' ⟶ T) (X : MarkedMapObject sY T.hom n)
    (Z : MarkedMapObject sY T'.hom n) (ψ : Z ⟶ (markedMapPull sY n a).obj X) (k : Fin n) :
    Z.of.obj.curve.marking k ≫ ψ.iso.hom.hom.curve.hom ≫
        pullback.fst X.of.obj.curve.toBase a.left =
      a.left ≫ X.of.obj.curve.marking k := by
  have h : Z.of.obj.curve.marking k ≫ ψ.iso.hom.hom.curve.hom =
      (X.of.obj.curve.pullback a.left).marking k :=
    ψ.iso.hom.hom.curve.marking_comp_hom k
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans
    (X.of.obj.curve.pullback_marking_fst a.left k))

private lemma markedComponent_map {B0 Y1 : Scheme.{u}} (sY : Y1 ⟶ B0) (n : ℕ)
    {T T' : Over B0} (a : T' ⟶ T) (X : MarkedMapObject sY T.hom n)
    (Z : MarkedMapObject sY T'.hom n) (ψ : Z ⟶ (markedMapPull sY n a).obj X) :
    (ψ.iso.hom.hom.curve.hom ≫ pullback.fst X.of.obj.curve.toBase a.left) ≫
        (X.of.obj.map ≫ pullback.fst sY T.hom) =
      Z.of.obj.map ≫ pullback.fst sY T'.hom := by
  have h₁ : ψ.iso.hom.hom.curve.hom ≫ ((markedMapPull sY n a).obj X).of.obj.map =
      Z.of.obj.map := ψ.iso.hom.hom.hom_comp_map
  have h₂ := MarkedMapPrestack.pull_map_fst a X
  exact (Category.assoc _ _ _).trans ((congrArg (ψ.iso.hom.hom.curve.hom ≫ ·) h₂.symm).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ pullback.fst sY T'.hom) h₁)))

/-- The curve map of one component of a descent-data isomorphism: for stable maps `ξ` over `T`
and `η` over `T'`, a morphism `a : T' ⟶ T` and an isomorphism from the restriction of `ξ` along
`a` to `η`, the composite of the inverse curve isomorphism with the first projection. -/
@[blueprint "stable_map_component_map"]
def stableMapComponentMap {B0 Y1 : Scheme.{u}} (sY : Y1 ⟶ B0) (n : ℕ)
    {T T' : Over B0} (a : T' ⟶ T)
    (ξ : (stableMapSlicePseudofunctor sY n).obj ⟨op T⟩)
    (η : (stableMapSlicePseudofunctor sY n).obj ⟨op T'⟩)
    (φ : ((stableMapSlicePseudofunctor sY n).map a.op.toLoc).toFunctor.obj ξ ≅ η) :
    η.obj.of.obj.curve.total ⟶ ξ.obj.of.obj.curve.total :=
  φ.inv.hom.iso.hom.hom.curve.hom ≫ pullback.fst ξ.obj.of.obj.curve.toBase a.left

variable {B0 Y1 : Scheme.{u}} (sY : Y1 ⟶ B0) (n : ℕ) {T T' : Over B0} (a : T' ⟶ T)
    (ξ : (stableMapSlicePseudofunctor sY n).obj ⟨op T⟩)
    (η : (stableMapSlicePseudofunctor sY n).obj ⟨op T'⟩)
    (φ : ((stableMapSlicePseudofunctor sY n).map a.op.toLoc).toFunctor.obj ξ ≅ η)

/-- The unfolding equation of `stableMapComponentMap`. -/
theorem stableMapComponentMap_def :
    stableMapComponentMap sY n a ξ η φ =
      φ.inv.hom.iso.hom.hom.curve.hom ≫
        pullback.fst ξ.obj.of.obj.curve.toBase a.left := by
  rfl

/-- The square of `stableMapComponentMap` with the curve structure morphisms is Cartesian. -/
theorem stableMapComponentMap_isPullback :
    IsPullback (stableMapComponentMap sY n a ξ η φ) η.obj.of.obj.curve.toBase
      ξ.obj.of.obj.curve.toBase a.left :=
  markedComponent_isPullback sY n a ξ.obj η.obj φ.inv.hom

/-- `stableMapComponentMap` carries markings to markings. -/
theorem stableMapComponentMap_marking (k : Fin n) :
    η.obj.of.obj.curve.marking k ≫ stableMapComponentMap sY n a ξ η φ =
      a.left ≫ ξ.obj.of.obj.curve.marking k :=
  markedComponent_marking sY n a ξ.obj η.obj φ.inv.hom k

/-- `stableMapComponentMap` commutes with the maps to the target. -/
theorem stableMapComponentMap_map :
    stableMapComponentMap sY n a ξ η φ ≫ (ξ.obj.of.obj.map ≫ pullback.fst sY T.hom) =
      η.obj.of.obj.map ≫ pullback.fst sY T'.hom :=
  markedComponent_map sY n a ξ.obj η.obj φ.inv.hom

/-- One component of a descent-data isomorphism is a Cartesian square of curves: for stable
maps ξ over T and η over T' in the stable-map slice pseudofunctor over B0, a morphism
a : T' ⟶ T of schemes over B0, and an isomorphism from the restriction of ξ along a to η,
there is a morphism c from the curve of η to the curve of ξ whose square with the structure
morphisms and a.left is Cartesian, which carries every marking of η to the corresponding
marking of ξ over a.left, and which commutes with the maps to Y₁. -/
@[blueprint "stable_map_pullback_component_square"]
theorem stableMapPullbackComponentSquare {B0 Y1 : Scheme.{u}} (sY : Y1 ⟶ B0) (n : ℕ)
    {T T' : Over B0} (a : T' ⟶ T)
    (ξ : (stableMapSlicePseudofunctor sY n).obj ⟨op T⟩)
    (η : (stableMapSlicePseudofunctor sY n).obj ⟨op T'⟩)
    (φ : ((stableMapSlicePseudofunctor sY n).map a.op.toLoc).toFunctor.obj ξ ≅ η) :
    ∃ c : η.obj.of.obj.curve.total ⟶ ξ.obj.of.obj.curve.total,
      IsPullback c η.obj.of.obj.curve.toBase ξ.obj.of.obj.curve.toBase a.left ∧
      (∀ k, η.obj.of.obj.curve.marking k ≫ c = a.left ≫ ξ.obj.of.obj.curve.marking k) ∧
      c ≫ (ξ.obj.of.obj.map ≫ pullback.fst sY T.hom) =
        η.obj.of.obj.map ≫ pullback.fst sY T'.hom :=
  ⟨stableMapComponentMap sY n a ξ η φ, stableMapComponentMap_isPullback sY n a ξ η φ,
    stableMapComponentMap_marking sY n a ξ η φ, stableMapComponentMap_map sY n a ξ η φ⟩

end HodgeAtoms.HilbertGraph
