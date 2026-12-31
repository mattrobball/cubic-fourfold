module

public import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor
import all HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor

public section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace HodgeAtoms.Stack

/-- Restricting a marked map in the slice pseudofunctor uses the marked-map pullback. -/
theorem markedMapSlicePseudofunctor_map_obj {S Y : Scheme.{u}} (sY : Y ⟶ S) (n : ℕ)
    {T T' : Over S} (a : T ⟶ T')
    (ξ : (markedMapSlicePseudofunctor sY n).obj (LocallyDiscrete.mk (op T'))) :
    ((markedMapSlicePseudofunctor sY n).map a.op.toLoc).toFunctor.obj ξ =
      (markedMapPull sY n a).obj ξ := by
  rfl

/-- Restricting a morphism of marked maps in the slice pseudofunctor uses `markedMapPull`. -/
theorem markedMapSlicePseudofunctor_map_map {S Y : Scheme.{u}} (sY : Y ⟶ S) (n : ℕ)
    {A B : LocallyDiscrete (Over S)ᵒᵖ} (f : A ⟶ B)
    {ξ₁ ξ₂ : (markedMapSlicePseudofunctor sY n).obj A}
    (φ : ξ₁ ⟶ ξ₂) :
    ((markedMapSlicePseudofunctor sY n).map f).toFunctor.map φ =
      (markedMapPull sY n f.as.unop).map φ := by
  rfl

/-- The composite restriction comparison of `markedMapSlicePseudofunctor` uses `markedMapPullComp`. -/
theorem markedMapSlicePseudofunctor_mapComp_hom_app {S Y : Scheme.{u}} (sY : Y ⟶ S) (n : ℕ)
    {A B C : LocallyDiscrete (Over S)ᵒᵖ} (f : A ⟶ B) (g : B ⟶ C)
    (ξ : (markedMapSlicePseudofunctor sY n).obj A) :
    ((markedMapSlicePseudofunctor sY n).mapComp f g).hom.toNatTrans.app ξ =
      (markedMapPullComp sY n f.as.unop g.as.unop).hom.app ξ := by
  rfl

/-- The identity restriction comparison of `markedMapSlicePseudofunctor` uses `markedMapPullId`. -/
theorem markedMapSlicePseudofunctor_mapId_app {S Y : Scheme.{u}} (sY : Y ⟶ S) (n : ℕ)
    (A : LocallyDiscrete (Over S)ᵒᵖ)
    (ξ : (markedMapSlicePseudofunctor sY n).obj A) :
    ((markedMapSlicePseudofunctor sY n).mapId A).hom.toNatTrans.app ξ =
      (markedMapPullId sY n A.as.unop).hom.app ξ := by
  rfl

end HodgeAtoms.Stack
