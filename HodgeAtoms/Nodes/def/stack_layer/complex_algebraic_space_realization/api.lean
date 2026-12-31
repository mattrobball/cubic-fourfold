module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.complex_algebraic_space_realization
public import Other.AlgebraicGeometry.ComplexPoint.Basic
import all HodgeAtoms.Nodes.«def».stack_layer.complex_algebraic_space_realization

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "AS" => Over (AlgSpace.ofScheme.obj S)

/-- The chart maps on complex points are natural in the scheme. -/
theorem complexAlgebraicSpaceSchemeMap_comp (U V : Over S) (p : V ⟶ U) {M : AS}
    (g : (Over.post AlgSpace.ofScheme).obj U ⟶ M) :
    complexAnalytification.map p ≫ complexAlgebraicSpaceSchemeMap U g =
      complexAlgebraicSpaceSchemeMap V ((Over.post AlgSpace.ofScheme).map p ≫ g) := by
  ext x
  apply Subtype.ext
  change M.left.obj.map (x.left ≫ p.left).op (g.left.hom.app (op U.left) (𝟙 U.left)) =
    M.left.obj.map x.left.op (g.left.hom.app (op V.left) (p.left ≫ 𝟙 U.left))
  rw [Category.comp_id, op_comp, Functor.map_comp]
  have h := ConcreteCategory.congr_hom (g.left.hom.naturality p.left.op) (𝟙 U.left)
  change g.left.hom.app (op V.left) (p.left ≫ 𝟙 U.left) =
    M.left.obj.map p.left.op (g.left.hom.app (op U.left) (𝟙 U.left)) at h
  rw [Category.comp_id] at h
  rw [h]
  rfl

/-- The identity chart map on a complex scheme followed by the induced map on the realization
is the chart map of that composite chart. This is the algebraic-space form of the naturality
of `complexAlgebraicSpaceSchemeMap` in the chart. -/
theorem schemeMap_comp_map {M : Over (AlgSpace.ofScheme.obj S)} (W : Over S)
    (h : (Over.post AlgSpace.ofScheme).obj W ⟶ M) :
    complexAlgebraicSpaceSchemeMap W (𝟙 ((Over.post AlgSpace.ofScheme).obj W)) ≫
        complexAlgebraicSpaceRealization.map h =
      complexAlgebraicSpaceSchemeMap W h := by
  ext w
  rw [ConcreteCategory.comp_apply]
  apply Subtype.ext
  change h.left.hom.app (op S) (((Over.post AlgSpace.ofScheme).obj W).left.obj.map w.left.op
    ((𝟙 ((Over.post AlgSpace.ofScheme).obj W) :
      (Over.post AlgSpace.ofScheme).obj W ⟶ (Over.post AlgSpace.ofScheme).obj W).left.hom.app
      (op W.left) (𝟙 W.left))) =
    M.left.obj.map w.left.op (h.left.hom.app (op W.left) (𝟙 W.left))
  rw [show ((𝟙 ((Over.post AlgSpace.ofScheme).obj W) :
      (Over.post AlgSpace.ofScheme).obj W ⟶ (Over.post AlgSpace.ofScheme).obj W).left.hom.app
      (op W.left) (𝟙 W.left)) =
    𝟙 W.left from rfl]
  have hnat := ConcreteCategory.congr_hom (h.left.hom.naturality w.left.op) (𝟙 W.left)
  change h.left.hom.app (op S) (((Over.post AlgSpace.ofScheme).obj W).left.obj.map w.left.op
      (𝟙 W.left)) =
    M.left.obj.map w.left.op (h.left.hom.app (op W.left) (𝟙 W.left)) at hnat
  rw [hnat]

end HodgeAtoms.Stack
