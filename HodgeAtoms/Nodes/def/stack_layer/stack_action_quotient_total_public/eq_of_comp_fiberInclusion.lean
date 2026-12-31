module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_mixed_quotient
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.category
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.pullback_is_fppf_g_torsor
public import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite AlgebraicGeometry
open CartesianMonoidalCategory MonoidalCategory
open scoped Bicategory MonObj

universe u

namespace HodgeAtoms.Stack

variable {S : Scheme.{u}} (G : Grp (Over S))







/-- Inclusion of a strict fibre detects equality of functors into it. -/
theorem eq_of_comp_fiberInclusion {C D B : Type*} [Category* C] [Category* D]
    [Category* B] {p : D ⥤ B} {b : B} {F H : C ⥤ p.Fiber b}
    (h : F ⋙ Functor.Fiber.fiberInclusion = H ⋙ Functor.Fiber.fiberInclusion) :
    F = H := by
  refine CategoryTheory.Functor.ext
    (fun x => Functor.Fiber.fiberInclusion_obj_inj (Functor.congr_obj h x)) ?_
  intro x y f
  apply (Functor.Fiber.fiberInclusion (p := p) (S := b)).map_injective
  simpa only [Functor.map_comp, eqToHom_map] using! Functor.congr_hom h f


section Torsors







end Torsors

end HodgeAtoms.Stack
