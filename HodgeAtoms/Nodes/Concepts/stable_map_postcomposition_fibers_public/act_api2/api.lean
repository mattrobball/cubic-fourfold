module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.act
import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.prestableMapPostcompAct_one
import all HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.act

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj

namespace HodgeAtoms

universe u r



namespace TargetPresheafAction

variable {S Y : Scheme.{u}} {sY : Y ⟶ S} {𝒢 : (Over S)ᵒᵖ ⥤ GrpCat.{r}}






end TargetPresheafAction



section ActionConstructions

variable {S Y : Scheme.{u}} {sY : Y ⟶ S} {𝒢 : (Over S)ᵒᵖ ⥤ GrpCat.{r}}

private theorem core_eq_of_of_eq {C : Type*} [Category C] {a b : Core C} (h : a.of = b.of) :
    a = b := by
  cases a; cases b; cases h; rfl








theorem markedMapPostcompAct_one (A : TargetPresheafAction sY 𝒢) (n : ℕ) (U : Over S) :
    markedMapPostcompAct A n U 1 = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (h_obj := fun X => ?_) (h_map := fun X X' φ => ?_)
  · apply core_eq_of_of_eq
    apply ObjectProperty.FullSubcategory.ext
    exact congrArg (fun F => F.obj X.of.obj) (prestableMapPostcompAct_one A n U)
  · exact markedMap_hom_eq_of_heq _ _ _ _ HEq.rfl

theorem markedMapPostcompAct_mul (A : TargetPresheafAction sY 𝒢) (n : ℕ)
    (U : Over S) (g₁ g₂ : 𝒢.obj (op U)) :
    markedMapPostcompAct A n U (g₁ * g₂) =
      markedMapPostcompAct A n U g₂ ⋙ markedMapPostcompAct A n U g₁ := by
  refine CategoryTheory.Functor.ext (h_obj := fun X => ?_) (h_map := fun X X' φ => ?_)
  · apply core_eq_of_of_eq
    apply ObjectProperty.FullSubcategory.ext
    exact congrArg (fun F => F.obj X.of.obj) (prestableMapPostcompAct_mul A n U g₁ g₂)
  · exact markedMap_hom_eq_of_heq _ _ _ _ HEq.rfl

theorem markedMapPostcompAct_pullback (A : TargetPresheafAction sY 𝒢) (n : ℕ)
    {U' U : Over S} (a : U' ⟶ U) (g : 𝒢.obj (op U)) :
    markedMapPostcompAct A n U g ⋙ markedMapPull sY n a =
      markedMapPull sY n a ⋙ markedMapPostcompAct A n U' (𝒢.map a.op g) := by
  refine CategoryTheory.Functor.ext (h_obj := fun X => ?_) (h_map := fun X X' φ => ?_)
  · apply core_eq_of_of_eq
    apply ObjectProperty.FullSubcategory.ext
    exact congrArg (fun F => F.obj X.of.obj) (prestableMapPostcompAct_pullback A n a g)
  · exact markedMap_hom_eq_of_heq _ _ _ _ (by
      simp only [markedMapPostcompAct, markedMapPull,
        Functor.comp_map, Functor.core_map_iso_hom, ObjectProperty.lift_map,
        ObjectProperty.homMk_hom, ObjectProperty.ι_map, PrestableMap.pullbackFunctor_map]
      dsimp only [PrestableMap.postcompFunctor]
      simp only [PrestableMap.pullbackMap_curve]
      rfl)



















end ActionConstructions

end HodgeAtoms
