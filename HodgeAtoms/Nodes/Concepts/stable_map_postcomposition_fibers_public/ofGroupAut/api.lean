module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.act
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.ofGroupAut
import all HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.act
import all HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.ofGroupAut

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




























/-- For a group acting on `Y` over `S` by automorphisms, evaluation at marking `i` into `Y`
is equivariant. -/
theorem groupAut_postcomp_eval_target {S Y : Scheme.{u}} (sY : Y ⟶ S)
    {G : Type r} [Group G] (σ : G →* Aut Y)
    (hσ : ∀ g : G, (σ g).asIso.hom ≫ sY = sY) (n : ℕ)
    (U : Over S) (g : G) (F : PrestableMap (pullback.snd sY U.hom) n) (i : Fin n) :
    ((PrestableMap.postcompFunctor (n := n)
        ((TargetPresheafAction.ofGroupAut sY σ hσ).act U g).hom
        ((TargetPresheafAction.ofGroupAut sY σ hσ).act_snd U g)).obj
        F).curve.marking i ≫
      ((PrestableMap.postcompFunctor (n := n)
        ((TargetPresheafAction.ofGroupAut sY σ hσ).act U g).hom
        ((TargetPresheafAction.ofGroupAut sY σ hσ).act_snd U g)).obj F).map ≫
        pullback.fst sY U.hom =
      (F.curve.marking i ≫ F.map ≫ pullback.fst sY U.hom) ≫ (σ g).asIso.hom := by
  simp [TargetPresheafAction.act, TargetPresheafAction.ofGroupAut, actionAutOn, Action.ρAut,
    PrestableMap.postcompFunctor, PrestableMap.postcomp, Category.assoc, Over.pullback,
    Functor.mapAction]


end ActionConstructions

end HodgeAtoms
