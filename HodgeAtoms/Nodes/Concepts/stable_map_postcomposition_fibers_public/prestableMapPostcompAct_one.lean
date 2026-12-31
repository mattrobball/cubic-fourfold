module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.act
import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.act.api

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


private theorem prestableMap_hom_eq_of_heq {V S : Scheme.{u}} {q : V ⟶ S} {n : ℕ}
    {F₁ F₂ G₁ G₂ : PrestableMap q n} (hF : F₁ = F₂) (hG : G₂ = G₁)
    (φ : F₁ ⟶ G₁) (ψ : F₂ ⟶ G₂) (h : HEq φ.curve ψ.curve) :
    φ = eqToHom hF ≫ ψ ≫ eqToHom hG := by
  subst hF; subst hG; apply PrestableMap.hom_ext; simpa using eq_of_heq h


theorem prestableMapPostcompAct_one (A : TargetPresheafAction sY 𝒢) (n : ℕ) (U : Over S) :
    PrestableMap.postcompFunctor (n := n) (A.act U 1).hom (A.act_snd U 1) = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (h_obj := fun F => ?_) (h_map := fun F F' φ => ?_)
  · rw [PrestableMap.mk.injEq]
    refine ⟨rfl, heq_of_eq ?_⟩
    change F.map ≫ (A.act U 1).hom = F.map
    rw [A.act_one, Category.comp_id]
  · exact prestableMap_hom_eq_of_heq _ _ _ _ HEq.rfl

theorem prestableMapPostcompAct_mul (A : TargetPresheafAction sY 𝒢) (n : ℕ)
    (U : Over S) (g₁ g₂ : 𝒢.obj (op U)) :
    PrestableMap.postcompFunctor (n := n) (A.act U (g₁ * g₂)).hom (A.act_snd U (g₁ * g₂)) =
      PrestableMap.postcompFunctor (n := n) (A.act U g₂).hom (A.act_snd U g₂) ⋙
        PrestableMap.postcompFunctor (n := n) (A.act U g₁).hom (A.act_snd U g₁) := by
  refine CategoryTheory.Functor.ext (h_obj := fun F => ?_) (h_map := fun F F' φ => ?_)
  · rw [PrestableMap.mk.injEq]
    refine ⟨rfl, heq_of_eq ?_⟩
    change F.map ≫ (A.act U (g₁ * g₂)).hom = (F.map ≫ (A.act U g₂).hom) ≫ (A.act U g₁).hom
    rw [A.act_mul, Category.assoc]
  · exact prestableMap_hom_eq_of_heq _ _ _ _ HEq.rfl

theorem prestableMapPostcompAct_pullback (A : TargetPresheafAction sY 𝒢) (n : ℕ)
    {U' U : Over S} (a : U' ⟶ U) (g : 𝒢.obj (op U)) :
    let p_a := pullback.map (pullback.snd sY U.hom) a.left sY U'.hom
      (pullback.fst sY U.hom) (𝟙 U'.left) U.hom (by simp [pullback.condition]) (by simp)
    PrestableMap.postcompFunctor (n := n) (A.act U g).hom (A.act_snd U g) ⋙
        PrestableMap.pullbackFunctor a.left ⋙
        PrestableMap.postcompFunctor p_a (by simp [p_a]) =
      PrestableMap.pullbackFunctor a.left ⋙
        PrestableMap.postcompFunctor p_a (by simp [p_a]) ⋙
        PrestableMap.postcompFunctor (n := n) (A.act U' (𝒢.map a.op g)).hom
          (A.act_snd U' (𝒢.map a.op g)) := by
  intro p_a
  refine CategoryTheory.Functor.ext (h_obj := fun F => ?_) (h_map := fun F F' φ => ?_)
  · rw [PrestableMap.mk.injEq]
    refine ⟨rfl, heq_of_eq ?_⟩
    have hmap : ((F.postcomp (A.act U g).hom (A.act_snd U g)).pullback a.left).map =
        (F.pullback a.left).map ≫
          pullback.map (pullback.snd sY U.hom) a.left (pullback.snd sY U.hom) a.left
            (A.act U g).hom (𝟙 U'.left) (𝟙 U.left) (by simp [A.act_snd]) (by simp) := by
      dsimp only [PrestableMap.pullback, PrestableMap.postcomp, PointedPrestableFamily.pullback]
      ext <;> simp
    have hpa := A.act_pullback a g
    dsimp only at hpa
    change ((F.postcomp (A.act U g).hom (A.act_snd U g)).pullback a.left).map ≫ p_a =
      ((F.pullback a.left).map ≫ p_a) ≫ (A.act U' (𝒢.map a.op g)).hom
    dsimp only [p_a]
    rw [hmap, Category.assoc]
    exact congrArg ((F.pullback a.left).map ≫ ·) hpa
  · exact prestableMap_hom_eq_of_heq _ _ _ _ (by
      simp only [PrestableMap.postcompFunctor, PrestableMap.pullbackFunctor,
        Functor.comp_map, PrestableMap.pullbackMap_curve]
      rfl)
























end ActionConstructions

end HodgeAtoms
