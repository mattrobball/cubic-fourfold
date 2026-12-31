module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.act

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj

namespace HodgeAtoms

universe u r



namespace TargetPresheafAction

variable {S Y : Scheme.{u}} {sY : Y ⟶ S} {𝒢 : (Over S)ᵒᵖ ⥤ GrpCat.{r}}





/-- The induced target automorphisms commute with base change and restriction of sections. -/
theorem act_pullback (A : TargetPresheafAction sY 𝒢)
    {U' U : Over S} (a : U' ⟶ U) (g : 𝒢.obj (op U)) :
    let p_a := pullback.map (pullback.snd sY U.hom) a.left sY U'.hom
      (pullback.fst sY U.hom) (𝟙 U'.left) U.hom (by simp [pullback.condition]) (by simp)
    pullback.map (pullback.snd sY U.hom) a.left (pullback.snd sY U.hom) a.left
      (A.act U g).hom (𝟙 U'.left) (𝟙 U.left) (by simp [A.act_snd]) (by simp) ≫ p_a =
    p_a ≫ (A.act U' (𝒢.map a.op g)).hom := by
  unfold act
  exact A.action_pullback a g

end TargetPresheafAction



section ActionConstructions

variable {S Y : Scheme.{u}} {sY : Y ⟶ S} {𝒢 : (Over S)ᵒᵖ ⥤ GrpCat.{r}}



theorem markedMap_hom_eq_of_heq {U : Over S} {n : ℕ}
    {X₁ X₂ Y₁ Y₂ : MarkedMapObject sY U.hom n} (hX : X₁ = X₂) (hY : Y₂ = Y₁)
    (φ : X₁ ⟶ Y₁) (ψ : X₂ ⟶ Y₂) (h : HEq φ.iso.hom.hom.curve ψ.iso.hom.hom.curve) :
    φ = eqToHom hX ≫ ψ ≫ eqToHom hY := by
  subst hX; subst hY
  apply Core.hom_ext; apply ObjectProperty.hom_ext; apply PrestableMap.hom_ext
  simpa using eq_of_heq h




/-- Marking evaluation at `i : Fin n` is equivariant for the postcomposition action. -/
theorem prestableMapPostcompAct_eval (A : TargetPresheafAction sY 𝒢) (n : ℕ)
    (U : Over S) (g : 𝒢.obj (op U)) (F : PrestableMap (pullback.snd sY U.hom) n) (i : Fin n) :
    ((PrestableMap.postcompFunctor (n := n) (A.act U g).hom (A.act_snd U g)).obj F).curve.marking i ≫
        ((PrestableMap.postcompFunctor (n := n) (A.act U g).hom (A.act_snd U g)).obj F).map =
      (F.curve.marking i ≫ F.map) ≫ (A.act U g).hom := by
  simp [PrestableMap.postcompFunctor, PrestableMap.postcomp]























end ActionConstructions

end HodgeAtoms
