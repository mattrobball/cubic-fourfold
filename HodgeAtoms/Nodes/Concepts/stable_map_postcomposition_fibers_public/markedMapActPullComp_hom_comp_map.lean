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
















/-- For a marked map and composable action-category arrows, the source-curve comparison from
  pullback along the composite source map to the iterated pullback, followed by the target map for
  the two successive action-pullbacks, equals the target map for their composite action-pullback. -/
theorem markedMapActPullComp_hom_comp_map (A : TargetPresheafAction sY 𝒢) (n : ℕ)
    {a b c : Grothendieck (𝒢 ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)}
    (f : a ⟶ b) (g : b ⟶ c) (X : MarkedMapObject sY a.base.unop.hom n) :
    (X.of.obj.curve.pullbackCompIso f.base.unop.left g.base.unop.left).symm.hom.hom ≫
        ((markedMapActPull A n f ⋙ markedMapActPull A n g).obj X).of.obj.map =
      ((markedMapActPull A n (f ≫ g)).obj X).of.obj.map := by
  let a₁ := f.base.unop
  let a₂ := g.base.unop
  let p₁ := pullback.map (pullback.snd sY a.base.unop.hom) a₁.left sY b.base.unop.hom
    (pullback.fst sY a.base.unop.hom) (𝟙 b.base.unop.left) a.base.unop.hom
    (by simp [pullback.condition]) (by simp)
  let p₂ := pullback.map (pullback.snd sY b.base.unop.hom) a₂.left sY c.base.unop.hom
    (pullback.fst sY b.base.unop.hom) (𝟙 c.base.unop.left) b.base.unop.hom
    (by simp [pullback.condition]) (by simp)
  let p₁₂ := pullback.map (pullback.snd sY a.base.unop.hom) (a₂ ≫ a₁).left sY c.base.unop.hom
    (pullback.fst sY a.base.unop.hom) (𝟙 c.base.unop.left) a.base.unop.hom
    (by simp [pullback.condition]) (by simp)
  let Y₁ : PrestableMap (pullback.snd sY b.base.unop.hom) n :=
    (X.of.obj.pullback a₁.left).postcomp p₁ (by simp [p₁])
  let α₁ := (A.act b.base.unop (𝒢.singleObjFiber f)).hom
  let α₂ := (A.act c.base.unop (𝒢.singleObjFiber g)).hom
  let α₁' := (A.act c.base.unop (𝒢.map g.base (𝒢.singleObjFiber f))).hom
  have h1 : ((Y₁.postcomp α₁ (A.act_snd _ _)).pullback a₂.left).map =
      (Y₁.pullback a₂.left).map ≫
        pullback.map (pullback.snd sY b.base.unop.hom) a₂.left
          (pullback.snd sY b.base.unop.hom) a₂.left
          α₁ (𝟙 c.base.unop.left) (𝟙 b.base.unop.left) (by simp [α₁, A.act_snd]) (by simp) := by
    dsimp only [PrestableMap.pullback, PrestableMap.postcomp, PointedPrestableFamily.pullback]
    ext <;> simp
  have h2 :
      pullback.map (pullback.snd sY b.base.unop.hom) a₂.left
        (pullback.snd sY b.base.unop.hom) a₂.left
        α₁ (𝟙 c.base.unop.left) (𝟙 b.base.unop.left) (by simp [α₁, A.act_snd]) (by simp) ≫ p₂ =
      p₂ ≫ α₁' := by
    simpa [p₂, α₁, α₁', a₂] using A.act_pullback a₂ (𝒢.singleObjFiber f)
  have h3 : (X.of.obj.curve.pullbackCompIso a₁.left a₂.left).inv.hom ≫
      ((Y₁.pullback a₂.left).map ≫ p₂) = (X.of.obj.pullback (a₂ ≫ a₁).left).map ≫ p₁₂ := by
    rw [PointedPrestableFamily.pullbackCompIso_inv_hom]
    dsimp only [Y₁, p₁, p₂, p₁₂, PrestableMap.postcomp, PrestableMap.pullback,
      PointedPrestableFamily.pullback]
    ext <;> simp
  change (X.of.obj.curve.pullbackCompIso a₁.left a₂.left).inv.hom ≫
      ((((Y₁.postcomp α₁ (A.act_snd _ _)).pullback a₂.left).map ≫ p₂) ≫ α₂) =
    ((X.of.obj.pullback (a₂ ≫ a₁).left).map ≫ p₁₂) ≫
      (A.act c.base.unop (𝒢.singleObjFiber (f ≫ g))).hom
  rw [𝒢.singleObjFiber_comp, A.act_mul]
  change (X.of.obj.curve.pullbackCompIso a₁.left a₂.left).inv.hom ≫
      ((((Y₁.postcomp α₁ (A.act_snd _ _)).pullback a₂.left).map ≫ p₂) ≫ α₂) =
    ((X.of.obj.pullback (a₂ ≫ a₁).left).map ≫ p₁₂) ≫ (α₁' ≫ α₂)
  have hcombine : ∀ {A B C D : Scheme.{u}}
      (u : A ⟶ B) (v : B ⟶ C) (w : C ⟶ C) (p : C ⟶ D) (q' q : D ⟶ D) (r : A ⟶ D),
      w ≫ p = p ≫ q' → u ≫ v ≫ p = r →
      u ≫ ((v ≫ w) ≫ p) ≫ q = r ≫ q' ≫ q := by
    intros A B C D u v w p q' q r hw hr
    rw [Category.assoc v, hw, ← Category.assoc v, ← Category.assoc u, ← Category.assoc u, hr,
      Category.assoc]
  rw [h1]
  exact hcombine _ _ _ _ _ _ _ h2 h3














end ActionConstructions

end HodgeAtoms
