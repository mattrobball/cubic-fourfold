module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.pullback_mod
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.TargetPresheafAction
public import Mathlib.CategoryTheory.Center.Basic

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj

namespace HodgeAtoms

universe u r



namespace TargetPresheafAction

variable {S Y : Scheme.{u}} {sY : Y ⟶ S} {𝒢 : (Over S)ᵒᵖ ⥤ GrpCat.{r}}






end TargetPresheafAction


/-- An algebraic group-scheme action `ModObj T.X Y` in `Over S` induces a
`TargetPresheafAction` of `yonedaGrp.obj T` on `Y`. -/
def TargetPresheafAction.ofModObj {S : Scheme.{u}} (T : Grp (Over S))
    (Y : Over S) [ModObj T.X Y] :
    TargetPresheafAction Y.hom (yonedaGrp.obj T) := by
  let S₀ : Over S := Over.mk (𝟙 S)
  let πY : Y ⟶ S₀ := Over.homMk Y.hom (Category.comp_id _)
  have hactOver : γ[T.X, Y] ≫ πY = CartesianMonoidalCategory.snd T.X Y ≫ πY := by
    apply Over.OverMorphism.ext
    simp [πY]
    exact pullback.condition
  let tU (U : Over S) : U ⟶ S₀ := Over.homMk U.hom (Category.comp_id _)
  let isoPB (U : Over S) : (pullback πY (tU U)).left ≅ pullback Y.hom U.hom :=
    PreservesPullback.iso (Over.forget S) πY (tU U)
  have hiso_hom_fst (U : Over S) :
      (isoPB U).hom ≫ pullback.fst Y.hom U.hom = (pullback.fst πY (tU U)).left :=
    PreservesPullback.iso_hom_fst (Over.forget S) πY (tU U)
  have hiso_hom_snd (U : Over S) :
      (isoPB U).hom ≫ pullback.snd Y.hom U.hom = (pullback.snd πY (tU U)).left :=
    PreservesPullback.iso_hom_snd (Over.forget S) πY (tU U)
  have hiso_inv_fst (U : Over S) :
      (isoPB U).inv ≫ (pullback.fst πY (tU U)).left = pullback.fst Y.hom U.hom :=
    PreservesPullback.iso_inv_fst (Over.forget S) πY (tU U)
  have hiso_inv_snd (U : Over S) :
      (isoPB U).inv ≫ (pullback.snd πY (tU U)).left = pullback.snd Y.hom U.hom :=
    PreservesPullback.iso_inv_snd (Over.forget S) πY (tU U)
  let actOver (U : Over S) (g : (yonedaGrp.obj T).obj (op U)) :
      pullback πY (tU U) ⟶ pullback πY (tU U) :=
    letI : ModObj T.X (pullback πY (tU U)) := pullbackModObj πY (tU U) hactOver
    let g' : U ⟶ T.X := g
    (pullback.snd πY (tU U) ≫ g') • 𝟙 (pullback πY (tU U))
  have hactOver_snd (U : Over S) (g : (yonedaGrp.obj T).obj (op U)) :
      actOver U g ≫ pullback.snd πY (tU U) = pullback.snd πY (tU U) := by
    let : ModObj T.X (pullback πY (tU U)) := pullbackModObj πY (tU U) hactOver
    change (CartesianMonoidalCategory.lift (pullback.snd πY (tU U) ≫ (g : U ⟶ T.X))
        (𝟙 (pullback πY (tU U))) ≫ pullbackSMul πY (tU U) hactOver) ≫ pullback.snd πY (tU U) = _
    rw [Category.assoc, pullbackSMul, pullback.lift_snd]
    simp
  have hactOver_fst (U : Over S) (g : (yonedaGrp.obj T).obj (op U)) :
      actOver U g ≫ pullback.fst πY (tU U) =
        (pullback.snd πY (tU U) ≫ (g : U ⟶ T.X)) • pullback.fst πY (tU U) := by
    let : ModObj T.X (pullback πY (tU U)) := pullbackModObj πY (tU U) hactOver
    change (CartesianMonoidalCategory.lift (pullback.snd πY (tU U) ≫ (g : U ⟶ T.X))
        (𝟙 (pullback πY (tU U))) ≫ pullbackSMul πY (tU U) hactOver) ≫ pullback.fst πY (tU U) = _
    rw [Category.assoc, pullbackSMul, pullback.lift_fst]
    simp [Hom.smul_def, CartesianMonoidalCategory.lift_whiskerLeft_assoc]
  have hactOver_one (U : Over S) : actOver U 1 = 𝟙 _ := by
    let : ModObj T.X (pullback πY (tU U)) := pullbackModObj πY (tU U) hactOver
    have h1 : pullback.snd πY (tU U) ≫ (1 : U ⟶ T.X) = (1 : pullback πY (tU U) ⟶ T.X) := by
      simp [Hom.one_def]
    change (pullback.snd πY (tU U) ≫ (1 : U ⟶ T.X)) • 𝟙 (pullback πY (tU U)) = 𝟙 _
    rw [h1, one_smul]
  have hactOver_mul (U : Over S) (g₁ g₂ : (yonedaGrp.obj T).obj (op U)) :
      actOver U (g₁ * g₂) = actOver U g₂ ≫ actOver U g₁ := by
    let : ModObj T.X (pullback πY (tU U)) := pullbackModObj πY (tU U) hactOver
    let g₁' : U ⟶ T.X := g₁
    let g₂' : U ⟶ T.X := g₂
    have hcomp : pullback.snd πY (tU U) ≫ (g₁' * g₂') =
        (pullback.snd πY (tU U) ≫ g₁') * (pullback.snd πY (tU U) ≫ g₂') := by
      simp only [Hom.mul_def]
      rw [CartesianMonoidalCategory.comp_lift_assoc]
    change (pullback.snd πY (tU U) ≫ (g₁' * g₂')) • 𝟙 (pullback πY (tU U)) =
      actOver U g₂ ≫ ((pullback.snd πY (tU U) ≫ g₁') • 𝟙 (pullback πY (tU U)))
    rw [ModObj.comp_smul, ← Category.assoc, hactOver_snd U g₂, Category.comp_id, hcomp, mul_smul]
  let homOf (U : Over S) (g : (yonedaGrp.obj T).obj (op U)) :
      pullback Y.hom U.hom ⟶ pullback Y.hom U.hom :=
    (isoPB U).inv ≫ (actOver U g).left ≫ (isoPB U).hom
  have hhom_snd (U : Over S) (g : (yonedaGrp.obj T).obj (op U)) :
      homOf U g ≫ pullback.snd Y.hom U.hom = pullback.snd Y.hom U.hom := by
    dsimp only [homOf]
    rw [Category.assoc, Category.assoc, hiso_hom_snd U]
    change (isoPB U).inv ≫ (actOver U g ≫ pullback.snd πY (tU U)).left = _
    rw [hactOver_snd]
    exact hiso_inv_snd U
  have hhom_one (U : Over S) : homOf U 1 = 𝟙 _ := by
    simp [homOf, hactOver_one]
  have hhom_mul (U : Over S) (g₁ g₂ : (yonedaGrp.obj T).obj (op U)) :
      homOf U (g₁ * g₂) = homOf U g₂ ≫ homOf U g₁ := by
    simp [homOf, hactOver_mul, Category.assoc]
  have hhom_pull {U' U : Over S} (a : U' ⟶ U) (g : (yonedaGrp.obj T).obj (op U)) :
      let p_a := pullback.map (pullback.snd Y.hom U.hom) a.left Y.hom U'.hom
        (pullback.fst Y.hom U.hom) (𝟙 U'.left) U.hom (by simp [pullback.condition]) (by simp)
      pullback.map (pullback.snd Y.hom U.hom) a.left (pullback.snd Y.hom U.hom) a.left
        (homOf U g) (𝟙 U'.left) (𝟙 U.left) (by simp [hhom_snd]) (by simp) ≫ p_a =
      p_a ≫ homOf U' ((yonedaGrp.obj T).map a.op g) := by
    intro p_a
    let Z : Over S := Over.mk (pullback.snd (pullback.snd Y.hom U.hom) a.left ≫ U'.hom)
    let q₁ : Z ⟶ pullback πY (tU U) := Over.homMk
      (pullback.fst (pullback.snd Y.hom U.hom) a.left ≫ (isoPB U).inv) (by
        have hw : (pullback πY (tU U)).hom = (pullback.snd πY (tU U)).left ≫ U.hom :=
          (Over.w (pullback.snd πY (tU U))).symm
        change (pullback.fst _ _ ≫ (isoPB U).inv) ≫ (pullback πY (tU U)).hom =
          pullback.snd _ _ ≫ U'.hom
        rw [hw, Category.assoc, ← Category.assoc (isoPB U).inv, hiso_inv_snd U, ← Category.assoc,
          pullback.condition, Category.assoc, Over.w a])
    let q₂ : Z ⟶ pullback πY (tU U') := Over.homMk (p_a ≫ (isoPB U').inv) (by
      have hw : (pullback πY (tU U')).hom = (pullback.snd πY (tU U')).left ≫ U'.hom :=
        (Over.w (pullback.snd πY (tU U'))).symm
      change (p_a ≫ (isoPB U').inv) ≫ (pullback πY (tU U')).hom = pullback.snd _ _ ≫ U'.hom
      rw [hw, Category.assoc, ← Category.assoc (isoPB U').inv, hiso_inv_snd U', ← Category.assoc]
      simp [p_a])
    have hqY : q₁ ≫ pullback.fst πY (tU U) = q₂ ≫ pullback.fst πY (tU U') := by
      apply Over.OverMorphism.ext
      change (pullback.fst _ _ ≫ (isoPB U).inv) ≫ (pullback.fst πY (tU U)).left =
        (p_a ≫ (isoPB U').inv) ≫ (pullback.fst πY (tU U')).left
      rw [Category.assoc, hiso_inv_fst U, Category.assoc, hiso_inv_fst U']
      simp [p_a]
    have hqU : q₁ ≫ pullback.snd πY (tU U) = q₂ ≫ pullback.snd πY (tU U') ≫ a := by
      apply Over.OverMorphism.ext
      change (pullback.fst _ _ ≫ (isoPB U).inv) ≫ (pullback.snd πY (tU U)).left =
        (p_a ≫ (isoPB U').inv) ≫ (pullback.snd πY (tU U')).left ≫ a.left
      rw [Category.assoc, hiso_inv_snd U, ← Category.assoc (p_a ≫ _), Category.assoc p_a,
        hiso_inv_snd U']
      simp [p_a, pullback.condition]
    let g' : U ⟶ T.X := g
    have hact : q₁ ≫ actOver U g ≫ pullback.fst πY (tU U) =
        q₂ ≫ actOver U' ((yonedaGrp.obj T).map a.op g) ≫ pullback.fst πY (tU U') := by
      rw [hactOver_fst, hactOver_fst]
      change q₁ ≫ ((pullback.snd πY (tU U) ≫ g') • pullback.fst πY (tU U)) =
        q₂ ≫ ((pullback.snd πY (tU U') ≫ (a ≫ g')) • pullback.fst πY (tU U'))
      rw [ModObj.comp_smul, ModObj.comp_smul, ← Category.assoc q₁, hqU, hqY,
        Category.assoc, Category.assoc]
    ext
    · have hL : (pullback.map (pullback.snd Y.hom U.hom) a.left (pullback.snd Y.hom U.hom) a.left
          (homOf U g) (𝟙 U'.left) (𝟙 U.left) (by simp [hhom_snd]) (by simp) ≫ p_a) ≫
          pullback.fst Y.hom U'.hom =
          (q₁ ≫ actOver U g ≫ pullback.fst πY (tU U)).left := by
        simp only [p_a, homOf, pullback.map, Category.assoc, pullback.lift_fst_assoc,
          pullback.lift_fst, hiso_hom_fst]
        rfl
      have hR : (p_a ≫ homOf U' ((yonedaGrp.obj T).map a.op g)) ≫ pullback.fst Y.hom U'.hom =
          (q₂ ≫ actOver U' ((yonedaGrp.obj T).map a.op g) ≫ pullback.fst πY (tU U')).left := by
        simp only [homOf, Category.assoc, hiso_hom_fst]
        rfl
      rw [hL, hR]
      exact congrArg Over.Hom.left hact
    · simp [p_a, hhom_snd]
  let action (U : Over S) : Action (Over U.left) ((yonedaGrp.obj T).obj (op U)) :=
    { V := Over.mk (pullback.snd Y.hom U.hom)
      ρ :=
        { toFun := fun g => ⟨Over.homMk (homOf U g) (hhom_snd U g)⟩
          map_one' := by
            apply End.ext
            apply Over.OverMorphism.ext
            exact hhom_one U
          map_mul' := by
            intro g₁ g₂
            apply End.ext
            apply Over.OverMorphism.ext
            exact hhom_mul U g₁ g₂ } }
  exact ⟨fun U => ⟨action U, rfl⟩, hhom_pull⟩

section ActionConstructions































end ActionConstructions

end HodgeAtoms
