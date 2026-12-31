module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.act
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.ofModObj
import all HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.act

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj

namespace HodgeAtoms

universe u r



namespace TargetPresheafAction

variable {S Y : Scheme.{u}} {sY : Y ⟶ S} {𝒢 : (Over S)ᵒᵖ ⥤ GrpCat.{r}}




/-- The product of sections acts by left-action composition on the target. -/
theorem act_mul (A : TargetPresheafAction sY 𝒢) (U : Over S) (g₁ g₂ : 𝒢.obj (op U)) :
    (A.act U (g₁ * g₂)).hom = (A.act U g₂).hom ≫ (A.act U g₁).hom := by
  unfold act
  rw [map_mul, Aut.mul_asIso, Functor.mapIso_trans] <;> rfl


end TargetPresheafAction



section ActionConstructions

variable {S Y : Scheme.{u}} {sY : Y ⟶ S} {𝒢 : (Over S)ᵒᵖ ⥤ GrpCat.{r}}





























/-- The combined functor of a labelled arrow is pullback along its base followed by
postcomposition with its label. -/
theorem markedMapActPull_eq (A : TargetPresheafAction sY 𝒢) (n : ℕ)
    {a b : Grothendieck (𝒢 ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)} (f : a ⟶ b) :
    markedMapActPull A n f =
      markedMapPull sY n f.base.unop ⋙
        markedMapPostcompAct A n b.base.unop (𝒢.singleObjFiber f) := rfl

/-- For a group scheme `T` over `S` acting on `Y : Over S`, evaluation at marking `i` into `Y`
is equivariant for the `U`-point target action. -/
theorem modObj_postcomp_eval_target {S : Scheme.{u}} (T : Grp (Over S))
    (Y : Over S) [ModObj T.X Y] (n : ℕ)
    (U : Over S) (g : (yonedaGrp.obj T).obj (op U))
    (F : PrestableMap (pullback.snd Y.hom U.hom) n) (i : Fin n) :
    let evF : U ⟶ Y := Over.homMk (F.curve.marking i ≫ F.map ≫ pullback.fst Y.hom U.hom) (by
      rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc F.map, F.w,
        ← Category.assoc, F.curve.marking_comp_toBase, Category.id_comp])
    let g' : U ⟶ T.X := g
    ((PrestableMap.postcompFunctor (n := n)
        ((TargetPresheafAction.ofModObj T Y).act U g).hom
        ((TargetPresheafAction.ofModObj T Y).act_snd U g)).obj F).curve.marking i ≫
      ((PrestableMap.postcompFunctor (n := n)
        ((TargetPresheafAction.ofModObj T Y).act U g).hom
        ((TargetPresheafAction.ofModObj T Y).act_snd U g)).obj F).map ≫
        pullback.fst Y.hom U.hom =
      (g' • evF).left := by
  intro evF g'
  let S₀ : Over S := Over.mk (𝟙 S)
  let πY : Y ⟶ S₀ := Over.homMk Y.hom (Category.comp_id _)
  have hactOver : γ[T.X, Y] ≫ πY = CartesianMonoidalCategory.snd T.X Y ≫ πY := by
    apply Over.OverMorphism.ext
    simp [πY]
    exact pullback.condition
  let tU : U ⟶ S₀ := Over.homMk U.hom (Category.comp_id _)
  let isoPB : (pullback πY tU).left ≅ pullback Y.hom U.hom :=
    PreservesPullback.iso (Over.forget S) πY tU
  have hiso_hom_fst : isoPB.hom ≫ pullback.fst Y.hom U.hom = (pullback.fst πY tU).left :=
    PreservesPullback.iso_hom_fst (Over.forget S) πY tU
  have hiso_inv_fst : isoPB.inv ≫ (pullback.fst πY tU).left = pullback.fst Y.hom U.hom :=
    PreservesPullback.iso_inv_fst (Over.forget S) πY tU
  have hiso_inv_snd : isoPB.inv ≫ (pullback.snd πY tU).left = pullback.snd Y.hom U.hom :=
    PreservesPullback.iso_inv_snd (Over.forget S) πY tU
  let sec : U ⟶ pullback πY tU := Over.homMk (F.curve.marking i ≫ F.map ≫ isoPB.inv) (by
    have hw : (pullback πY tU).hom = (pullback.snd πY tU).left ≫ U.hom :=
      (Over.w (pullback.snd πY tU)).symm
    change (F.curve.marking i ≫ F.map ≫ isoPB.inv) ≫ (pullback πY tU).hom = U.hom
    rw [hw, Category.assoc, Category.assoc, ← Category.assoc isoPB.inv, hiso_inv_snd,
      ← Category.assoc F.map, F.w, ← Category.assoc, F.curve.marking_comp_toBase,
      Category.id_comp])
  have hsecU : sec ≫ pullback.snd πY tU = 𝟙 U := by
    apply Over.OverMorphism.ext
    change (F.curve.marking i ≫ F.map ≫ isoPB.inv) ≫ (pullback.snd πY tU).left = 𝟙 U.left
    rw [Category.assoc, Category.assoc, hiso_inv_snd, F.w, F.curve.marking_comp_toBase]
  have hsecY : sec ≫ pullback.fst πY tU = evF := by
    apply Over.OverMorphism.ext
    change (F.curve.marking i ≫ F.map ≫ isoPB.inv) ≫ (pullback.fst πY tU).left =
      F.curve.marking i ≫ F.map ≫ pullback.fst Y.hom U.hom
    rw [Category.assoc, Category.assoc, hiso_inv_fst]
  have hact : sec ≫ ((pullback.snd πY tU ≫ g') • pullback.fst πY tU) = g' • evF := by
    rw [ModObj.comp_smul, ← Category.assoc, hsecU, Category.id_comp, hsecY]
  have hact_fst : ((TargetPresheafAction.ofModObj T Y).act U g).hom ≫ pullback.fst Y.hom U.hom =
      isoPB.inv ≫ ((pullback.snd πY tU ≫ g') • pullback.fst πY tU).left := by
    let : ModObj T.X (pullback πY tU) := pullbackModObj πY tU hactOver
    unfold TargetPresheafAction.act
    change (isoPB.inv ≫ ((pullback.snd πY tU ≫ g') • 𝟙 (pullback πY tU)).left ≫ isoPB.hom) ≫
        pullback.fst Y.hom U.hom = _
    rw [Category.assoc, Category.assoc, hiso_hom_fst]
    have hfst : ((pullback.snd πY tU ≫ g') • 𝟙 (pullback πY tU)) ≫ pullback.fst πY tU =
        (pullback.snd πY tU ≫ g') • pullback.fst πY tU := by
      change (CartesianMonoidalCategory.lift (pullback.snd πY tU ≫ g') (𝟙 (pullback πY tU)) ≫
          pullbackSMul πY tU hactOver) ≫ pullback.fst πY tU = _
      rw [Category.assoc, pullbackSMul, pullback.lift_fst]
      simp [Hom.smul_def, CartesianMonoidalCategory.lift_whiskerLeft_assoc]
    exact congrArg (isoPB.inv ≫ ·) (congrArg Over.Hom.left hfst)
  change F.curve.marking i ≫ (F.map ≫ ((TargetPresheafAction.ofModObj T Y).act U g).hom) ≫
      pullback.fst Y.hom U.hom = (g' • evF).left
  rw [Category.assoc F.map, hact_fst, ← Category.assoc F.map, ← Category.assoc]
  exact congrArg Over.Hom.left hact

end ActionConstructions

end HodgeAtoms
