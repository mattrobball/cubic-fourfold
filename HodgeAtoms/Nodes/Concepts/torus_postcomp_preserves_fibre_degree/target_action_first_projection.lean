module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.act
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.ofModObj

public section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj

namespace HodgeAtoms

universe u

/-- The automorphism of `Y ×_S U` given by a `U`-point `g` of a group scheme acting on `Y`,
followed by the projection to `Y`, is `(y, u) ↦ g(u) • y`. -/
@[blueprint "target_action_first_projection"]
theorem ofModObj_act_fst {S : Scheme.{u}} (T : Grp (Over S)) (Y : Over S) [ModObj T.X Y]
    (U : Over S) (g : U ⟶ T.X) :
    let P : Over S := Over.mk (pullback.snd Y.hom U.hom ≫ U.hom)
    let q : P ⟶ U := Over.homMk (pullback.snd Y.hom U.hom)
    let y : P ⟶ Y := Over.homMk (pullback.fst Y.hom U.hom) pullback.condition
    ((TargetPresheafAction.ofModObj T Y).act U g).hom ≫ pullback.fst Y.hom U.hom =
      ((q ≫ g) • y).left := by
  intro P q y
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
  have hact_fst : ((TargetPresheafAction.ofModObj T Y).act U g).hom ≫ pullback.fst Y.hom U.hom =
      isoPB.inv ≫ ((pullback.snd πY tU ≫ g) • pullback.fst πY tU).left := by
    let : ModObj T.X (pullback πY tU) := pullbackModObj πY tU hactOver
    unfold TargetPresheafAction.act
    change (isoPB.inv ≫ ((pullback.snd πY tU ≫ g) • 𝟙 (pullback πY tU)).left ≫ isoPB.hom) ≫
        pullback.fst Y.hom U.hom = _
    rw [Category.assoc, Category.assoc, hiso_hom_fst]
    have hfst : ((pullback.snd πY tU ≫ g) • 𝟙 (pullback πY tU)) ≫ pullback.fst πY tU =
        (pullback.snd πY tU ≫ g) • pullback.fst πY tU := by
      change (CartesianMonoidalCategory.lift (pullback.snd πY tU ≫ g) (𝟙 (pullback πY tU)) ≫
          pullbackSMul πY tU hactOver) ≫ pullback.fst πY tU = _
      rw [Category.assoc, pullbackSMul, pullback.lift_fst]
      simp [Hom.smul_def, CartesianMonoidalCategory.lift_whiskerLeft_assoc]
    exact congrArg (isoPB.inv ≫ ·) (congrArg Over.Hom.left hfst)
  let i : P ⟶ pullback πY tU := Over.homMk isoPB.inv (by
    have hw : (pullback πY tU).hom = (pullback.snd πY tU).left ≫ U.hom :=
      (Over.w (pullback.snd πY tU)).symm
    change isoPB.inv ≫ (pullback πY tU).hom = pullback.snd Y.hom U.hom ≫ U.hom
    rw [hw, ← Category.assoc, hiso_inv_snd])
  have hi₁ : i ≫ pullback.fst πY tU = y := by
    apply Over.OverMorphism.ext
    exact hiso_inv_fst
  have hi₂ : i ≫ pullback.snd πY tU = q := by
    apply Over.OverMorphism.ext
    exact hiso_inv_snd
  rw [hact_fst]
  have h : i ≫ ((pullback.snd πY tU ≫ g) • pullback.fst πY tU) = (q ≫ g) • y := by
    rw [ModObj.comp_smul, ← Category.assoc, hi₁, hi₂]
  exact congrArg Over.Hom.left h

end HodgeAtoms
