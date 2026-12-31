module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.cotangent_tower_row
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.first.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.left_stage

public section
open CategoryTheory Opposite
namespace HodgeAtoms.Stack
open PresheafPolynomial PresheafCotangent
universe w

set_option backward.isDefEq.respectTransparency false in
/-- The change of augmentation of the standard resolution identifies with the
left tower resolution, and its canonical lift to the composite resolution
acts on the initial variables by the second ring map. -/
theorem towerAugmentedLifts {C : Type w} [SmallCategory C]
    {A P R : Cᵒᵖ ⥤ CommRingCat.{w}} (a : A ⟶ P) (b : P ⟶ R) :
    let f : Under.mk a ⟶ Under.mk (a ≫ b) := Under.homMk b rfl
    let S := presheafCotangentAugmentedStages a ⋙ Over.map f
    let Y := towerStages a b
    let T := presheafCotangentAugmentedStages (a ≫ b)
    let n := op (SimplexCategory.mk 0)
    ∃ (i : S ≅ Y ⋙ towerLeftAug a b) (j : S ⟶ T),
      (∀ m, (i.hom.app m).left.right ≫ (Y.obj m).hom.left.right =
        ((presheafCotangentAugmentedStages a).obj m).hom.right) ∧
      (∀ m, (j.app m).left = ((resolution A).map f).left.app m) ∧
      ∀ (U : C) (x : P.obj (op U)), (j.app n).left.right.app (op U) (MvPolynomial.X x) =
        MvPolynomial.X (b.app (op U) x) := by
  intro f S Y T n
  obtain ⟨r, ir, hr⟩ := towerLeftComparisonIso a b
  have he (m) : (r.app m).right ≫ (Y.obj m).hom.left.right =
      ((presheafCotangentAugmentedStages a).obj m).hom.right := by
    have h : ((presheafCotangentAugmentedStages a).obj m).hom =
        r.app m ≫ (Y.obj m).hom.left := eq_of_heq (hr m)
    exact congrArg (fun k => k.right) h.symm
  let i : S ⟶ Y ⋙ towerLeftAug a b := {
    app m := Over.homMk (r.app m) (by
      apply Under.UnderMorphism.ext
      change (r.app m).right ≫ (Y.obj m).hom.left.right ≫ b =
        ((presheafCotangentAugmentedStages a).obj m).hom.right ≫ b
      rw [← Category.assoc, he])
    naturality := fun _ _ θ => Over.OverMorphism.ext (r.naturality θ) }
  have hi : IsIso i := by
    refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ i ?_
    intro m
    have : IsIso ((Over.forget (Under.mk (a ≫ b))).map (i.app m)) := by
      change IsIso (r.app m)
      infer_instance
    exact isIso_of_reflects_iso _ (Over.forget _)
  let v := (resolution A).map f
  let j : S ⟶ T := {
    app m := Over.homMk (v.left.app m) (NatTrans.congr_app v.w m)
    naturality := fun _ _ θ => Over.OverMorphism.ext (v.left.naturality θ) }
  refine ⟨asIso i, j, he, fun _ => rfl, ?_⟩
  intro U x
  let X₀ := (forgetFunctor A).obj (Under.mk a)
  let Y₀ := (forgetFunctor A).obj (Under.mk (a ≫ b))
  let m := (forgetFunctor A).map f ≫ homEquiv A Y₀ (freeObj A Y₀) (𝟙 _)
  have h := (homEquiv A X₀ (freeObj A Y₀)).apply_symm_apply m
  exact congrArg (fun p : X₀ ⟶ (forgetFunctor A).obj (freeObj A Y₀) => p.app (op U) x) h
end HodgeAtoms.Stack
