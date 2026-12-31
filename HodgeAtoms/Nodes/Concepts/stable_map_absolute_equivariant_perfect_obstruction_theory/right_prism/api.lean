module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.free.api

public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cross_prism
import StacksFrontier.AlgebraicGeometry.Spaces.Limits.ArrowLimitComponents

import all HodgeAtoms.Nodes.Concepts.cotangent_tower_row

public section
open CategoryTheory
namespace HodgeAtoms.Stack
open PresheafPolynomial
universe u
set_option backward.isDefEq.respectTransparency false

/-- Two lifts from the second algebra of the tower into the ordinary
relative resolution are related by homotopies over the final algebra. -/
theorem towerRightAug_homotopy {C : Type u} [SmallCategory C]
    {A B R : Cᵒᵖ ⥤ CommRingCat.{u}} (a : A ⟶ B) (b : B ⟶ R)
    (f g : towerStages a b ⋙ towerRightAug a b ⟶
      presheafCotangentAugmentedStages b ⋙ Over.post (Under.map a)) :
    Relation.EqvGen (fun f g => Nonempty (SimplicialObject.Homotopy f g)) f g := by
  revert f g
  obtain ⟨P, adj, ha⟩ := towerResolution_adjunction A
  let U := (Arrow.leftFunc ⋙ forgetFunctor A).prod' (Arrow.rightFunc ⋙ forgetFunctor A)
  let F : Under B ⥤ Arrow (Under A) := Under.map a ⋙ Stacks.CategoryTheory.Arrow.identityFunctor
  let J := Adjunction.adjunctionOfEquivLeft (homEquiv B) (homEquiv_natural B)
  let H := J.toComonad
  let k : ∀ Y, U.obj (F.obj Y) ⟶ U.obj (F.obj (H.obj Y)) :=
    fun Y => (J.unit.app ((forgetFunctor B).obj Y), J.unit.app ((forgetFunctor B).obj Y))
  have kn {Y Z} (g : Y ⟶ Z) : U.map (F.map g) ≫ k Z = k Y ≫ U.map (F.map (H.map g)) := by
    apply Prod.ext <;> exact J.unit.naturality ((forgetFunctor B).map g)
  have ke (Y) : k Y ≫ U.map (F.map (H.ε.app Y)) = 𝟙 _ := by
    apply Prod.ext <;> exact J.right_triangle_components Y
  have kd (Y) : k Y ≫ k (H.obj Y) = k Y ≫ U.map (F.map (H.δ.app Y)) := by
    apply Prod.ext <;> exact J.unit.naturality (J.unit.app ((forgetFunctor B).obj Y))
  let X := towerTarget a b
  let Z := Under.mk b
  let l : X ⟶ F.obj Z := Arrow.homMk X.hom (𝟙 X.right)
    ((Category.comp_id _).trans (Category.comp_id _).symm)
  let G := adj.toComonad
  let T := G.simplicialResolution.obj X
  let S := H.simplicialResolution.obj Z
  let ta := G.simplicialResolutionAugmentation X
  let sa := H.simplicialResolutionAugmentation Z
  let D := T.toOver X ta.app (fun θ => (ta.naturality θ).trans (Category.comp_id _))
  let E := S.toOver Z sa.app (fun θ => (sa.naturality θ).trans (Category.comp_id _))
  let V := D ⋙ Over.map l
  let W := E ⋙ Over.post F
  let U₁ := D ⋙ Over.post Arrow.rightFunc
  let U₂ := E ⋙ Over.post (Under.map a)
  let up (f : U₁ ⟶ U₂) : V ⟶ W := {
    app n := Over.homMk (Arrow.homMk ((T.obj n).hom ≫ (f.app n).left) (f.app n).left
      (Category.comp_id _).symm) (by
        have e := Over.w (f.app n)
        change (f.app n).left ≫ (Under.map a).map (sa.app n) = (ta.app n).right at e
        apply Arrow.hom_ext
        · change ((T.obj n).hom ≫ (f.app n).left) ≫ (Under.map a).map (sa.app n) =
            (ta.app n).left ≫ X.hom
          rw [Category.assoc, e]
          exact (ta.app n).w.symm
        · change (f.app n).left ≫ (Under.map a).map (sa.app n) = (ta.app n).right ≫ 𝟙 _
          exact e.trans (Category.comp_id _).symm)
    naturality := by
      intro n m θ
      have e := congrArg (fun k => k.left) (f.naturality θ)
      change (T.map θ).right ≫ (f.app m).left = (f.app n).left ≫ (Under.map a).map (S.map θ) at e
      apply Over.OverMorphism.ext
      apply Arrow.hom_ext
      · change (T.map θ).left ≫ (T.obj m).hom ≫ (f.app m).left =
          ((T.obj n).hom ≫ (f.app n).left) ≫ (Under.map a).map (S.map θ)
        rw [← Category.assoc, (T.map θ).w, Category.assoc, e, Category.assoc]
      · exact e }
  let down (f : V ⟶ W) : U₁ ⟶ U₂ := {
    app n := Over.homMk (f.app n).left.right (by
      have e := congrArg (fun k => k.right) (Over.w (f.app n))
      change (f.app n).left.right ≫ (Under.map a).map (sa.app n) = (ta.app n).right ≫ 𝟙 _ at e
      exact e.trans (Category.comp_id _))
    naturality := by
      intro n m θ
      apply Over.OverMorphism.ext
      exact congrArg (fun k => k.left.right) (f.naturality θ) }
  have hz (f g : V ⟶ W) (e : Relation.EqvGen
      (fun f g => Nonempty (SimplicialObject.Homotopy f g)) f g) :
      Relation.EqvGen (fun f g => Nonempty (SimplicialObject.Homotopy f g)) (down f) (down g) := by
    induction e with
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'
    | rel f g e =>
      obtain ⟨h⟩ := e
      refine .rel _ _ ⟨?_⟩
      refine { h := fun {n} i => Over.homMk (h.h i).left.right ?_
               h_zero_comp_δ_zero := ?_
               h_last_comp_δ_last := ?_
               h_succ_comp_δ_castSucc_of_lt := ?_
               h_succ_comp_δ_castSucc_succ := ?_
               h_castSucc_comp_δ_succ_of_lt := ?_
               h_comp_σ_castSucc_of_le := ?_
               h_comp_σ_succ_of_lt := ?_ }
      · have w := congrArg (fun k => k.right) (Over.w (h.h i))
        exact w.trans (Category.comp_id _)
      · intro n
        apply Over.OverMorphism.ext
        exact congrArg (fun k => k.left.right) (h.h_zero_comp_δ_zero n)
      · intro n
        apply Over.OverMorphism.ext
        exact congrArg (fun k => k.left.right) (h.h_last_comp_δ_last n)
      · intro n i j hij
        apply Over.OverMorphism.ext
        exact congrArg (fun k => k.left.right) (h.h_succ_comp_δ_castSucc_of_lt i j hij)
      · intro n j
        apply Over.OverMorphism.ext
        exact congrArg (fun k => k.left.right) (h.h_succ_comp_δ_castSucc_succ j)
      · intro n i j hij
        apply Over.OverMorphism.ext
        exact congrArg (fun k => k.left.right) (h.h_castSucc_comp_δ_succ_of_lt i j hij)
      · intro n i j hij
        apply Over.OverMorphism.ext
        exact congrArg (fun k => k.left.right) (h.h_comp_σ_castSucc_of_le i j hij)
      · intro n i j hij
        apply Over.OverMorphism.ext
        exact congrArg (fun k => k.left.right) (h.h_comp_σ_succ_of_lt i j hij)
  have hh (M N : Arrow (Under A) ⥤ SimplicialObject.Augmented (Arrow (Under A))) (e : M = N) :
      HEq ((M.obj X).left.toOver (M.obj X).right (M.obj X).hom.app
          (fun θ => ((M.obj X).hom.naturality θ).trans (Category.comp_id _)))
        ((N.obj X).left.toOver (N.obj X).right (N.obj X).hom.app
          (fun θ => ((N.obj X).hom.naturality θ).trans (Category.comp_id _))) := by
    subst N
    rfl
  have eq : towerStages a b = D := eq_of_heq (hh _ _ ha)
  rw [eq]
  intro f g
  exact hz (up f) (up g) (adjunctionResolutionOverComparison adj H F k kn ke kd l (up f) (up g))

end HodgeAtoms.Stack
