module
public import HodgeAtoms.Nodes.Concepts.cotangent_tower_row
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.stage_lift
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.free.api
public section
open CategoryTheory Opposite
namespace HodgeAtoms.Stack
open PresheafPolynomial
universe u
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
local notation "vars(" A ")" =>
  (Arrow.leftFunc ⋙ forgetFunctor A).prod' (Arrow.rightFunc ⋙ forgetFunctor A)

/-- The lift to the resolution over the intermediate algebra augments
the first variables and substitutes the second variables recursively. -/
theorem bigJFixed_tower_right_stages {C : Type u} [SmallCategory C]
    {A B R : Cᵒᵖ ⥤ CommRingCat.{u}} (a : A ⟶ B) (b : B ⟶ R)
    {P : ((Cᵒᵖ ⥤ Type u) × (Cᵒᵖ ⥤ Type u)) ⥤ Arrow (Under A)}
    (adj : P ⊣ vars(A)) :
    let G := adj.toComonad
    let X := towerTarget a b
    let T := G.simplicialResolution.obj X
    let Z := presheafCotangentAugmentedStages b
    let J := Adjunction.adjunctionOfEquivLeft (homEquiv B) (homEquiv_natural B)
    let M := fun n => (G.resolutionStage n).obj X
    let N := fun n => (J.toComonad.resolutionStage n).obj (Under.mk b)
    ∃ (ψ : ∀ n, (T.obj n).right.right ⟶ (Z.obj n).left.right),
      (∀ {n m} (θ : n ⟶ m), (T.map θ).right.right ≫ ψ m = ψ n ≫ (Z.map θ).left.right) ∧
      (∀ n, ψ n ≫ (Z.obj n).hom.right = ((G.simplicialResolutionAugmentation X).app n).right.right) ∧
      (∀ n, (T.obj n).hom.right ≫ ψ n =
        ((G.simplicialResolutionAugmentation X).app n).left.right ≫ (Z.obj n).left.hom) ∧
      ∃ p : ∀ n, M n ⟶ towerTarget a (N n).hom,
        p 0 = 𝟙 X ∧
        (∀ n, (adj.unit.app (vars(A).obj (M n))).1 ≫
          (forgetFunctor A).map (p (n+1)).left = (forgetFunctor A).map (p n).left) ∧
        (∀ n, (adj.unit.app (vars(A).obj (M n))).2 ≫
          (forgetFunctor A).map (p (n+1)).right = (forgetFunctor A).map (p n).right ≫
            J.unit.app ((forgetFunctor B).obj (N n))) ∧
        ∀ n, ψ (op (SimplexCategory.mk n)) = (p (n+1)).right.right := by
  intro G X T Z J M N
  let U := (Arrow.leftFunc ⋙ forgetFunctor A).prod' (Arrow.rightFunc ⋙ forgetFunctor A)
  let F := towerTargetFunctor a
  let H := J.toComonad
  let k : ∀ Y, U.obj (F.obj Y) ⟶ U.obj (F.obj (H.obj Y)) :=
    fun Y => (𝟙 _, J.unit.app ((forgetFunctor B).obj Y))
  have kn {Y Z} (g : Y ⟶ Z) : U.map (F.map g) ≫ k Z = k Y ≫ U.map (F.map (H.map g)) := by
    apply Prod.ext
    · rfl
    · exact J.unit.naturality ((forgetFunctor B).map g)
  have ke (Y) : k Y ≫ U.map (F.map (H.ε.app Y)) = 𝟙 _ := by
    apply Prod.ext
    · rfl
    · exact J.right_triangle_components Y
  have kd (Y) : k Y ≫ k (H.obj Y) = k Y ≫ U.map (F.map (H.δ.app Y)) := by
    apply Prod.ext
    · rfl
    · exact J.unit.naturality (J.unit.app ((forgetFunctor B).obj Y))

  obtain ⟨p,hp,hs,r,hr,er⟩ := adjunctionResolutionComparison_stages adj H F k kn ke kd (Under.mk b)
  refine ⟨fun n => (r.app n).right.right,
    fun θ => congrArg (fun g => g.right.right) (r.naturality θ),
    fun n => congrArg (fun g => g.right.right) (hr n).symm, ?_, p, hp, ?_, ?_, ?_⟩
  · intro n
    have hl : ((G.simplicialResolutionAugmentation X).app n).left.right =
        (r.app n).left.right := by
      exact (congrArg (fun g => g.left.right) (hr n)).trans (Category.comp_id _)
    rw [hl]
    exact congrArg (fun g => g.right) (r.app n).w.symm
  · intro n
    have h := hs n
    rw [adj.homEquiv_unit] at h
    exact (congrArg Prod.fst h).trans (Category.comp_id _)
  · intro n
    have h := hs n
    rw [adj.homEquiv_unit] at h
    exact congrArg Prod.snd h
  · intro n
    exact congrArg (fun g => g.right.right) (er n)

end HodgeAtoms.Stack
