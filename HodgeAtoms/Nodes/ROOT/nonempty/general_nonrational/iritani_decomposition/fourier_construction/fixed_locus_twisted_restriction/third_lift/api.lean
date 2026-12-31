module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.cotangent_tower_comparison
import all HodgeAtoms.Nodes.Concepts.cotangent_tower_row
import all HodgeAtoms.Nodes.Concepts.cotangent_tower_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.degree_zero_augmentation_steps.generators

import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.differentials.api
public section
open CategoryTheory CategoryTheory.Limits
namespace HodgeAtoms.Stack
open PresheafCotangent
universe u
set_option backward.isDefEq.respectTransparency false

/-- Realize the prescribed polynomial lift on the quotient and retain
its action on the generators before passage to the cokernel. -/
theorem bigJFixed_third_lift {E : Type u} [SmallCategory E] {J : GrothendieckTopology E}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {A P R : Sheaf J CommRingCat.{u}} (a : A ⟶ P) (b : P ⟶ R) :
    let Y := towerStages a.hom b.hom
    let Z := presheafCotangentAugmentedStages b.hom
    ∀ (ψ : ∀ n, (Y.obj n).left.right.right ⟶ (Z.obj n).left.right),
      (∀ {n m} (θ : n ⟶ m), (Y.map θ).left.right.right ≫ ψ m = ψ n ≫ (Z.map θ).left.right) →
      (∀ n, ψ n ≫ (Z.obj n).hom.right = (Y.obj n).hom.right.right) →
      (∀ n, (Y.obj n).left.hom.right ≫ ψ n = (Y.obj n).hom.left.right ≫ (Z.obj n).left.hom) →
      ∃ (w : Y ⋙ towerRightAug a.hom b.hom ⋙ augmentedDifferentials (a.hom ≫ b.hom) ⟶
          presheafCotangentSimplicialModule b.hom)
        (r : (cotangentTowerRow a b).X₃ ⟶ cotangentCochainComplexOfSheafMap b),
        (∀ n U x, (w.app n).app U (generator ((towerRightAug a.hom b.hom).obj (Y.obj n)) U x) =
          generator (Z.obj n) U ((ψ n).app U x)) ∧
        IsCotangentTowerComparison a b r ∧
        (cotangentTowerRow a b).g ≫ r = (towerCochainFunctor R).map w := by
  intro Y Z ψ hn he hc
  let F := towerRightAug a.hom b.hom
  have ha (n) : (F.obj (Y.obj n)).left.hom ≫ ψ n = a.hom ≫ (Z.obj n).left.hom := by
    change (Y.obj n).left.right.hom ≫ ψ n = _
    rw [← Under.w (Y.obj n).left.hom]
    rw [Category.assoc, hc, ← Category.assoc, Under.w (Y.obj n).hom.left]
    rfl
  obtain ⟨w, hw⟩ := augmentedDifferentials_changeBase a.hom b.hom (Y ⋙ F) Z ψ hn he ha
  have hz : towerDifferentialsMap a.hom b.hom ≫ w = 0 := by
    apply NatTrans.ext
    funext n
    apply augmentedModule_hom_ext ((towerLeftAug a.hom b.hom).obj (Y.obj n))
    intro V x
    change (w.app n).app V ((augmentedModuleMap ((towerAugMap a.hom b.hom).app
      (Y.obj n))).app V (generator _ V x)) = 0
    rw [augmentedModuleMap_generator]
    refine (hw n V _).trans ?_
    change generator (Z.obj n) V (((Y.obj n).left.hom.right ≫ ψ n).app V x) = 0
    rw [hc]
    exact generator_algebraMap (Z.obj n) V ((Y.obj n).hom.left.right.app V x)
  have hm : (towerCochainFunctor R).map (towerDifferentialsMap a.hom b.hom) ≫
      (towerCochainFunctor R).map w = 0 := by
    rw [← Functor.map_comp, hz]
    unfold towerCochainFunctor
    simp only [Functor.comp_map, Functor.map_zero]
  exact ⟨w,cokernel.desc _ _ hm,hw,⟨ψ,w,hn,he,hc,hw,cokernel.π_desc _ _ hm⟩,
    cokernel.π_desc _ _ hm⟩

end HodgeAtoms.Stack
