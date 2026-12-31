module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.tower.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.presheaf_cotangent_cochain_complex_public.augmentedModule.api
import all HodgeAtoms.Nodes.Concepts.cotangent_tower_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.degree_zero_augmentation_steps.generators

public section
open CategoryTheory CategoryTheory.Limits
namespace HodgeAtoms.Stack
open PresheafCotangent
universe u

/-- Changing the base algebra sends each augmented differential to the
differential of its image. -/
theorem augmentedModule_changeBase {C : Type u} [SmallCategory C]
    {A B R : Cᵒᵖ ⥤ CommRingCat.{u}} (a : A ⟶ B) (b : B ⟶ R)
    (P : Over (Under.mk (a ≫ b))) (Q : Over (Under.mk b))
    (k : P.left.right ⟶ Q.left.right)
    (he : k ≫ Q.hom.right = P.hom.right)
    (hc : P.left.hom ≫ k = a ≫ Q.left.hom) :
    ∃ w : augmentedModule P ⟶ augmentedModule Q,
      ∀ U x, w.app U (generator P U x) = generator Q U (k.app U x) := by
  obtain ⟨e, h⟩ := augmentedModule_derivationEquiv P (augmentedModule Q)
  let D : PresheafOfModulesOfCommRing.Derivation'
      ((PresheafOfModules.pushforward.{u} (F := 𝟭 C)
        (R := R ⋙ forget₂ CommRingCat RingCat.{u})
        (Functor.whiskerRight P.hom.right (forget₂ CommRingCat RingCat))).obj
          (augmentedModule Q)) P.left.hom := {
    d := fun {U} => AddMonoidHom.mk' (fun x => generator Q U (k.app U x)) (by
      intro x y
      rw [map_add, generator_add]
      rfl)
    d_mul := by
      intro U x y
      have hw (z : P.left.right.obj U) :
          Q.hom.right.app U (k.app U z) = P.hom.right.app U z :=
        congrArg (fun m : P.left.right ⟶ R => m.app U z) he
      change generator Q U (k.app U (x * y)) =
        P.hom.right.app U x • generator Q U (k.app U y) +
          P.hom.right.app U y • generator Q U (k.app U x)
      rw [map_mul, generator_mul, hw, hw]
    d_app := by
      intro U x
      change generator Q U ((P.left.hom ≫ k).app U x) = 0
      rw [hc]
      exact generator_algebraMap Q U (a.app U x)
    d_map := by
      intro U V f x
      change generator Q V ((P.left.right.map f ≫ k.app V) x) =
        (augmentedModule Q).map f (generator Q U (k.app U x))
      rw [k.naturality]
      exact generator_map Q f _ }
  refine ⟨e.symm D, fun U x => ?_⟩
  rw [← h, Equiv.apply_symm_apply]
  rfl

set_option backward.isDefEq.respectTransparency false

/-- A simplicial change of coefficients acts naturally on augmented differentials. -/
theorem augmentedDifferentials_changeBase {C : Type u} [SmallCategory C]
    {A B R : Cᵒᵖ ⥤ CommRingCat.{u}} (a : A ⟶ B) (b : B ⟶ R)
    (X : SimplicialObject (Over (Under.mk (a ≫ b))))
    (Z : SimplicialObject (Over (Under.mk b)))
    (ψ : ∀ n, (X.obj n).left.right ⟶ (Z.obj n).left.right)
    (hn : ∀ {n m} (θ : n ⟶ m), (X.map θ).left.right ≫ ψ m = ψ n ≫ (Z.map θ).left.right)
    (he : ∀ n, ψ n ≫ (Z.obj n).hom.right = (X.obj n).hom.right)
    (hc : ∀ n, (X.obj n).left.hom ≫ ψ n = a ≫ (Z.obj n).left.hom) :
    ∃ w : X ⋙ augmentedDifferentials (a ≫ b) ⟶ Z ⋙ augmentedDifferentials b,
      ∀ n U x, (w.app n).app U (generator (X.obj n) U x) =
        generator (Z.obj n) U ((ψ n).app U x) := by
  have h (n : SimplexCategoryᵒᵖ) := augmentedModule_changeBase a b
    (X.obj n) (Z.obj n) (ψ n) (he n) (hc n)
  let w := fun n => (h n).choose
  have hw := fun n => (h n).choose_spec
  have nat (n m : SimplexCategoryᵒᵖ) (θ : n ⟶ m) :
      augmentedModuleMap (X.map θ) ≫ w m = w n ≫ augmentedModuleMap (Z.map θ) := by
    refine augmentedModule_hom_ext (X.obj n) (M := augmentedModule (Z.obj m)) ?_
    intro U x
    change (w m).app U ((augmentedModuleMap (X.map θ)).app U (generator (X.obj n) U x)) =
      (augmentedModuleMap (Z.map θ)).app U ((w n).app U (generator (X.obj n) U x))
    have hw' (n) (U) (x) : (w n).app U (generator (X.obj n) U x) = generator (Z.obj n) U ((ψ n).app U x) := hw n U x
    rw [augmentedModuleMap_generator, hw' m, hw' n, augmentedModuleMap_generator]
    have key := congrArg (fun k : (X.obj n).left.right ⟶ (Z.obj m).left.right => k.app U x) (hn θ)
    change (ψ m).app U ((X.map θ).left.right.app U x) =
      (Z.map θ).left.right.app U ((ψ n).app U x) at key
    rw [key]
  let W : X ⋙ augmentedDifferentials (a ≫ b) ⟶ Z ⋙ augmentedDifferentials b :=
    { app := w, naturality := fun {n m} θ => nat n m θ }
  exact ⟨W, hw⟩

/-- It suffices to compare the polynomial resolutions before taking differentials. -/
theorem cotangentTowerComparison_of_polynomial {E : Type u} [SmallCategory E]
    {J : GrothendieckTopology E}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {A P R : Sheaf J CommRingCat.{u}} (a : A ⟶ P) (b : P ⟶ R)
    (hs :
      let Y := towerStages a.hom b.hom
      let Z := presheafCotangentAugmentedStages b.hom
      ∃ ψ : ∀ n, (Y.obj n).left.right.right ⟶ (Z.obj n).left.right,
        (∀ {n m} (θ : n ⟶ m), (Y.map θ).left.right.right ≫ ψ m = ψ n ≫ (Z.map θ).left.right) ∧
        (∀ n, ψ n ≫ (Z.obj n).hom.right = (Y.obj n).hom.right.right) ∧
        (∀ n, (Y.obj n).left.hom.right ≫ ψ n = (Y.obj n).hom.left.right ≫ (Z.obj n).left.hom)) :
    ∃ r, IsCotangentTowerComparison a b r := by
  apply cotangentTowerComparison_of_stages
  let Y := towerStages a.hom b.hom
  let Z := presheafCotangentAugmentedStages b.hom
  let F := towerRightAug a.hom b.hom
  obtain ⟨ψ, hn, he, hc⟩ := hs
  have ha (n) : (F.obj (Y.obj n)).left.hom ≫ ψ n = a.hom ≫ (Z.obj n).left.hom := by
    change (Y.obj n).left.right.hom ≫ ψ n = _
    rw [← Under.w (Y.obj n).left.hom]
    rw [Category.assoc, hc, ← Category.assoc, Under.w (Y.obj n).hom.left]
    rfl
  obtain ⟨w, hw⟩ := augmentedDifferentials_changeBase a.hom b.hom (Y ⋙ F) Z ψ hn he ha
  exact ⟨ψ, w, hn, he, hc, hw⟩

end HodgeAtoms.Stack
