module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.cotangent_tower_pullback_comparison
import Mathlib.CategoryTheory.Adjunction.Whiskering
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.presheaf_cotangent_cochain_complex_public.augmentedModule.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.degree_zero_augmentation_steps.generators

public section
open CategoryTheory CategoryTheory.Limits
namespace HodgeAtoms.Stack
open PresheafCotangent
universe u
set_option backward.isDefEq.respectTransparency false

/-- Changing the augmentation ring induces a semilinear map on augmented
differentials. -/
theorem augmentedModule_changeAugmentation {C : Type u} [SmallCategory C]
    {A B R : Cᵒᵖ ⥤ CommRingCat.{u}} (a : A ⟶ B) (b : B ⟶ R)
    (P : Over (Under.mk a)) (Q : Over (Under.mk (a ≫ b)))
    (k : P.left.right ⟶ Q.left.right)
    (he : k ≫ Q.hom.right = P.hom.right ≫ b)
    (hc : P.left.hom ≫ k = Q.left.hom) :
    let F := PresheafOfModules.restrictScalars.{u}
      (Functor.whiskerRight b (forget₂ CommRingCat RingCat))
    ∃ w : augmentedModule P ⟶ F.obj (augmentedModule Q),
      ∀ U x, w.app U (generator P U x) = generator Q U (k.app U x) := by
  intro F
  let M := F.obj (augmentedModule Q)
  obtain ⟨e, h⟩ := augmentedModule_derivationEquiv P M
  let D : PresheafOfModulesOfCommRing.Derivation'
      ((PresheafOfModules.pushforward.{u} (F := 𝟭 C)
        (R := B ⋙ forget₂ CommRingCat RingCat.{u})
        (Functor.whiskerRight P.hom.right (forget₂ CommRingCat RingCat))).obj M) P.left.hom := {
    d := fun {U} => AddMonoidHom.mk' (fun x => generator Q U (k.app U x)) (by
      intro x y
      rw [map_add, generator_add])
    d_mul := by
      intro U x y
      have hw (z : P.left.right.obj U) :
          Q.hom.right.app U (k.app U z) = b.app U (P.hom.right.app U z) :=
        congrArg (fun m : P.left.right ⟶ R => m.app U z) he
      change generator Q U (k.app U (x * y)) =
        b.app U (P.hom.right.app U x) • generator Q U (k.app U y) +
          b.app U (P.hom.right.app U y) • generator Q U (k.app U x)
      rw [map_mul, generator_mul, hw, hw]
    d_app := by
      intro U x
      change generator Q U ((P.left.hom ≫ k).app U x) = 0
      rw [hc]
      exact generator_algebraMap Q U x
    d_map := by
      intro U V f x
      change generator Q V ((P.left.right.map f ≫ k.app V) x) =
        (augmentedModule Q).map f (generator Q U (k.app U x))
      rw [k.naturality]
      exact generator_map Q f _ }
  refine ⟨e.symm D, fun U x => ?_⟩
  rw [← h, Equiv.apply_symm_apply]
  rfl

/-- A simplicial change of augmentation acts naturally on augmented differentials. -/
theorem augmentedDifferentials_changeAugmentation {C : Type u} [SmallCategory C]
    {A B R : Cᵒᵖ ⥤ CommRingCat.{u}} (a : A ⟶ B) (b : B ⟶ R)
    (X : SimplicialObject (Over (Under.mk a)))
    (Z : SimplicialObject (Over (Under.mk (a ≫ b))))
    (ψ : ∀ n, (X.obj n).left.right ⟶ (Z.obj n).left.right)
    (hn : ∀ {n m} (θ : n ⟶ m), (X.map θ).left.right ≫ ψ m = ψ n ≫ (Z.map θ).left.right)
    (he : ∀ n, ψ n ≫ (Z.obj n).hom.right = (X.obj n).hom.right ≫ b)
    (hc : ∀ n, (X.obj n).left.hom ≫ ψ n = (Z.obj n).left.hom) :
    let F := PresheafOfModules.restrictScalars.{u}
      (Functor.whiskerRight b (forget₂ CommRingCat RingCat))
    ∃ w : X ⋙ augmentedDifferentials a ⟶ (Z ⋙ augmentedDifferentials (a ≫ b)) ⋙ F,
      ∀ n U x, (w.app n).app U (generator (X.obj n) U x) =
        generator (Z.obj n) U ((ψ n).app U x) := by
  intro F
  have h (n : SimplexCategoryᵒᵖ) := augmentedModule_changeAugmentation a b
    (X.obj n) (Z.obj n) (ψ n) (he n) (hc n)
  let w := fun n => (h n).choose
  have hw := fun n => (h n).choose_spec
  have nat (n m : SimplexCategoryᵒᵖ) (θ : n ⟶ m) :
      augmentedModuleMap (X.map θ) ≫ w m = w n ≫ F.map (augmentedModuleMap (Z.map θ)) := by
    refine augmentedModule_hom_ext (X.obj n) (M := F.obj (augmentedModule (Z.obj m))) ?_
    intro U x
    change (w m).app U ((augmentedModuleMap (X.map θ)).app U (generator (X.obj n) U x)) =
      (augmentedModuleMap (Z.map θ)).app U ((w n).app U (generator (X.obj n) U x))
    have hw' (n) (U) (x) : (w n).app U (generator (X.obj n) U x) = generator (Z.obj n) U ((ψ n).app U x) := hw n U x
    rw [augmentedModuleMap_generator, hw' m, hw' n, augmentedModuleMap_generator]
    have key := congrArg (fun k : (X.obj n).left.right ⟶ (Z.obj m).left.right => k.app U x) (hn θ)
    change (ψ m).app U ((X.map θ).left.right.app U x) =
      (Z.map θ).left.right.app U ((ψ n).app U x) at key
    rw [key]
  let W : X ⋙ augmentedDifferentials a ⟶ (Z ⋙ augmentedDifferentials (a ≫ b)) ⋙ F :=
    { app := w, naturality := fun {n m} θ => nat n m θ }
  exact ⟨W, hw⟩


/-- Sheafify a simplicial semilinear map, retaining its evaluation on the unit. -/
theorem sheafifyRestrictScalarsMap {C : Type u} [SmallCategory C]
    {J : GrothendieckTopology C}
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {B R : Sheaf J RingCat.{u}} (b : B ⟶ R)
    (X : SimplicialObject (PresheafOfModules.{u} B.obj))
    (Z : SimplicialObject (PresheafOfModules.{u} R.obj))
    (w : X ⟶ Z ⋙ PresheafOfModules.restrictScalars b.hom) :
    let F := PresheafOfModules.sheafificationAdjunction.{u} (𝟙 B.obj) (R := B)
    let G := PresheafOfModules.sheafificationAdjunction.{u} (𝟙 R.obj) (R := R)
    ∃ e : X ⋙ (PresheafOfModules.sheafification (R := B) (𝟙 B.obj)) ⟶ (Z ⋙ (PresheafOfModules.sheafification (R := R) (𝟙 R.obj))) ⋙ SheafOfModules.restrictScalars b,
      ∀ n V x, (e.app n).val.app V ((F.unit.app (X.obj n)).app V x) =
        (G.unit.app (Z.obj n)).app V ((w.app n).app V x) := by
  intro F G
  let L := SheafOfModules.restrictScalars.{u} b
  let T := PresheafOfModules.restrictScalars.{u} b.hom
  let f : X ⟶ ((Z ⋙ (PresheafOfModules.sheafification (R := R) (𝟙 R.obj))) ⋙ L) ⋙ (SheafOfModules.forget B ⋙ PresheafOfModules.restrictScalars (𝟙 B.obj)) :=
    w ≫ Functor.whiskerRight (Functor.whiskerLeft Z G.unit) T
  let adj := F.whiskerRight SimplexCategoryᵒᵖ
  let e := (adj.homEquiv X ((Z ⋙ (PresheafOfModules.sheafification (R := R) (𝟙 R.obj))) ⋙ L)).symm f
  refine ⟨e, fun n V x => ?_⟩
  have h := (adj.homEquiv X ((Z ⋙ (PresheafOfModules.sheafification (R := R) (𝟙 R.obj))) ⋙ L)).apply_symm_apply f
  exact congrArg (fun k : X ⟶ ((Z ⋙ (PresheafOfModules.sheafification (R := R) (𝟙 R.obj))) ⋙ L) ⋙ (SheafOfModules.forget B ⋙ PresheafOfModules.restrictScalars (𝟙 B.obj)) => (k.app n).app V x) h

end HodgeAtoms.Stack
