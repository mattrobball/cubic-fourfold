module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coeff.api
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
/-- Transport a map out of augmented differentials across a change of
coefficients and an isomorphism of the resolved algebras. -/
theorem augmentedModule_changeAugmentation_inverse {C : Type u} [SmallCategory C]
    {A B R : Cᵒᵖ ⥤ CommRingCat.{u}} (a : A ⟶ B) (b : B ⟶ R)
    (P : Over (Under.mk a)) (Q : Over (Under.mk (a ≫ b)))
    (j : Q.left.right ⟶ P.left.right)
    (he : j ≫ P.hom.right ≫ b = Q.hom.right)
    (hc : Q.left.hom ≫ j = P.left.hom)
    (M : PresheafOfModulesOfCommRing.{u} R)
    (f : augmentedModule P ⟶ (PresheafOfModules.restrictScalars.{u}
      (Functor.whiskerRight b (forget₂ CommRingCat RingCat))).obj M) :
    ∃ g : augmentedModule Q ⟶ M,
      ∀ U x, g.app U (generator Q U x) = f.app U (generator P U (j.app U x)) := by
  obtain ⟨e, h⟩ := augmentedModule_derivationEquiv Q M
  let D : PresheafOfModulesOfCommRing.Derivation'
      ((PresheafOfModules.pushforward.{u} (F := 𝟭 C)
        (R := R ⋙ forget₂ CommRingCat RingCat.{u})
        (Functor.whiskerRight Q.hom.right (forget₂ CommRingCat RingCat))).obj M) Q.left.hom := {
    d := fun {U} => AddMonoidHom.mk' (fun x => f.app U (generator P U (j.app U x))) (by
      intro x y
      rw [map_add, generator_add, map_add])
    d_mul := by
      intro U x y
      have hw (z : Q.left.right.obj U) :
          b.app U (P.hom.right.app U (j.app U z)) = Q.hom.right.app U z :=
        congrArg (fun m : Q.left.right ⟶ R => m.app U z) he
      change f.app U (generator P U (j.app U (x * y))) =
        Q.hom.right.app U x • (show M.obj U from f.app U (generator P U (j.app U y))) +
          Q.hom.right.app U y • (show M.obj U from f.app U (generator P U (j.app U x)))
      rw [map_mul, generator_mul, map_add, map_smul, map_smul, ← hw, ← hw]
      rfl
    d_app := by
      intro U x
      change f.app U (generator P U ((Q.left.hom ≫ j).app U x)) = 0
      rw [hc, generator_algebraMap, map_zero]
    d_map := by
      intro U V l x
      change f.app V (generator P V ((Q.left.right.map l ≫ j.app V) x)) =
        M.map l (f.app U (generator P U (j.app U x)))
      rw [j.naturality]
      change f.app V (generator P V (P.left.right.map l (j.app U x))) = _
      rw [generator_map]
      exact congrArg (fun m => m (generator P U (j.app U x))) (f.naturality l) }
  refine ⟨e.symm D, fun U x => ?_⟩
  rw [← h, Equiv.apply_symm_apply]
  rfl

/-- Maps out of augmented differentials into a module over the new
coefficient ring are equivalent to maps into its restriction of scalars. -/
theorem augmentedModule_changeAugmentationEquiv {C : Type u} [SmallCategory C]
    {A B R : Cᵒᵖ ⥤ CommRingCat.{u}} (a : A ⟶ B) (b : B ⟶ R)
    (P : Over (Under.mk a)) (Q : Over (Under.mk (a ≫ b)))
    (k : P.left.right ⟶ Q.left.right) [IsIso k]
    (he : k ≫ Q.hom.right = P.hom.right ≫ b)
    (hc : P.left.hom ≫ k = Q.left.hom)
    (M : PresheafOfModulesOfCommRing.{u} R) :
    let F := PresheafOfModules.restrictScalars.{u}
      (Functor.whiskerRight b (forget₂ CommRingCat RingCat))
    ∃ e : (augmentedModule Q ⟶ M) ≃ (augmentedModule P ⟶ F.obj M),
      ∀ g U x, (e g).app U (generator P U x) = g.app U (generator Q U (k.app U x)) := by
  intro F
  obtain ⟨w, hw⟩ := augmentedModule_changeAugmentation a b P Q k he hc
  let h (f : augmentedModule P ⟶ F.obj M) :=
    augmentedModule_changeAugmentation_inverse a b P Q (inv k)
      (by rw [← he, IsIso.inv_hom_id_assoc]) (by rw [← hc, Category.assoc, IsIso.hom_inv_id,
        Category.comp_id]) M f
  let t (g : augmentedModule Q ⟶ M) := w ≫ F.map g
  have ht (g : augmentedModule Q ⟶ M) (U) (x) :
      (t g).app U (generator P U x) = g.app U (generator Q U (k.app U x)) := by
    change g.app U (w.app U (generator P U x)) = _
    rw [hw]
  refine ⟨⟨t, fun f => (h f).choose, ?_, ?_⟩, ht⟩
  · intro g
    apply augmentedModule_hom_ext Q
    intro U x
    rw [(h (t g)).choose_spec, ht]
    have hv : k.app U ((inv k).app U x) = x :=
      congrArg (fun m : Q.left.right ⟶ Q.left.right => m.app U x) (IsIso.inv_hom_id k)
    rw [hv]
  · intro f
    apply augmentedModule_hom_ext P
    intro U x
    rw [ht, (h f).choose_spec]
    have hv : (inv k).app U (k.app U x) = x :=
      congrArg (fun m : P.left.right ⟶ P.left.right => m.app U x) (IsIso.hom_inv_id k)
    rw [hv]

end HodgeAtoms.Stack
