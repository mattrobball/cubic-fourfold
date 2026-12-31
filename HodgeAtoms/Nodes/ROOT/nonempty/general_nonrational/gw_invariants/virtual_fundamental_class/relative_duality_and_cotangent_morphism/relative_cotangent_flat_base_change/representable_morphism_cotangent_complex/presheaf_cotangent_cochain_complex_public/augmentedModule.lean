module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.AlgebraicTopology.MooreComplex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.presheaf_polynomial_resolution

@[expose] public noncomputable section

open CategoryTheory Opposite PresheafOfModulesOfCommRing
open PresheafOfModulesOfCommRing.DifferentialsConstruction

namespace HodgeAtoms.Stack

universe u

namespace PresheafCotangent

variable {C : Type u} [SmallCategory C] {A B : Cᵒᵖ ⥤ CommRingCat.{u}}
  {φ : A ⟶ B}

local notation "Aug" => Over (Under.mk φ)
/-- The relative differentials tensored with the final algebra along the augmentation. -/
abbrev augmentedModule (P : Aug) : PresheafOfModulesOfCommRing.{u} B :=
  (PresheafOfModules.pullback.{u} (F := 𝟭 C) (Functor.whiskerRight P.hom.right (forget₂ CommRingCat RingCat))).obj
    (relativeDifferentials' P.left.hom)

/-- The differential on each section, with values in the augmented module. -/
def generator (P : Aug) (U : Cᵒᵖ) (x : P.left.right.obj U) :
    (augmentedModule P).obj U :=
  ((PresheafOfModules.pullbackPushforwardAdjunction.{u} (F := 𝟭 C)
    (R := B ⋙ forget₂ CommRingCat RingCat.{u})
    (S := P.left.right ⋙ forget₂ CommRingCat RingCat.{u})
    (Functor.whiskerRight P.hom.right (forget₂ CommRingCat RingCat))).unit.app _).app U ((derivation' P.left.hom).d x)

theorem generator_map (P : Aug) {U V : Cᵒᵖ} (a : U ⟶ V) (x : P.left.right.obj U) :
    generator P V (P.left.right.map a x) =
      (augmentedModule P).map a (generator P U x) := by
  unfold generator
  rw [PresheafOfModulesOfCommRing.Derivation.d_map]
  exact PresheafOfModules.naturality_apply ((PresheafOfModules.pullbackPushforwardAdjunction.{u} (F := 𝟭 C)
    (R := B ⋙ forget₂ CommRingCat RingCat.{u})
    (S := P.left.right ⋙ forget₂ CommRingCat RingCat.{u})
    (Functor.whiskerRight P.hom.right (forget₂ CommRingCat RingCat))).unit.app _) a _

/-- Substitute a morphism of augmented algebras into the universal derivation. -/
def substitute {P Q : Aug} (k : P ⟶ Q) :
    PresheafOfModulesOfCommRing.Derivation'
      ((PresheafOfModules.pushforward.{u} (F := 𝟭 C)
        (R := B ⋙ forget₂ CommRingCat RingCat.{u}) (Functor.whiskerRight P.hom.right (forget₂ CommRingCat RingCat))).obj (augmentedModule Q)) P.left.hom where
  d {U} := AddMonoidHom.mk' (fun x => generator Q U (k.left.right.app U x)) (by
    intro x y
    rw [map_add]
    unfold generator
    rw [map_add, map_add]
    rfl)
  d_mul {U} x y := by
    have hw := congrArg (fun a : P.left ⟶ Under.mk φ => a.right.app U) (Over.w k)
    change k.left.right.app U ≫ Q.hom.right.app U = P.hom.right.app U at hw
    change generator Q U (k.left.right.app U (x * y)) =
      (P.hom.right.app U x) • generator Q U (k.left.right.app U y) +
        (P.hom.right.app U y) • generator Q U (k.left.right.app U x)
    rw [map_mul]
    unfold generator
    rw [PresheafOfModulesOfCommRing.Derivation.d_mul, map_add, map_smul, map_smul]
    have h (z : P.left.right.obj U) :
        Q.hom.right.app U (k.left.right.app U z) = P.hom.right.app U z :=
      congrArg (fun a : P.left.right.obj U ⟶ B.obj U => a z) hw
    change (Q.hom.right.app U (k.left.right.app U x)) • (generator Q U (k.left.right.app U y)) +
      (Q.hom.right.app U (k.left.right.app U y)) • (generator Q U (k.left.right.app U x)) = _
    rw [h x, h y]
    rfl
  d_app {U} a := by
    have hw := congrArg (fun m : A ⟶ Q.left.right => m.app U) (Under.w k.left)
    change P.left.hom.app U ≫ k.left.right.app U = Q.left.hom.app U at hw
    have h := congrArg (fun m : A.obj U ⟶ Q.left.right.obj U => m a) hw
    change generator Q U (k.left.right.app U (P.left.hom.app U a)) = 0
    change k.left.right.app U (P.left.hom.app U a) = Q.left.hom.app U a at h
    rw [h]
    unfold generator
    rw [Derivation'.d_app, map_zero]
    rfl
  d_map {U V} a x := by
    have h := congrArg (fun m : P.left.right.obj U ⟶ Q.left.right.obj V => m x)
      (k.left.right.naturality a)
    change k.left.right.app V (P.left.right.map a x) =
      Q.left.right.map a (k.left.right.app U x) at h
    change generator Q V (k.left.right.app V (P.left.right.map a x)) =
      (augmentedModule Q).map a (generator Q U (k.left.right.app U x))
    rw [h, generator_map]

/-- The induced map between the relative differential modules extended along the
augmentations. It sends the class of `d x ⊗ 1` to the class of `d (k x) ⊗ 1`. -/
def augmentedModuleMap {P Q : Aug} (k : P ⟶ Q) : augmentedModule P ⟶ augmentedModule Q :=
  ((PresheafOfModules.pullbackPushforwardAdjunction.{u} (F := 𝟭 C)
    (R := B ⋙ forget₂ CommRingCat RingCat.{u})
    (S := P.left.right ⋙ forget₂ CommRingCat RingCat.{u})
    (Functor.whiskerRight P.hom.right (forget₂ CommRingCat RingCat))).homEquiv _ _).symm
    ((isUniversal' P.left.hom).desc (substitute k))

theorem augmentedModuleMap_generator {P Q : Aug} (k : P ⟶ Q)
    (U : Cᵒᵖ) (x : P.left.right.obj U) :
    (augmentedModuleMap k).app U (generator P U x) =
      generator Q U (k.left.right.app U x) := by
  have h := (PresheafOfModules.pullbackPushforwardAdjunction.{u} (F := 𝟭 C)
    (R := B ⋙ forget₂ CommRingCat RingCat.{u})
    (S := P.left.right ⋙ forget₂ CommRingCat RingCat.{u})
    (Functor.whiskerRight P.hom.right (forget₂ CommRingCat RingCat))).homEquiv _ _ |>.apply_symm_apply
    ((isUniversal' P.left.hom).desc (substitute k))
  change (PresheafOfModules.pullbackPushforwardAdjunction.{u} (F := 𝟭 C)
    (R := B ⋙ forget₂ CommRingCat RingCat.{u})
    (S := P.left.right ⋙ forget₂ CommRingCat RingCat.{u})
    (Functor.whiskerRight P.hom.right (forget₂ CommRingCat RingCat))).homEquiv _ _ (augmentedModuleMap k) =
    (isUniversal' P.left.hom).desc (substitute k) at h
  rw [Adjunction.homEquiv_unit] at h
  have h₁ := congrArg (fun f => f.app U ((derivation' P.left.hom).d x)) h
  have h₂ := PresheafOfModulesOfCommRing.Derivation.congr_d
    ((isUniversal' P.left.hom).fac (substitute k)) x
  exact h₁.trans h₂

theorem augmentedModule_hom_ext (P : Aug) {M : PresheafOfModulesOfCommRing.{u} B}
    {f g : augmentedModule P ⟶ M}
    (h : ∀ (U : Cᵒᵖ) (x : P.left.right.obj U),
      f.app U (generator P U x) = g.app U (generator P U x)) :
    f = g := by
  apply ((PresheafOfModules.pullbackPushforwardAdjunction.{u} (F := 𝟭 C)
    (R := B ⋙ forget₂ CommRingCat RingCat.{u})
    (S := P.left.right ⋙ forget₂ CommRingCat RingCat.{u})
    (Functor.whiskerRight P.hom.right (forget₂ CommRingCat RingCat))).homEquiv _ _).injective
  apply (isUniversal' P.left.hom).postcomp_injective
  ext U x
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  exact h U x

/-- The functor taking an augmented algebra `P` to its relative differentials over `A`,
extended to `B` along its augmentation `P ⟶ B`; on morphisms it is induced by the map
of augmented algebras. -/
def augmentedDifferentials (φ : A ⟶ B) :
    Over (Under.mk φ) ⥤ PresheafOfModulesOfCommRing.{u} B where
  obj := augmentedModule
  map := augmentedModuleMap
  map_id P := by
    apply augmentedModule_hom_ext P
    intro U x
    exact augmentedModuleMap_generator (𝟙 P) U x
  map_comp {P Q R} k l := by
    apply augmentedModule_hom_ext P
    intro U x
    rw [augmentedModuleMap_generator]
    change generator R U (l.left.right.app U (k.left.right.app U x)) =
      (augmentedModuleMap l).app U ((augmentedModuleMap k).app U (generator P U x))
    rw [augmentedModuleMap_generator, augmentedModuleMap_generator]

end PresheafCotangent

/-- The augmented polynomial stages, viewed in the category of algebras over the augmentation. -/
def presheafCotangentAugmentedStages
    {C : Type u} [SmallCategory C] {A B : Cᵒᵖ ⥤ CommRingCat.{u}} (φ : A ⟶ B) :
    SimplicialObject (Over (Under.mk φ)) :=
  let P := (PresheafPolynomial.resolution A).obj (Under.mk φ)
  let aug : P.left ⟶ (Functor.const _).obj (Under.mk φ) := P.hom
  P.left.toOver (Under.mk φ) aug.app (fun a => (aug.naturality a).trans (Category.comp_id _))

/-- The simplicial module of relative differentials at the augmentation. -/
def presheafCotangentSimplicialModule
    {C : Type u} [SmallCategory C] {A B : Cᵒᵖ ⥤ CommRingCat.{u}} (φ : A ⟶ B) :
    SimplicialObject (PresheafOfModulesOfCommRing.{u} B) :=
  presheafCotangentAugmentedStages φ ⋙ PresheafCotangent.augmentedDifferentials φ


end HodgeAtoms.Stack
