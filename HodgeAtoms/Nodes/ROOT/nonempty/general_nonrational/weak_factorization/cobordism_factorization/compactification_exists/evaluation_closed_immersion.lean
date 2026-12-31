module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map
public import StacksFrontier.AlgebraicGeometry.RelativeVeryAmpleTwist.DegreeOne
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.evaluation_embedding.invertible_sheaf_projective_bundle_pi_is_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.very_ample_quotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.projective_bundle_quotient_transport
import Hironaka.Scheme.ProjectiveBundle.Proper
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import StacksFrontier.AlgebraicGeometry.RelativeVeryAmpleTwist.LocalOnBase

/-!
# Evaluation of a relatively very ample sheaf embeds in a projective bundle

For a proper morphism `π : X ⟶ Y` and a relatively very ample invertible sheaf `L` on `X` whose
direct image is of finite type, the evaluation `π^* π_* L ⟶ L` is an epimorphism and defines a
closed immersion of `X` into the projective bundle of `π_* L`.
-/

public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf)

universe u

namespace HodgeAtoms

/-- An isomorphism of quotients under pullback passes along a map of the source sheaf. -/
private theorem comparison_of_factorization {C D : Type*} [Category C] [Category D]
    (Fa Fb : C ⥤ D) {A A' L : C} (g : A ⟶ A') (ev : A' ⟶ L) (θ : Fa.obj L ≅ Fb.obj L)
    (τ : Fa.obj A ⟶ Fb.obj A) (τ' : Fa.obj A' ⟶ Fb.obj A')
    (hτ : Fa.map g ≫ τ' = τ ≫ Fb.map g) (h : Fa.map ev ≫ θ.hom = τ' ≫ Fb.map ev) :
    Fa.map (g ≫ ev) ≫ θ.hom = τ ≫ Fb.map (g ≫ ev) := by
  rw [Fa.map_comp, Fb.map_comp, Category.assoc, h, reassoc_of% hτ]

/-- The morphism to the projective bundle defined by the evaluation of a relatively very ample
sheaf is a monomorphism. -/
private theorem mono_evaluation {X Y : Scheme.{u}} (π : X ⟶ Y) (L : InvertibleSheaf X)
    [Stacks.Ample.IsInvertibleModule X L.obj]
    (hL : Stacks.Tag01VMVeryAmple.IsRelativelyVeryAmple π L.obj)
    [L.obj.IsQuasicoherent] [((pushforward π).obj L.obj).IsQuasicoherent]
    [Epi ((pullbackPushforwardAdjunction π).counit.app L.obj)] (j : X ⟶ L.obj.projectiveBundle)
    (hj : j ≫ L.obj.projectiveBundleπ = 𝟙 X) :
    Mono (j ≫ projectiveBundleMap π ((pushforward π).obj L.obj) L.obj
      ((pullbackPushforwardAdjunction π).counit.app L.obj)) := by
  obtain ⟨E, q, hq⟩ := exists_separating_quotient_of_isRelativelyVeryAmple π L.obj hL
  let i := j ≫ projectiveBundleMap π ((pushforward π).obj L.obj) L.obj
    ((pullbackPushforwardAdjunction π).counit.app L.obj)
  have hi : i ≫ projectiveBundleπ ((pushforward π).obj L.obj) = π := by
    rw [Category.assoc, projectiveBundleMap_comp_projectiveBundleπ, ← Category.assoc, hj,
      Category.id_comp]
  refine ⟨fun {W} a b h => ?_⟩
  have hab : a ≫ π = b ≫ π := by
    rw [← hi, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ projectiveBundleπ ((pushforward π).obj L.obj)) h
  have hinv : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X L.obj := L.property
  obtain ⟨θ, hθ⟩ := exists_quotient_iso_of_comp_projectiveBundleMap_eq π
    ⟨(pushforward π).obj L.obj, inferInstance⟩ ⟨L.obj, inferInstance⟩
    ((pullbackPushforwardAdjunction π).counit.app L.obj) j hj a b hab h
  let τ : pullback π ⋙ pullback a ⟶ pullback π ⋙ pullback b :=
    (pullbackComp a π).hom ≫ (pullbackCongr hab).hom ≫ (pullbackComp b π).inv
  let g : E ⟶ (pushforward π).obj L.obj := (pullbackPushforwardAdjunction π).homEquiv _ _ q
  have hg : (pullback π).map g ≫ (pullbackPushforwardAdjunction π).counit.app L.obj = q :=
    ((pullbackPushforwardAdjunction π).homEquiv_counit (X := E) (Y := L.obj) (g := g)).symm.trans
      (((pullbackPushforwardAdjunction π).homEquiv E L.obj).symm_apply_apply q)
  refine hq a b hab θ ?_
  rw [← hg]
  exact comparison_of_factorization (pullback a) (pullback b) ((pullback π).map g) _ θ (τ.app E)
    (τ.app ((pushforward π).obj L.obj)) (τ.naturality g) hθ

/-- Let `π : X ⟶ Y` be proper and let `L` be a relatively very ample invertible sheaf on `X` whose
direct image is of finite type. Then the evaluation `π^* π_* L ⟶ L` is an epimorphism, and the
morphism from `X` to the projective bundle of `π_* L` that it defines is a closed immersion. -/
theorem isClosedImmersion_evaluation_of_isRelativelyVeryAmple {X Y : Scheme.{u}} (π : X ⟶ Y)
    [IsProper π] (L : InvertibleSheaf X) [Stacks.Ample.IsInvertibleModule X L.obj]
    (hL : Stacks.Tag01VMVeryAmple.IsRelativelyVeryAmple π L.obj)
    [L.obj.IsQuasicoherent] [((pushforward π).obj L.obj).IsQuasicoherent]
    (hfin : SheafOfModules.IsFiniteType.{u} ((pushforward π).obj L.obj)) :
    ∃ (_ : Epi ((pullbackPushforwardAdjunction π).counit.app L.obj))
      (_ : IsIso L.obj.projectiveBundleπ),
      IsClosedImmersion (inv L.obj.projectiveBundleπ ≫
        projectiveBundleMap π ((pushforward π).obj L.obj) L.obj
          ((pullbackPushforwardAdjunction π).counit.app L.obj)) := by
  have hiso : IsIso L.obj.projectiveBundleπ := invertibleSheaf_projectiveBundleπ_isIso L
  obtain ⟨-, hepi, -⟩ := ((Stacks.Tag01VMVeryAmple.tfae_isRelativelyVeryAmple π L.obj).out 1 4).1 hL
  refine ⟨hepi, hiso, ?_⟩
  have hmono := mono_evaluation π L hL (inv L.obj.projectiveBundleπ) (IsIso.inv_hom_id _)
  have hp : IsProper (projectiveBundleπ ((pushforward π).obj L.obj)) :=
    isProper_projectiveBundleπ _
  refine (IsClosedImmersion.iff_isProper_and_mono _).2 ⟨?_, hmono⟩
  have h1 : (inv L.obj.projectiveBundleπ ≫ projectiveBundleMap π ((pushforward π).obj L.obj) L.obj
      ((pullbackPushforwardAdjunction π).counit.app L.obj)) ≫
        projectiveBundleπ ((pushforward π).obj L.obj) = π := by
    rw [Category.assoc, projectiveBundleMap_comp_projectiveBundleπ, IsIso.inv_hom_id_assoc]
  have h2 : IsProper ((inv L.obj.projectiveBundleπ ≫
      projectiveBundleMap π ((pushforward π).obj L.obj) L.obj
        ((pullbackPushforwardAdjunction π).counit.app L.obj)) ≫
          projectiveBundleπ ((pushforward π).obj L.obj)) := by
    rw [h1]
    infer_instance
  exact IsProper.of_comp _ (projectiveBundleπ ((pushforward π).obj L.obj))

end HodgeAtoms
