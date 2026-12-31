module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Action
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.unit_point

/-!
# Equivariance on points with values in algebras

A morphism from an affine scheme with an action of the multiplicative group is equivariant if it is
equivariant on points with values in algebras over the base field.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.DiagonalizableGroup
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

universe u

variable (K : Type u) [Field K]

/-- The product of the multiplicative group with an affine scheme is affine. -/
theorem isAffine_multiplicativeGroupScheme_tensor (V : Over (Spec (CommRingCat.of K)))
    [IsAffine V.left] : IsAffine ((multiplicativeGroupScheme K).X ⊗ V).left := by
  have hIsG : IsAffine (multiplicativeGroupScheme K).X.left :=
    IsAffine.of_isIso (eqToHom (groupScheme_X_left K multiplicativeCharacterGroup))
  exact inferInstanceAs (IsAffine (pullback (multiplicativeGroupScheme K).X.hom V.hom))

/-- For an affine source, equivariance for the multiplicative group may be checked on points with
values in algebras over the base field. -/
theorem isModHom_of_algebra_points (V X : Over (Spec (CommRingCat.of K))) [IsAffine V.left]
    [ModObj (multiplicativeGroupScheme K).X V] [ModObj (multiplicativeGroupScheme K).X X]
    (f : V ⟶ X)
    (H : ∀ (C : Type u) [CommRing C] [Algebra K C]
      (t : (Spec (CommRingCat.of C)).asOver (Spec (CommRingCat.of K)) ⟶
        (multiplicativeGroupScheme K).X)
      (v : (Spec (CommRingCat.of C)).asOver (Spec (CommRingCat.of K)) ⟶ V),
      (t • v) ≫ f = t • (v ≫ f)) : IsModHom (multiplicativeGroupScheme K).X f := by
  have := isAffine_multiplicativeGroupScheme_tensor K V
  obtain ⟨C, _, _, ⟨e⟩⟩ := exists_specOver_iso K ((multiplicativeGroupScheme K).X ⊗ V)
  refine ⟨?_⟩
  rw [← cancel_epi e.hom]
  have h := H C (e.hom ≫ fst (multiplicativeGroupScheme K).X V)
    (e.hom ≫ snd (multiplicativeGroupScheme K).X V)
  change (lift (e.hom ≫ fst (multiplicativeGroupScheme K).X V)
      (e.hom ≫ snd (multiplicativeGroupScheme K).X V) ≫ γ[(multiplicativeGroupScheme K).X, V]) ≫ f =
    lift (e.hom ≫ fst (multiplicativeGroupScheme K).X V)
      ((e.hom ≫ snd (multiplicativeGroupScheme K).X V) ≫ f) ≫
        γ[(multiplicativeGroupScheme K).X, X] at h
  have h1 : lift (e.hom ≫ fst (multiplicativeGroupScheme K).X V)
      (e.hom ≫ snd (multiplicativeGroupScheme K).X V) = e.hom := by
    rw [← comp_lift, lift_fst_snd, Category.comp_id]
  have h2 : lift (e.hom ≫ fst (multiplicativeGroupScheme K).X V)
      ((e.hom ≫ snd (multiplicativeGroupScheme K).X V) ≫ f) =
        e.hom ≫ (multiplicativeGroupScheme K).X ◁ f := by
    rw [← lift_whiskerLeft, h1]
  rw [h1, h2, Category.assoc, Category.assoc] at h
  exact h

end HodgeAtoms
