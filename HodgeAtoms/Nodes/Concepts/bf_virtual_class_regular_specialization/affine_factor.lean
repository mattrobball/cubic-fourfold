module

public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import StacksFrontier.AlgebraicGeometry.GroupScheme.Examples.Additive

public section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms.Stack

/-- Affine members of any fppf covering sieve detect equality of global sections. -/
theorem regularSpecialization_affineSections {T : Scheme.{0}} (S : Sieve T)
    (hS : S ∈ Scheme.fppfTopology T) (x y : Γ(T, ⊤))
    (h : ∀ ⦃U : Scheme.{0}⦄ (f : U ⟶ T), S f → IsAffine U → f.appTop x = f.appTop y) :
    x = y := by
  let P := Scheme.Γ.{0} ⋙ forget CommRingCat
  have : P.IsRepresentable := Stacks.AlgebraicGeometry.globalSectionsRepresentableBy.isRepresentable
  have hs : Presieve.IsSheaf Scheme.fppfTopology P :=
    GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _
  refine (hs.isSeparated S hS).ext (t₁ := x) (t₂ := y) ?_
  intro U f hf
  change f.appTop x = f.appTop y
  refine Scheme.OpenCover.ext_elem (U := ⊤) _ _ U.affineCover ?_
  intro i
  have he := h (U.affineCover.f i ≫ f) (S.downward_closed hf _) inferInstance
  rw [Scheme.Hom.comp_appTop] at he
  exact he

/-- A map from an algebra factors through a quotient if its restrictions
on the affine members of an fppf covering sieve do so as ring maps. -/
theorem regularSpecialization_affineFactor {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] {T : Scheme.{0}} [Algebra R Γ(T, ⊤)]
    (F : A →ₐ[R] B) (hF : Function.Surjective F) (u : A →ₐ[R] Γ(T, ⊤))
    (S : Sieve T) (hS : S ∈ Scheme.fppfTopology T)
    (h : ∀ ⦃U : Scheme.{0}⦄ (f : U ⟶ T), S f → IsAffine U →
      ∃ v : B →+* Γ(U, ⊤), ∀ a, v (F a) = f.appTop (u a)) :
    ∃ v : B →ₐ[R] Γ(T, ⊤), v.comp F = u := by
  have hk : RingHom.ker F.toRingHom ≤ RingHom.ker u.toRingHom := by
    intro a ha
    change F a = 0 at ha
    change u a = 0
    refine regularSpecialization_affineSections S hS _ _ ?_
    intro U f hf hU
    obtain ⟨v, hv⟩ := h f hf hU
    rw [← hv, ha, map_zero, map_zero]
  exact ⟨AlgHom.liftOfSurjective F hF u hk, AlgHom.liftOfSurjective_comp F hF u hk⟩

end HodgeAtoms.Stack
