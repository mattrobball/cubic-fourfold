module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import StacksFrontier.AlgebraicGeometry.Descent.FppfLocalOnBase.Entries

public section

open CategoryTheory Limits AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Finite surjectivity can be tested after an étale lift around each point. -/
theorem finite_surjective_of_etale_tests {Z T : Scheme.{u}} (f : Z ⟶ T)
    (W : T → Scheme.{u}) (q : ∀ x, W x ⟶ T) (he : ∀ x, Etale (q x))
    (hs : ∀ x, ∃ y, q x y = x)
    (ht : ∀ x, IsFinite (pullback.snd f (q x)) ∧ Surjective (pullback.snd f (q x))) :
    IsFinite f ∧ Surjective f := by
  have hc : Presieve.ofArrows W q ∈ Scheme.fppfPrecoverage T := by
    apply (Scheme.ofArrows_mem_precoverage_iff (@Flat ⊓ @LocallyOfFinitePresentation)).mpr
    exact ⟨fun x => ⟨x, hs x⟩, fun x => by have := he x; exact ⟨inferInstance, inferInstance⟩⟩
  constructor
  · apply (MorphismProperty.IsLocalAtTarget.iff_of_forall_pullbackSnd (P := @IsFinite) hc).mpr
    rintro _ _ _ ⟨x⟩
    exact (ht x).1
  · refine ⟨fun x => ?_⟩
    obtain ⟨y, hy⟩ := hs x
    obtain ⟨z, hz⟩ := (ht x).2.surj y
    refine ⟨pullback.fst f (q x) z, ?_⟩
    rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply, hz, hy]

end HodgeAtoms.Stack
