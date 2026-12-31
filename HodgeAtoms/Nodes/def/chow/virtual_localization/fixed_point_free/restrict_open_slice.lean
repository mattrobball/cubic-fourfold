module

public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.AlgebraicGeometry.PullbackCarrier

public section

open CategoryTheory Limits AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Restricting a slice to an invariant open restricts its saturation by the source map. -/
theorem exists_pullback_slice_restrict_open {Z R X : Scheme.{u}} (g : Z ⟶ X)
    (t s : R ⟶ X) (W : X.Opens) (h : ∀ x, s x ∈ W ↔ t x ∈ W) :
    let f := pullback.snd g t ≫ s
    ∃ b : (f ⁻¹ᵁ W).toScheme ⟶ (g ⁻¹ᵁ W).toScheme,
      IsPullback b ((f ⁻¹ᵁ W).ι ≫ pullback.snd g t) ((g ⁻¹ᵁ W).ι ≫ g) t := by
  intro f
  have he : f ⁻¹ᵁ W = pullback.fst g t ⁻¹ᵁ (g ⁻¹ᵁ W) := by
    ext x
    change s (pullback.snd g t x) ∈ W ↔ g (pullback.fst g t x) ∈ W
    rw [h, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.condition]
  rw [he]
  exact ⟨_, (isPullback_morphismRestrict (pullback.fst g t) (g ⁻¹ᵁ W)).paste_vert
    (IsPullback.of_hasPullback g t)⟩

end HodgeAtoms.Stack
