module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.PullbackCarrier

public section

open CategoryTheory Limits AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Over the interior of a smooth closed subscheme, reducedness identifies it
with the whole ambient scheme. -/
theorem smoothLocus_of_interior_closedImmersion {Z X S : Scheme.{u}} [IsReduced X]
    (f : X ⟶ S) [LocallyOfFinitePresentation f] (i : Z ⟶ X) [IsClosedImmersion i]
    [Smooth (i ≫ f)] : interior (Set.range i) ⊆ f.smoothLocus := by
  let V : X.Opens := ⟨interior (Set.range i), isOpen_interior⟩
  have : Surjective (pullback.snd i V.ι) := by
    refine ⟨fun x => ?_⟩
    change x ∈ Set.range (pullback.snd i V.ι)
    rw [Scheme.Pullback.range_snd, Set.mem_preimage]
    change x.val ∈ Set.range i
    exact interior_subset x.property
  have : IsIso (pullback.snd i V.ι) :=
    isIso_of_isClosedImmersion_of_surjective (pullback.snd i V.ι)
  have : Smooth (pullback.snd i V.ι ≫ V.ι ≫ f) := by
    rw [← Category.assoc, ← pullback.condition, Category.assoc]
    infer_instance
  have : Smooth (V.ι ≫ f) := by
    rw [← IsIso.inv_hom_id_assoc (pullback.snd i V.ι) (V.ι ≫ f)]
    infer_instance
  intro x hx
  change (⟨x, hx⟩ : V) ∈ V.ι ⁻¹ᵁ f.smoothLocus
  rw [Scheme.Hom.preimage_smoothLocus_eq, Scheme.Hom.smoothLocus_eq_top]
  exact Set.mem_univ _

end HodgeAtoms.Stack
