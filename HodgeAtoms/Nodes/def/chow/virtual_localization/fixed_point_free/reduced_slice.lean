module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Scheme.Reduction
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
import Mathlib.AlgebraicGeometry.PullbackCarrier

public section

open CategoryTheory Limits AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Passing to the reduction of the source preserves finiteness and surjectivity of the slice
morphism over an open of the target. -/
@[blueprint "HodgeAtoms.Stack.finite_surjective_slice_reduction"]
theorem finite_surjective_slice_reduction {Z R X : Scheme.{u}} (g : Z ⟶ X)
    (t s : R ⟶ X) (W : X.Opens)
    [IsFinite ((pullback.snd g t ≫ s) ∣_ W)] [Surjective ((pullback.snd g t ≫ s) ∣_ W)] :
    let i := Stacks.AlgebraicGeometry.Scheme.reductionι Z
    IsFinite ((pullback.snd (i ≫ g) t ≫ s) ∣_ W) ∧
    Surjective ((pullback.snd (i ≫ g) t ≫ s) ∣_ W) := by
  intro i
  have : Surjective i := ⟨Stacks.AlgebraicGeometry.Scheme.surjective_reductionι Z⟩
  have : IsClosedImmersion i :=
    Stacks.AlgebraicGeometry.Scheme.isClosedImmersion_reductionι Z
  let e := pullbackRightPullbackFstIso g t i
  let u := e.inv ≫ pullback.snd i (pullback.fst g t)
  let v := pullback.snd g t ≫ s
  have eq : pullback.snd (i ≫ g) t ≫ s = u ≫ v := by
    dsimp only [u, v, e]
    rw [Category.assoc, pullbackRightPullbackFstIso_inv_snd_snd_assoc]
  rw [eq, morphismRestrict_comp u v W]
  have hfinV : IsFinite (v ∣_ W) := by
    dsimp only [v]
    infer_instance
  have hsurjV : Surjective (v ∣_ W) := by
    dsimp only [v]
    infer_instance
  have fi : IsFinite u := by
    dsimp only [u]
    infer_instance
  have su : Surjective u := by
    dsimp only [u]
    infer_instance
  have fi' : IsFinite (u ∣_ v ⁻¹ᵁ W) :=
    MorphismProperty.of_isPullback (isPullback_morphismRestrict u (v ⁻¹ᵁ W)).flip fi
  have su' : Surjective (u ∣_ v ⁻¹ᵁ W) :=
    MorphismProperty.of_isPullback (isPullback_morphismRestrict u (v ⁻¹ᵁ W)).flip su
  have : MorphismProperty.IsStableUnderComposition @Surjective.{u} :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  refine ⟨MorphismProperty.comp_mem (@IsFinite) _ _ fi' hfinV,
    MorphismProperty.comp_mem (@Surjective) _ _ su' hsurjV⟩

end HodgeAtoms.Stack
