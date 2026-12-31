module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace HodgeAtoms

/-- For a morphism `G : A ⟶ X` and a closed immersion `j : Y ⟶ X`, the pullback gives a closed
immersion `ι` into `A` and a map `u` to `Y` with `ι ≫ G = u ≫ j`, and every pair of maps
`a : W ⟶ A`, `g : W ⟶ Y` from a scheme `W` with `g ≫ j = a ≫ G` lifts through it. -/
@[blueprint "binary_form_closed_target_pullback"]
theorem binaryFormClosedTargetPullback {A Y X : Scheme.{u}}
    (G : A ⟶ X) (j : Y ⟶ X) [IsClosedImmersion j] :
    ∃ (Z : Scheme.{u}) (ι : Z ⟶ A) (u : Z ⟶ Y),
      IsClosedImmersion ι ∧ ι ≫ G = u ≫ j ∧
      ∀ {W : Scheme.{u}} (a : W ⟶ A) (g : W ⟶ Y),
        g ≫ j = a ≫ G →
          ∃ z : W ⟶ Z, z ≫ ι = a ∧ z ≫ u = g := by
  refine ⟨pullback G j, pullback.fst G j, pullback.snd G j, inferInstance,
    pullback.condition, ?_⟩
  intro W a g hgj
  refine ⟨pullback.lift a g hgj.symm, ?_, ?_⟩
  · exact pullback.lift_fst _ _ _
  · exact pullback.lift_snd _ _ _

end HodgeAtoms
