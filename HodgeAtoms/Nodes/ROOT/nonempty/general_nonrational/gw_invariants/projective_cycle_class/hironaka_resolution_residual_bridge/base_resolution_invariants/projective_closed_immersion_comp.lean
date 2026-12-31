module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace

@[expose] public section

open CategoryTheory

namespace HodgeAtoms

@[blueprint "projective_closed_immersion_comp"]
theorem projective_closedImmersion_comp
    {X Y Z : AlgebraicGeometry.Scheme} (i : X ⟶ Y) (f : Y ⟶ Z)
    (hi : AlgebraicGeometry.IsClosedImmersion i)
    (hf : AlgebraicGeometry.IsProjective f) :
    AlgebraicGeometry.IsProjective (i ≫ f) := by
  obtain ⟨P⟩ := hf.nonempty_presentation
  exact ⟨⟨
    { ambientDimension := P.ambientDimension
      immersion := i ≫ P.immersion
      isClosedImmersion := by
        let _ := hi
        let _ := P.isClosedImmersion
        infer_instance
      immersion_toBase := by rw [Category.assoc, P.immersion_toBase] }
  ⟩⟩

end HodgeAtoms
