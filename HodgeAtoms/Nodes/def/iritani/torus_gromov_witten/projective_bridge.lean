module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry

namespace HodgeAtoms

/-- The explicit projective-presentation predicate agrees with the Stacks H-projective
predicate. -/
theorem isProjective_iff_isProjectiveMorphism {X S : Scheme.{0}} (f : X ⟶ S) :
    AlgebraicGeometry.IsProjective f ↔ Stacks.AlgebraicGeometry.IsProjectiveMorphism f := by
  constructor
  · rintro ⟨⟨P⟩⟩
    exact ⟨P.ambientDimension, P.immersion, P.isClosedImmersion, P.immersion_toBase⟩
  · rintro ⟨n, i, hi, hif⟩
    refine ⟨⟨?_⟩⟩
    exact { ambientDimension := n, immersion := i, isClosedImmersion := hi, immersion_toBase := hif }

/-- Composition of explicitly projective morphisms. -/
theorem isProjective_comp {X Y S : Scheme.{0}} {f : X ⟶ Y} {g : Y ⟶ S}
    (hf : AlgebraicGeometry.IsProjective f) (hg : AlgebraicGeometry.IsProjective g) :
    AlgebraicGeometry.IsProjective (f ≫ g) := by
  rw [isProjective_iff_isProjectiveMorphism] at hf hg ⊢
  exact Stacks.AlgebraicGeometry.IsProjectiveMorphism.comp hf hg

end HodgeAtoms
