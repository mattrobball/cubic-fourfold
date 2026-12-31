module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
import StacksFrontier.AlgebraicGeometry.FiniteMorphismProjective.Projective
import StacksFrontier.AlgebraicGeometry.Morphisms.Projective.ProjectiveSchemes
import StacksFrontier.AlgebraicGeometry.HProjective.AmpleBase

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

universe u

/-- A finite morphism followed by a projective morphism to an affine base is projective. -/
@[blueprint "finite_comp_projective_affine_base"]
theorem isProjective_finite_comp {R : CommRingCat.{u}} {T P : Scheme.{u}} (m : T ⟶ P) [IsFinite m]
    (s : P ⟶ Spec R) [AlgebraicGeometry.IsProjective s] :
    AlgebraicGeometry.IsProjective (m ≫ s) := by
  have hS : Stacks.AlgebraicGeometry.HasAmpleInvertibleSheaf (Spec R) :=
    (Stacks.AlgebraicGeometry.hasAmpleInvertibleSheaf_iff (Spec R)).2
      (Stacks.HProjective.exists_isAmple_of_isAffine (Spec R))
  obtain ⟨P₁⟩ := (inferInstance : AlgebraicGeometry.IsProjective s).nonempty_presentation
  have hs : Stacks.AlgebraicGeometry.IsProjectiveMorphism s :=
    ⟨P₁.ambientDimension, P₁.immersion, P₁.isClosedImmersion, P₁.immersion_toBase⟩
  have hms : Stacks.AlgebraicGeometry.IsProjective (m ≫ s) :=
    Stacks.AlgebraicGeometry.isProjective_comp_of_hasAmpleInvertibleSheaf m s hS
      ((Stacks.AlgebraicGeometry.isProjective_iff_isProjectiveMorphism_of_hasAmpleInvertibleSheaf
        s hS).2 hs)
      (Stacks.FiniteMorphismProjective.isProjective_of_isFinite m)
  obtain ⟨n, i, hi, hcomp⟩ :=
    (Stacks.AlgebraicGeometry.isProjective_iff_isProjectiveMorphism_of_hasAmpleInvertibleSheaf
      (m ≫ s) hS).1 hms
  exact ⟨⟨{ ambientDimension := n, immersion := i, isClosedImmersion := hi,
            immersion_toBase := hcomp }⟩⟩

end HodgeAtoms
