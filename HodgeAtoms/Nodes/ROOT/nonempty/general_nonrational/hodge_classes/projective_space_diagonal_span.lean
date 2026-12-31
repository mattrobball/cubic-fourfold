module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.ComplexifiedRationalHodgeClassSpace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.lifted_component
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.projective_space_even_cohomology_one_dimensional
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.projective_space_nonzero_rational_hodge_class
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import Other.AlgebraicGeometry.ComplexPoint.ProjectiveConnected
public import Other.AlgebraicGeometry.SmoothProjectiveVariety

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped ContDiff Manifold

namespace HodgeAtoms

/-- On complex projective n-space, the complexified rational diagonal classes contain
every homogeneous class in even degree `2 * p` with `p ≤ n`. -/
@[blueprint "projective_space_diagonal_rational_span"]
theorem projectiveSpaceDiagonalRationalSpan (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (hY : Nonempty (Y.scheme ≅ ProjectiveSpace (Fin (n + 1)) (Spec (CommRingCat.of ℂ)))) :
    let d := TopologicalSpace.dim Y.scheme
    letI : SmoothOfRelativeDimension d Y.structureMap :=
      inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.scheme) Y.structureMap)
    let T := TopCat.of Y.analyticPoint
    let HC : ℕ → Type := fun k =>
      (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
        (ModuleCat.of ℂ (ULift.{0} ℂ)) k).obj (Opposite.op T)
    let component : ∀ p q : ℕ, Submodule ℂ (HC (p + q)) :=
      letI : IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Y.analyticPoint :=
        IsManifold.restrictScalars ℝ
          (inferInstance : IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ Y.analyticPoint)
      hodgeComponentULift (E := Fin d → ℂ) Y.analyticPoint
    let diagonal : ∀ p : ℕ, Submodule ℂ (HC (2 * p)) := fun p => (two_mul p).symm ▸ component p p
    let A : Submodule ℂ (DirectSum ℕ HC) :=
      complexifiedRationalHodgeClassSpace Y.analyticPoint diagonal
    ∀ p : ℕ, p ≤ n → ∀ y : HC (2 * p), DirectSum.lof ℂ ℕ HC (2 * p) y ∈ A := by
  intro d T HC component diagonal A
  have hdim := projectiveSpaceEvenCohomologyOneDimensional Y n hY
  have hnonzero := projectiveSpaceNonzeroRationalHodgeClass Y n hY
  intro p hp y
  obtain ⟨hfinite, hdim⟩ := hdim p hp
  obtain ⟨z, hz, hzA⟩ := hnonzero p hp
  have hspan : Submodule.span ℂ ({z} : Set (HC (2 * p))) = ⊤ :=
    (TauCeti.span_singleton_eq_top_iff_ne_zero_of_finrank_eq_one hdim z).2 hz
  have hz' : z ∈ Submodule.comap (DirectSum.lof ℂ ℕ HC (2 * p)) A := hzA
  have hspan_le : Submodule.span ℂ ({z} : Set (HC (2 * p))) ≤
      Submodule.comap (DirectSum.lof ℂ ℕ HC (2 * p)) A :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hz')
  have hyA : y ∈ Submodule.comap (DirectSum.lof ℂ ℕ HC (2 * p)) A := by
    rw [hspan] at hspan_le
    exact hspan_le (Submodule.mem_top)
  exact hyA

end HodgeAtoms
