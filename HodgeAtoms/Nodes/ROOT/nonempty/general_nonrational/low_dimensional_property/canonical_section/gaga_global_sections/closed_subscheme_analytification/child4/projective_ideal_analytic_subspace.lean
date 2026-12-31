module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.gaga_global_sections.ideal_analytification
public import Hironaka.AnalyticSpace.Manifold.Defs
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- The Hironaka closed subspace of complex projective space cut out by the analytified ideal.
This name is transparent so that its locally ringed space and closed immersion have the
types of the corresponding Hironaka constructions. -/
@[blueprint "projective_ideal_analytic_subspace"]
noncomputable abbrev projectiveIdealAnalyticSubspace (N : ℕ)
    (J : (ProjectiveSpace (Fin (N + 1)) (Spec (CommRingCat.of ℂ))).IdealSheafData)
    (hJ : SheafOfModules.IsCoherent J.toModules) : AnalyticSpace ℂ :=
  let S₀ := Spec (CommRingCat.of ℂ)
  let Y : Over S₀ := Over.mk (ProjectiveSpace.toBase (Fin (N + 1)) S₀)
  letI : SmoothOfRelativeDimension N Y.hom := by
    simpa [Y, S₀] using projective_space_smooth_relative_dimension N
  letI : SecondCountableTopology (ComplexPoint Y) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin N → ℂ) (ComplexPoint Y)
  let M : AnalyticManifold ℂ (Fin N → ℂ) := ⟨ComplexPoint Y⟩
  let ambient : AnalyticSpace ℂ := AnalyticSpace.toSpace (ContinuousLinearEquiv.refl ℂ (Fin N → ℂ)) M
  let J_an : Manifold.IdealSheaf (Manifold.structureSheaf ℂ (Fin N → ℂ) (ComplexPoint Y)) :=
    HodgeAtoms.«ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.gaga_global_sections.ideal_analytification»
      N J hJ
  AnalyticSpace.closedSubspace ambient J_an

end HodgeAtoms

end
