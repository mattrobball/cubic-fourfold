module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.ComplexPoint.ProjectiveConnected
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.projective_space_analytic_point_homeomorph
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.singular_cohomology_ulift_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.singular_cohomology_homeomorph_equiv
import TauCeti.AlgebraicTopology.Cellular.ComplexProjective.Cohomology
public import TauCeti.AlgebraicTopology.Cohomology.Basic

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- Each even complex singular cohomology group of complex projective n-space is one-dimensional. -/
@[blueprint "projective_space_even_cohomology_one_dimensional"]
theorem projectiveSpaceEvenCohomologyOneDimensional
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (hY : Nonempty (Y.scheme ≅ ProjectiveSpace (Fin (n + 1)) (Spec (CommRingCat.of ℂ)))) :
    let T := TopCat.of Y.analyticPoint
    let HC : ℕ → Type := fun k =>
      (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
        (ModuleCat.of ℂ (ULift.{0} ℂ)) k).obj (Opposite.op T)
    ∀ p : ℕ, p ≤ n → FiniteDimensional ℂ (HC (2 * p)) ∧
      Module.finrank ℂ (HC (2 * p)) = 1 := by
  intro T HC p hp
  have hp2 : 2 * p ≤ 2 * n := by omega
  have heven : Even (2 * p) := ⟨p, two_mul p⟩
  obtain ⟨e⟩ := projectiveSpaceAnalyticPointHomeomorph Y n hY
  have he : T ≅ TopCat.of (TauCeti.ComplexProjectiveSpace n) := TopCat.isoOfHomeo e
  have hfin := TauCeti.ComplexProjectiveSpace.finrank_singularCohomology (n := n) ℂ (2 * p)
  have hfin1 : Module.finrank ℂ
      ↥((TopCat.of (TauCeti.ComplexProjectiveSpace n)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * p)) = 1 := by
    rw [hfin]
    split_ifs with h
    · rfl
    · exact absurd ⟨heven, hp2⟩ h
  have hCP := Module.finite_of_finrank_eq_succ (n := 0) (by simpa using hfin1)
  have htotal := (singularCohomologyULiftEquiv ℂ T (2 * p)).trans
    (singularCohomologyHomeomorphEquiv he (2 * p))
  constructor
  · exact @LinearEquiv.finiteDimensional _ _ _ _ _ _ _ _ htotal.symm hCP
  · exact htotal.finrank_eq.trans hfin1

end HodgeAtoms
