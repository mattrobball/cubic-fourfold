module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.lifted_component
public section

open CategoryTheory
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- Membership in the lifted Hodge component is equivalent to membership in its de Rham image after
transporting from lifted coefficient cohomology to ordinary coefficient cohomology. -/
theorem mem_hodgeComponentULift_iff
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [FiniteDimensional ℝ E] (Y : Type) [TopologicalSpace Y] [T2Space Y] [ChartedSpace E Y]
    [IsManifold 𝓘(ℂ, E) ω Y] [IsManifold 𝓘(ℝ, E) ∞ Y] [CompactSpace Y]
    (p q : ℕ)
    (x : (TopCat.of Y).singularCohomology (ModuleCat.of ℂ (ULift ℂ)) ℂ
      (ModuleCat.of ℂ (ULift ℂ)) (p + q)) :
    x ∈ hodgeComponentULift (E := E) Y p q ↔
      (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) (p + q)).mapIso
        (singularCochainULiftIso ℂ (TopCat.of Y)).1).hom.hom x) ∈
        (deRhamClass (E := E) Y).2 p q := by
  let eIso := ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ)
      (p + q)).mapIso (singularCochainULiftIso ℂ (TopCat.of Y)).1)
  let e : _ ≃ₗ[ℂ] _ := eIso.toLinearEquiv
  change x ∈ ((deRhamClass (E := E) Y).2 p q).map e.symm.toLinearMap ↔
    e x ∈ (deRhamClass (E := E) Y).2 p q
  constructor
  · rintro ⟨y, hy, hyx⟩
    have h : y = e x := by simpa using congrArg e hyx
    rw [← h]
    exact hy
  · intro hx
    refine ⟨e x, hx, ?_⟩
    simp

end HodgeAtoms
