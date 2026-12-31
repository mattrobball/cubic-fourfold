module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Cellular.ComplexProjective.Cohomology

@[expose] public section

namespace HodgeAtoms

/-- The rational singular cohomology in degree four of standard topological `ℂP⁴` is
spanned by a single class. -/
@[blueprint "complex_projective_space_rational_h4_span"]
theorem complexProjectiveSpaceRationalH4Span :
    ∃ v : ↥((TopCat.of (TauCeti.ComplexProjectiveSpace 4)).singularCohomology
        (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 4),
      ∀ y : ↥((TopCat.of (TauCeti.ComplexProjectiveSpace 4)).singularCohomology
        (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 4),
        ∃ a : ℚ, a • v = y := by
  let e := TauCeti.ComplexProjectiveSpace.singularCohomologyEquivSelf
    (n := 4) (k := ℚ) (M := ModuleCat.of ℚ ℚ) (i := 2) (by norm_num)
  refine ⟨e.symm 1, ?_⟩
  intro y
  refine ⟨e y, ?_⟩
  apply e.injective
  calc
    e ((e y) • e.symm 1) = (e y) • e (e.symm 1) := map_smul e _ _
    _ = e y := by simp

end HodgeAtoms
