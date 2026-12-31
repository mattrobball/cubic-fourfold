module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
import TauCeti.AlgebraicGeometry.Modules.Sections

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite

universe u

namespace HodgeAtoms

/-- A nonzero global section of a sheaf of modules on a scheme, viewed as an element of
`Γ(M, ⊤)`, yields a nonzero sheaf section (an element of `M.sections`) whose value at the
top open is nonzero. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.global_section_to_sheaf_section"]
theorem global_section_to_sheaf_section {X : Scheme.{u}} (M : X.Modules)
    (h : ∃ s : Γ(M, ⊤), s ≠ 0) :
    ∃ s' : M.sections, s'.val (op ⊤) ≠ 0 := by
  rcases h with ⟨s, hs⟩
  let e := AlgebraicGeometry.Scheme.Modules.sectionsEquivTop M
  refine ⟨e.symm s, ?_⟩
  have he : (AlgebraicGeometry.Scheme.Modules.sectionsEquivTop M)
      ((AlgebraicGeometry.Scheme.Modules.sectionsEquivTop M).symm s) ≠ 0 := by
    simpa using hs
  rw [AlgebraicGeometry.Scheme.Modules.sectionsEquivTop_apply] at he
  exact he

end HodgeAtoms

end
