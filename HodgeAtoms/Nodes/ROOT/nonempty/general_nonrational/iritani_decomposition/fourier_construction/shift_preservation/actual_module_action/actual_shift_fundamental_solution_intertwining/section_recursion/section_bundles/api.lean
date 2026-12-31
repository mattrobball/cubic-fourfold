module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.section_bundles
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.section_bundles

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped Classical

namespace HodgeAtoms

/-- A weight of the moving part of a constant section is one of the four listed weights. -/
theorem mem_seidelSectionWeightSet {k c₁ c₂ w : ℤ} :
    w ∈ seidelSectionWeightSet k c₁ c₂ ↔ w = c₂ ∨ w = -c₂ ∨ w = k * c₁ ∨ w = k * c₁ - c₂ := by
  simp [seidelSectionWeightSet]

/-- The bundle at a tangent weight of the projective line is the trivial line. -/
theorem seidelSectionBundle_tangent {F : Scheme.{0}} {W : Finset ℤ}
    (V : W → FiniteLocallyFreeSheaf F) (k c₁ c₂ : ℤ) (w : seidelSectionWeightSet k c₁ c₂)
    (h : w.val = c₂ ∨ w.val = -c₂) :
    seidelSectionBundle V k c₁ c₂ w = FiniteLocallyFreeSheaf.free F PUnit := by
  simp [seidelSectionBundle, h]

/-- The bundle at a normal weight is the normal summand of weight `k`. -/
theorem seidelSectionBundle_normal {F : Scheme.{0}} {W : Finset ℤ}
    (V : W → FiniteLocallyFreeSheaf F) (k c₁ c₂ : ℤ) (w : seidelSectionWeightSet k c₁ c₂)
    (h : ¬(w.val = c₂ ∨ w.val = -c₂)) (hk : k ∈ W) :
    seidelSectionBundle V k c₁ c₂ w = V ⟨k, hk⟩ := by
  simp [seidelSectionBundle, h, hk]

/-- The bundle at a normal weight is zero when `k` is not a normal weight. -/
theorem seidelSectionBundle_zero {F : Scheme.{0}} {W : Finset ℤ}
    (V : W → FiniteLocallyFreeSheaf F) (k c₁ c₂ : ℤ) (w : seidelSectionWeightSet k c₁ c₂)
    (h : ¬(w.val = c₂ ∨ w.val = -c₂)) (hk : k ∉ W) :
    seidelSectionBundle V k c₁ c₂ w = FiniteLocallyFreeSheaf.free F PEmpty := by
  simp [seidelSectionBundle, h, hk]

end HodgeAtoms
