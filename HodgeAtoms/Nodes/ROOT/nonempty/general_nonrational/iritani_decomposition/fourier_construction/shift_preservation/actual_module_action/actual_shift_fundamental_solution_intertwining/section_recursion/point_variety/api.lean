module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.point_variety
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.point_variety

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- The underlying scheme of the point variety is the complex point scheme. -/
theorem pointVariety_scheme : pointVariety.scheme = Spec (CommRingCat.of ℂ) := by rfl

/-- The point variety has a unique complex point. -/
theorem pointVariety_complexPoint_subsingleton :
    Subsingleton (ComplexPoint pointVariety.over) := by
  constructor
  intro a b
  apply Over.OverMorphism.ext
  have ha := Over.w a
  have hb := Over.w b
  simp only [pointVariety, Over.mk_hom, Category.comp_id] at ha hb
  exact ha.trans hb.symm

/-- The structure morphism of the point variety is an isomorphism. -/
theorem pointVariety_isIso_structureMap : IsIso pointVariety.structureMap :=
  inferInstanceAs (IsIso (𝟙 (Spec (CommRingCat.of ℂ))))

end HodgeAtoms
