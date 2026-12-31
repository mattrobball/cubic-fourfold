module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_master_component
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_master_component

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

namespace HodgeAtoms

/-- The scheme in each named master fixed component. -/
theorem seidelMasterComponent_scheme {X : Over (Spec (CommRingCat.of ℂ))} {I : X.left.IdealSheafData}
    (g : degenerationGeometry X I ⟨TauCeti.SplitTorus.groupScheme ℂ (Fin 1),
      projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) (F : MasterFixedComponent) :
    (seidelMasterComponent g F).1 = match F with
      | .X => X
      | .Z => Over.mk (I.subschemeι ≫ X.hom)
      | .Xt => Over.mk (I.blowUpπ ≫ X.hom)
      | .whole => masterBlowup X I := by
  cases F <;> rfl

/-- Both the source and inclusion of a named master component. -/
theorem seidelMasterComponent_eq {X : Over (Spec (CommRingCat.of ℂ))} {I : X.left.IdealSheafData}
    (g : degenerationGeometry X I
      ⟨TauCeti.SplitTorus.groupScheme ℂ (Fin 1),
        projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (F : MasterFixedComponent) : seidelMasterComponent g F =
  match F with
  | .X => ⟨X, g.infinityComponent⟩
  | .Z => ⟨Over.mk (I.subschemeι ≫ X.hom), g.centerComponent⟩
  | .Xt => ⟨Over.mk (I.blowUpπ ≫ X.hom), g.special⟩
  | .whole => ⟨masterBlowup X I, 𝟙 _⟩ := by
  cases F <;> rfl

end HodgeAtoms
