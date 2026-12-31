module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.universal_incidence_family.charts
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.universal_incidence_family.charts

public section

open AlgebraicGeometry CategoryTheory Limits MvPolynomial TensorProduct
open scoped TensorProduct

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

theorem chartProj_eq (a : ℕ) (s : Fin (a + 1)) :
    chartProj a s =
      Spec.map (CommRingCat.ofHom
          (Proj.dehom ℂ s (MvPolynomial.X s) rfl).symm.toRingHom) ≫
        Proj.awayι (projGrading a) (MvPolynomial.X s) (Proj.X_mem_one ℂ s) one_pos := by
  unfold chartProj
  rfl

theorem chartProjO1_eq_chartProj (a : ℕ) (s : Fin (a + 1)) :
    chartProjO1 a s = chartProj a s := by
  unfold chartProjO1
  rfl

end HodgeAtoms
