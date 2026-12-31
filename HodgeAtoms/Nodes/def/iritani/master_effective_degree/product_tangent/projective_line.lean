module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.tangent_determinant
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Basic
import HodgeAtoms.Nodes.«def».iritani.master_effective_degree.product_tangent.curve_class
import TauCeti.AlgebraicGeometry.Modules.Differentials.ProjectiveLine

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective

namespace HodgeAtoms

/-- The tangent determinant of the projective line has degree two. -/
theorem projectiveLine_tangentDeterminant_eulerDegree
    [SmoothOfRelativeDimension 1
      (TauCeti.AlgebraicGeometry.projectiveLine ℂ ↘ Spec (CommRingCat.of ℂ))] :
    TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ
      (tangentDeterminant (R := ℂ) (X := TauCeti.AlgebraicGeometry.projectiveLine ℂ) 1) = 2 := by
  rw [← TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mk,
    tangentDeterminant_one_lineBundleClass ℂ (TauCeti.AlgebraicGeometry.projectiveLine ℂ)
      ⟨Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ (Fin 2 → ℂ)) (-2),
        inferInstance⟩
      (TauCeti.AlgebraicGeometry.projectiveLine.relativeDifferentialsIsoTwistingSheaf ℂ),
    TauCeti.AlgebraicGeometry.projectiveLine.lineBundleClass_twistingSheaf_eq_zpow ℂ (-2),
    zpow_neg, inv_inv,
    ← TauCeti.AlgebraicGeometry.projectiveLine.lineBundleClass_twistingSheaf_eq_zpow ℂ 2,
    TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mk]
  exact TauCeti.AlgebraicGeometry.projectiveLine.eulerDegree_twistingSheaf ℂ 2

end HodgeAtoms
