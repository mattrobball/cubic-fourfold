module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_scaling
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_scaling

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack

theorem conormalScalePoint_apply {U : Scheme.{0}} (F : QuasicoherentSheaf U)
    (T : Over U) (s : Γ(T.left, ⊤))
    (x : T ⟶ (MorphismProperty.Over.forget _ _ U).obj
      ((relativeSpec U).obj (op ((symmetricAlgebra U).obj F)))) :
    conormalScalePoint F T s x =
      CartesianMonoidalCategory.lift ((AffineSpace.homAsOverEquiv (n := PUnit.{1}) T).symm (fun _ => s)) x ≫
        relativeSpecSymmetricAlgebraSMul F := by
  unfold conormalScalePoint
  rfl

end HodgeAtoms.Stack
