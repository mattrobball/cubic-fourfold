module

public import TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.Module
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections

public noncomputable section
open AlgebraicGeometry CategoryTheory Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped CartesianMonoidalCategory
namespace HodgeAtoms.Stack.CotangentLocal

set_option backward.isDefEq.respectTransparency false in
theorem chartScalarEvaluation {U : Scheme.{0}} (N : QuasicoherentSheaf U)
    {W V : Over U} (i : W ⟶ V)
    (x : V ⟶ ((relativeSpecSymmetricAlgebraAddGrp U).obj (op N)).X)
    (r : Γ(V.left, ⊤)) (m : ((Scheme.Modules.pullback W.hom).obj N.obj).val.obj (op ⊤))
    (a b : Γ(W.left, ⊤))
    (ha : a = (relativeSpecSymmetricAlgebraPullbackHomEquiv N W
      (i ≫ CartesianMonoidalCategory.lift ((AffineSpace.homAsOverEquiv V).symm (fun _ => r)) x ≫
        relativeSpecSymmetricAlgebraSMul N)).val.app (op ⊤) m)
    (hb : b = (relativeSpecSymmetricAlgebraPullbackHomEquiv N W
      (i ≫ x)).val.app (op ⊤) m) : a = i.left.appTop r * b := by
  rw [ha, hb]
  erw [← Category.assoc, CartesianMonoidalCategory.comp_lift,
    relativeSpecSymmetricAlgebraPullbackHomEquiv_lift_comp_smul,
    AffineSpace.homAsOverEquiv_comp, Equiv.apply_symm_apply]
  exact Scheme.Modules.globalSectionsSmul_app_top_apply _ _ _

end HodgeAtoms.Stack.CotangentLocal
