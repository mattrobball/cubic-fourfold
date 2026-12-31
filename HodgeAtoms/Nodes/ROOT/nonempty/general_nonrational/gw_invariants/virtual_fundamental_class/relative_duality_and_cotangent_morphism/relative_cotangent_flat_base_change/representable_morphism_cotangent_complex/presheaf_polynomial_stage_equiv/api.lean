module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.presheaf_polynomial_stage_equiv
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.presheaf_polynomial_stage_equiv

public noncomputable section
open CategoryTheory Opposite
namespace HodgeAtoms.Stack.PresheafPolynomial
universe u v w

variable {C : Type v} [Category.{w} C] {A B : Cᵒᵖ ⥤ CommRingCat.{u}}
  (φ : A ⟶ B) (V : Cᵒᵖ)

/-- In the first polynomial stage, evaluation fixes the names of variables. -/
theorem stageEquiv_one_X (x : B.obj V) :
    stageEquiv φ V 1 (MvPolynomial.X x) = MvPolynomial.X x := by
  show (MvPolynomial.renameEquiv (A.obj V)
    (stageEquiv φ V 0).toEquiv).toRingEquiv (MvPolynomial.X x) = _
  simp only [AlgEquiv.coe_toRingEquiv, MvPolynomial.renameEquiv_apply]
  exact MvPolynomial.rename_X _ _

/-- At higher stages, evaluation renames a variable by the previous stage equivalence. -/
theorem stageEquiv_succ_X (n : ℕ)
    (x : (((resolution A).obj (Under.mk φ)).left.obj (op (SimplexCategory.mk n))).right.obj V) :
    stageEquiv φ V (n + 2) (MvPolynomial.X x) =
      MvPolynomial.X (stageEquiv φ V (n + 1) x) := by
  show (MvPolynomial.renameEquiv (A.obj V)
    (stageEquiv φ V (n + 1)).toEquiv).toRingEquiv (MvPolynomial.X x) = _
  simp only [AlgEquiv.coe_toRingEquiv, MvPolynomial.renameEquiv_apply]
  exact MvPolynomial.rename_X _ _

end HodgeAtoms.Stack.PresheafPolynomial
