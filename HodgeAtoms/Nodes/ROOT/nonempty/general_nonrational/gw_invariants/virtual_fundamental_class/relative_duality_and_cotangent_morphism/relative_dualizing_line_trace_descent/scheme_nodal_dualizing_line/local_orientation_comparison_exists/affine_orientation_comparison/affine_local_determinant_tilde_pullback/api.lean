module
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_local_determinant_tilde_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_local_determinant_tilde_pullback
public section
open CategoryTheory
open scoped TensorProduct
universe u
namespace HodgeAtoms

/-- The identification `B ⊗[A] A ≅ B` sends `b ⊗ a` to `b * algebraMap A B a`. -/
theorem lidEquivBC_hom_tmul {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    (b : B) (a : A) :
    (lidEquivBC (A := A) (B := B)).hom (b ⊗ₜ[A] a) = b * algebraMap A B a := by
  change TensorProduct.AlgebraTensorModule.rid A B B (b ⊗ₜ[A] a) = _
  rw [TensorProduct.AlgebraTensorModule.rid_tmul, Algebra.smul_def, mul_comm]

end HodgeAtoms
