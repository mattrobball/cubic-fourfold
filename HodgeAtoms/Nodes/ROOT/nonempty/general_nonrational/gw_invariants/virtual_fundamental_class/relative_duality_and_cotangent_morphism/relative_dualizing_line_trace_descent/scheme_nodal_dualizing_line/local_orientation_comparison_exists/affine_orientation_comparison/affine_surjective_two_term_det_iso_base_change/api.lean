module
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_surjective_two_term_det_iso_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_surjective_two_term_det_iso_base_change
public import TauCeti.LinearAlgebra.Dual.BaseChange
public import Mathlib.LinearAlgebra.ExteriorPower.BaseChange
public section
open CategoryTheory Module TensorProduct
universe u
namespace HodgeAtoms

/-- Unfolding equation for `affineTwoTermDetSpaceBaseChange`: distribute the
scalar extension over the tensor product, then base-change the top exterior power
in degree `0` and the dual of the exterior power in degree `-1`, each followed by
the inverse identification of `B ⊗ M` with the extended-scalars module. -/
theorem affineTwoTermDetSpaceBaseChange_eq
    {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    {K : CochainComplex (ModuleCat.{u} R) ℤ} {k₀ k₁ : ℕ}
    (hK : HasTwoTermProjectiveRanks K k₀ k₁)
    (hKB : HasTwoTermProjectiveRanks ((cochainComplexExtendScalars R B).obj K) k₀ k₁) :
    letI := hK.finite₁
    letI := hK.projective₁
    affineTwoTermDetSpaceBaseChange hK hKB =
      (AlgebraTensorModule.distribBaseChange R B
          (⋀[R]^k₀ ↑(K.X 0)) (Dual R ↑(⋀[R]^k₁ ↑(K.X (-1))))).trans
        (TensorProduct.congr
          ((exteriorPower.baseChangeEquiv R ↑(K.X 0) B k₀).trans
            ((ModuleCat.extendScalarsAlgebraMapIso (S := B) (K.X 0)).toLinearEquiv.symm.exteriorPower k₀))
          ((TauCeti.Module.Dual.baseChangeEvaluationEquiv (R := R) (A := B)
              (M := ↑(⋀[R]^k₁ ↑(K.X (-1))))).trans
            (Module.Dual.congr ((exteriorPower.baseChangeEquiv R ↑(K.X (-1)) B k₁).trans
              ((ModuleCat.extendScalarsAlgebraMapIso (S := B) (K.X (-1))).toLinearEquiv.symm.exteriorPower k₁))))) := by
  unfold affineTwoTermDetSpaceBaseChange
  rfl

end HodgeAtoms
