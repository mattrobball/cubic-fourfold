module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.zero_exterior_eval_natural
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_surjective_det_iso_of_iso
public section
open CategoryTheory
open scoped TensorProduct
universe u
namespace HodgeAtoms
theorem affineDetIso_zero_eval {A : Type u} [CommRing A]
    {P Q : CochainComplex (ModuleCat.{u} A) ℤ}
    (hP : HasTwoTermProjectiveRanks P 1 0) (hQ : HasTwoTermProjectiveRanks Q 1 0) (e : P ≅ Q)
    (hs₀ : Function.Surjective (e.hom.f 0).hom) (hs₁ : Function.Surjective (e.hom.f (-1)).hom) :
    (zeroExteriorEval (Q.X 0) (Q.X (-1))).comp
        (affineSurjectiveTwoTermDetIso hP hQ e.hom hs₀ hs₁).toLinearMap =
      ((HomologicalComplex.Hom.isoApp e 0).toLinearEquiv.exteriorPower 1).toLinearMap.comp
        (zeroExteriorEval (P.X 0) (P.X (-1))) := by
  rw [affineSurjectiveTwoTermDetIso_of_iso]
  exact zeroExteriorEval_natural (HomologicalComplex.Hom.isoApp e 0).toLinearEquiv
    (HomologicalComplex.Hom.isoApp e (-1)).toLinearEquiv
end HodgeAtoms
