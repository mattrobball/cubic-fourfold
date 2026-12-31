module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.affine_det_iso_zero_eval
public import Mathlib.Algebra.Ring.Defs
public section
open CategoryTheory
open scoped TensorProduct
universe u
namespace HodgeAtoms
theorem affineDetIso_zero_eval_conjugate {L : Type u} [CommRing L] {P Q : CochainComplex (ModuleCat.{u} L) ℤ}
    (hP : HasTwoTermProjectiveRanks P 1 0) (hQ : HasTwoTermProjectiveRanks Q 1 0)
    (e : P ≅ Q) (he0 : Function.Surjective (e.hom.f 0).hom)
    (he1 : Function.Surjective (e.hom.f (-1)).hom)
    {V W : ModuleCat.{u} L} (p : V ≅ P.X 0) (q : W ≅ Q.X 0)
    (v0 : V ≃ₗ[L] W)
    (hpos : p.hom ≫ (HomologicalComplex.Hom.isoApp e 0).hom = v0.toModuleIso.hom ≫ q.hom) :
    let epP := p.toLinearEquiv.exteriorPower 1
    let epQ := q.toLinearEquiv.exteriorPower 1
    let v := v0.exteriorPower 1
    let det := affineSurjectiveTwoTermDetIso hP hQ e.hom he0 he1
    v.toLinearMap.comp (epP.symm.toLinearMap.comp (zeroExteriorEval (P.X 0) (P.X (-1)))) =
      (epQ.symm.toLinearMap.comp (zeroExteriorEval (Q.X 0) (Q.X (-1)))).comp det.toLinearMap := by
  intro epP epQ v det
  let e0 := (HomologicalComplex.Hom.isoApp e 0).toLinearEquiv
  have heq : p.toLinearEquiv ≪≫ₗ e0 = v0 ≪≫ₗ q.toLinearEquiv := by
    apply LinearEquiv.ext
    intro x
    exact congrArg (fun k => k x) hpos
  have heq1 := congrArg (fun k => k.exteriorPower 1) heq
  rw [LinearEquiv.exteriorPower_trans, LinearEquiv.exteriorPower_trans] at heq1
  have hconj : epQ.symm.toLinearMap.comp (e0.exteriorPower 1).toLinearMap =
      v.toLinearMap.comp epP.symm.toLinearMap := by
    apply LinearMap.ext
    intro x
    apply epQ.injective
    have hx := congrArg (fun k => k (epP.symm x)) heq1
    change (e0.exteriorPower 1) (epP (epP.symm x)) = epQ (v (epP.symm x)) at hx
    simpa only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap] using hx
  have hzero := affineDetIso_zero_eval hP hQ e he0 he1
  symm
  rw [LinearMap.comp_assoc, hzero, ← LinearMap.comp_assoc, hconj, LinearMap.comp_assoc]
end HodgeAtoms
