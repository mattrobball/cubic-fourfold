module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.affine_det_iso_zero_eval_conjugate
public import Mathlib.Algebra.Ring.Defs
public section
open CategoryTheory AlgebraicGeometry TensorProduct exteriorPower
open scoped TensorProduct
universe u v w
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem functor_affineDetIso_zero_eval_conjugate {L : Type u} [CommRing L]
    {D : Type v} [Category.{w} D] (F : ModuleCat.{u} L ⥤ D)
    {P Q : CochainComplex (ModuleCat.{u} L) ℤ}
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
    let outP := epP.symm.toLinearMap.comp (zeroExteriorEval (P.X 0) (P.X (-1)))
    let outQ := epQ.symm.toLinearMap.comp (zeroExteriorEval (Q.X 0) (Q.X (-1)))
    let PD : ModuleCat L := ModuleCat.of L ((⋀[L]^1 (P.X 0)) ⊗[L] Module.Dual L (⋀[L]^0 (P.X (-1))))
    let QD : ModuleCat L := ModuleCat.of L ((⋀[L]^1 (Q.X 0)) ⊗[L] Module.Dual L (⋀[L]^0 (Q.X (-1))))
    let PV : ModuleCat L := ModuleCat.of L (⋀[L]^1 V)
    let QV : ModuleCat L := ModuleCat.of L (⋀[L]^1 W)
    F.map (ModuleCat.ofHom outP : PD ⟶ PV) ≫ F.map v.toModuleIso.hom =
      F.map det.toModuleIso.hom ≫ F.map (ModuleCat.ofHom outQ : QD ⟶ QV) := by
  intro epP epQ v det outP outQ PD QD PV QV
  rw [← F.map_comp, ← F.map_comp]
  apply congrArg F.map
  apply ModuleCat.hom_ext
  exact affineDetIso_zero_eval_conjugate hP hQ e he0 he1 p q v0 hpos

end HodgeAtoms
