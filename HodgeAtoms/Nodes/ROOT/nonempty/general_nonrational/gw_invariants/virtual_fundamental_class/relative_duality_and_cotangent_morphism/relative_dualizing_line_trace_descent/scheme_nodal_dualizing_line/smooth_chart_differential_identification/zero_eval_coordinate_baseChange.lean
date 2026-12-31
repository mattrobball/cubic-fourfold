module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.zero_exterior_eval_natural
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_local_determinant_tilde_pullback
public import Mathlib.Algebra.Category.ModuleCat.ExteriorPower
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.tilde_zero_eval_base_change_basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.exterior_one_equiv_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.affine_tilde_base_change_map

public section

open CategoryTheory AlgebraicGeometry TensorProduct exteriorPower
open scoped AlgebraicGeometry TensorProduct

universe u

namespace HodgeAtoms

/-- The zero-conormal contraction in degree one commutes with scalar
extension and change of basis in ordinary differential coordinates. -/
theorem zero_eval_coordinate_baseChange {K L : Type u} [CommRing K] [CommRing L] [Algebra K L]
    (VK ZK : ModuleCat.{u} K) (X Y : ModuleCat.{u} L)
    [Module.Finite K (⋀[K]^0 ZK)] [Module.Projective K (⋀[K]^0 ZK)]
    (posP : ModuleCat.of L (L ⊗[K] VK) ≅ X) (negP : ModuleCat.of L (L ⊗[K] ZK) ≅ Y) :
    let F := tilde.functor (CommRingCat.of L)
    let FK := tilde.functor (CommRingCat.of K)
    let G := Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))
    let DK : ModuleCat K := ModuleCat.of K ((⋀[K]^1 VK) ⊗[K] Module.Dual K (⋀[K]^0 ZK))
    let QK : ModuleCat K := ModuleCat.of K (⋀[K]^1 VK)
    let QL : ModuleCat L := ModuleCat.of L (⋀[L]^1 (L ⊗[K] VK))
    let DP : ModuleCat L := ModuleCat.of L ((⋀[L]^1 X) ⊗[L] Module.Dual L (⋀[L]^0 Y))
    let bc := (AlgebraTensorModule.distribBaseChange K L (⋀[K]^1 VK) (Module.Dual K (⋀[K]^0 ZK))).trans
      (TensorProduct.congr (exteriorPower.baseChangeEquiv K VK L 1)
        (Stacks.TwoTermComplex.homBaseChangeEquiv L (⋀[K]^0 ZK) K ≪≫ₗ
          LinearEquiv.arrowCongr (LinearEquiv.refl L (L ⊗[K] (⋀[K]^0 ZK)))
            ((lidEquivBC (A := K) (B := L)).toLinearEquiv) ≪≫ₗ
          LinearEquiv.arrowCongr (exteriorPower.baseChangeEquiv K ZK L 0) (LinearEquiv.refl L L)))
    let cP := TensorProduct.congr (posP.toLinearEquiv.exteriorPower 1)
      ((negP.toLinearEquiv.exteriorPower 0).symm.dualMap)
    let bcIso : ModuleCat.of L (L ⊗[K] DK) ≅ DP := (bc.trans cP).toModuleIso
    let ηD := (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso (CommRingCat.ofHom (algebraMap K L))).app DK ≪≫
      F.mapIso (ModuleCat.extendScalarsAlgebraMapIso (S := L) DK)
    let αT := ηD ≪≫ F.mapIso bcIso
    let outP := (posP.toLinearEquiv.exteriorPower 1).symm.toLinearMap.comp (zeroExteriorEval X Y)
    let zmap : DK ⟶ QK := ModuleCat.ofHom (zeroExteriorEval VK ZK)
    let VL := ModuleCat.of L (L ⊗[K] VK)
    let ηV := (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
        (CommRingCat.ofHom (algebraMap K L))).app VK ≪≫
      F.mapIso (ModuleCat.extendScalarsAlgebraMapIso (S := L) VK)
    let iK : QK ⟶ VK := (ModuleCat.exteriorPower.iso₁ VK).hom
    let iL : QL ⟶ VL := (ModuleCat.exteriorPower.iso₁ VL).hom
    G.map (FK.map zmap ≫ FK.map iK) ≫ ηV.hom =
      αT.hom ≫ F.map (ModuleCat.ofHom outP) ≫ F.map iL := by
  intro F FK G DK QK QL DP bc cP bcIso ηD αT outP zmap VL ηV iK iL
  let extIso : ModuleCat.of L (L ⊗[K] QK) ≅ QL := (exteriorPower.baseChangeEquiv K VK L 1).toModuleIso
  let ηQ := (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso (CommRingCat.ofHom (algebraMap K L))).app QK ≪≫
    F.mapIso (ModuleCat.extendScalarsAlgebraMapIso (S := L) QK)
  let qT := ηQ ≪≫ F.mapIso extIso
  have hv : extIso.hom ≫ iL =
      ModuleCat.ofHom (iK.hom.baseChange L) := by
    apply ModuleCat.hom_ext
    exact exteriorPower_oneEquiv_baseChange (B := L) VK
  have hη : G.map (FK.map iK) ≫ ηV.hom =
      qT.hom ≫ F.map iL := by
    refine (tilde_base_change_naturality_iso (B := L) QK VK iK).trans ?_
    change ηQ.hom ≫ F.map (ModuleCat.ofHom (iK.hom.baseChange L)) =
      (ηQ.hom ≫ F.map extIso.hom) ≫ F.map iL
    rw [← hv, F.map_comp, Category.assoc]
  have hz : G.map (FK.map zmap) ≫ qT.hom = αT.hom ≫ F.map (ModuleCat.ofHom outP) :=
    tilde_zero_eval_baseChange_basis VK ZK X Y posP negP
  rw [G.map_comp, Category.assoc, hη, ← Category.assoc, hz, Category.assoc]

end HodgeAtoms
