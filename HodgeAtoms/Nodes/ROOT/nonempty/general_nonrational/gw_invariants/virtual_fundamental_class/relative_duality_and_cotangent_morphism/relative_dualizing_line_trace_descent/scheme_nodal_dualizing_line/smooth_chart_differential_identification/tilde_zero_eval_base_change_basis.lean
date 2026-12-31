module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.zero_eval_base_change_basis
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.affine_tilde_base_change_map
public section
open CategoryTheory AlgebraicGeometry TensorProduct exteriorPower
open scoped AlgebraicGeometry MonoidalCategory TensorProduct
universe u
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem tilde_zero_eval_baseChange_basis {K L : Type u} [CommRing K] [CommRing L] [Algebra K L]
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
    let extIso : ModuleCat.of L (L ⊗[K] QK) ≅ QL := (exteriorPower.baseChangeEquiv K VK L 1).toModuleIso
    let ηD := (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso (CommRingCat.ofHom (algebraMap K L))).app DK ≪≫
      F.mapIso (ModuleCat.extendScalarsAlgebraMapIso (S := L) DK)
    let ηQ := (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso (CommRingCat.ofHom (algebraMap K L))).app QK ≪≫
      F.mapIso (ModuleCat.extendScalarsAlgebraMapIso (S := L) QK)
    let αT := ηD ≪≫ F.mapIso bcIso
    let qT := ηQ ≪≫ F.mapIso extIso
    let outP := (posP.toLinearEquiv.exteriorPower 1).symm.toLinearMap.comp (zeroExteriorEval X Y)
    let zmap : DK ⟶ QK := ModuleCat.ofHom (zeroExteriorEval VK ZK)
    G.map (FK.map zmap) ≫ qT.hom = αT.hom ≫ F.map (ModuleCat.ofHom outP) := by
  intro F FK G DK QK QL DP bc cP bcIso extIso ηD ηQ αT qT outP zmap
  have hlin := zero_eval_baseChange_basis (R := K) (B := L) VK ZK X Y posP.toLinearEquiv negP.toLinearEquiv
  have hmodule : ModuleCat.ofHom (zmap.hom.baseChange L) ≫ extIso.hom =
      bcIso.hom ≫ ModuleCat.ofHom outP := by
    apply ModuleCat.hom_ext
    exact hlin.symm
  have hbase' : G.map (FK.map zmap) ≫ ηQ.hom =
      ηD.hom ≫ F.map (ModuleCat.ofHom (zmap.hom.baseChange L)) := by
    exact tilde_base_change_naturality_iso (A := K) (B := L) DK QK zmap
  calc
    _ = (G.map (FK.map zmap) ≫ ηQ.hom) ≫ F.map extIso.hom := by
      simp only [qT, Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
    _ = (ηD.hom ≫ F.map (ModuleCat.ofHom (zmap.hom.baseChange L))) ≫ F.map extIso.hom := by rw [hbase']
    _ = _ := by
      simp only [αT, Iso.trans_hom, Functor.mapIso_hom, Category.assoc, ← F.map_comp, hmodule]

end HodgeAtoms
