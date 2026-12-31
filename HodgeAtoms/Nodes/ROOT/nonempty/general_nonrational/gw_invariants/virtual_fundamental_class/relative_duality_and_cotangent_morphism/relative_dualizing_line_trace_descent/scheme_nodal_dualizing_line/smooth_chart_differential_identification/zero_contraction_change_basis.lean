module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.zero_exterior_eval_natural
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.CategoryTheory.Category.Basic
public section
open CategoryTheory TensorProduct exteriorPower
open scoped TensorProduct
universe u u' v'
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem zero_contraction_change_basis {K : Type u} [CommRing K]
    {D : Type u'} [CategoryTheory.Category.{v'} D] (F : ModuleCat.{u} K ⥤ D)
    (V Z X Y : ModuleCat.{u} K) (e0 : V ≅ X) (e1 : Z ≅ Y)
    {S T : D} (σ : S ⟶ T)
    (q : T ⟶ F.obj (ModuleCat.of K (⋀[K]^1 V))) :
    let c := TensorProduct.congr (e0.toLinearEquiv.exteriorPower 1)
      ((e1.toLinearEquiv.exteriorPower 0).symm.dualMap)
    let out := (e0.toLinearEquiv.exteriorPower 1).symm.toLinearMap.comp (zeroExteriorEval X Y)
    let D0 := ModuleCat.of K ((⋀[K]^1 V) ⊗[K] Module.Dual K (⋀[K]^0 Z))
    let D1 := ModuleCat.of K ((⋀[K]^1 X) ⊗[K] Module.Dual K (⋀[K]^0 Y))
    ∀ (β0 : S ≅ F.obj D0) (β1 : S ≅ F.obj D1),
      β1 = β0 ≪≫ F.mapIso c.toModuleIso →
      β1.inv ≫ σ ≫ q = F.map (ModuleCat.ofHom out) →
      β0.inv ≫ σ ≫ q = F.map (ModuleCat.ofHom (zeroExteriorEval V Z)) := by
  intro c out D0 D1 β0 β1 hβ ht
  have hc : out.comp c.toLinearMap = zeroExteriorEval V Z := by
    have hz := zeroExteriorEval_natural e0.toLinearEquiv e1.toLinearEquiv
    apply LinearMap.ext
    intro x
    have hx := congrArg (fun z => z x) hz
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hx
    dsimp only [out]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [hx, LinearEquiv.symm_apply_apply]
  let cIso : D0 ≅ D1 := c.toModuleIso
  change β1 = β0 ≪≫ F.mapIso cIso at hβ
  rw [hβ] at ht
  have hh := congrArg (fun k => (F.mapIso cIso).hom ≫ k) ht
  simp only [Iso.trans_inv, Category.assoc, Iso.hom_inv_id_assoc] at hh
  have hm : (F.mapIso cIso).hom ≫ F.map (ModuleCat.ofHom out) =
      F.map (ModuleCat.ofHom (zeroExteriorEval V Z)) := by
    change F.map cIso.hom ≫ F.map (ModuleCat.ofHom out) = _
    rw [← F.map_comp]
    exact congrArg F.map (ModuleCat.hom_ext hc)
  rw [hm] at hh
  exact hh
end HodgeAtoms
