module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.zero_exterior_eval_natural
public import Mathlib.Algebra.Category.ModuleCat.ExteriorPower

public section

open CategoryTheory TensorProduct exteriorPower
open scoped TensorProduct

universe u v w

namespace HodgeAtoms

/-- In a chart with zero conormal rank, the contraction in exterior
coordinates gives the same map as evaluating first and then changing
the differential basis and identifying the first exterior power. -/
theorem chart_target_coordinate {K : Type u} [CommRing K]
    {D : Type v} [Category.{w} D] (F : ModuleCat.{u} K ⥤ D)
    (V X Y : ModuleCat.{u} K) (p : V ≅ X)
    {S T : D} (t : S ⟶ T) (e : T ≅ F.obj V) :
    let Q := ModuleCat.of K (⋀[K]^1 V)
    let B := ModuleCat.of K ((⋀[K]^1 X) ⊗[K] Module.Dual K (⋀[K]^0 Y))
    let i := ModuleCat.exteriorPower.iso₁ V
    let j := (p.toLinearEquiv.exteriorPower 1).symm.toLinearMap
    let a := (TensorProduct.rid K (⋀[K]^1 V)).toLinearMap.comp
      (TensorProduct.map j (LinearMap.applyₗ (R := K) (M₂ := K) (ιMulti K 0 (fun _ => (0 : Y)))))
    let b := j.comp (zeroExteriorEval X Y)
    ∀ (β : S ≅ F.obj B),
      t ≫ (e ≪≫ (F.mapIso i).symm).hom = β.hom ≫ F.map (ModuleCat.ofHom a : B ⟶ Q) →
      t ≫ e.hom = β.hom ≫ F.map (ModuleCat.ofHom b : B ⟶ Q) ≫ F.map i.hom := by
  intro Q B i j a b β ht
  have hab : a = b := by
    apply TensorProduct.ext'
    intro x ψ
    simp only [a, b, LinearMap.comp_apply, TensorProduct.map_tmul,
      LinearEquiv.coe_toLinearMap, TensorProduct.rid_tmul, LinearMap.applyₗ_apply_apply,
      zeroExteriorEval_tmul, map_smul]
  rw [hab] at ht
  have ht' := congrArg (fun z => z ≫ (F.mapIso i).hom) ht
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id,
    Category.comp_id] at ht'
  exact ht'.trans (Category.assoc β.hom (F.map (ModuleCat.ofHom b : B ⟶ Q)) (F.mapIso i).hom)

end HodgeAtoms
