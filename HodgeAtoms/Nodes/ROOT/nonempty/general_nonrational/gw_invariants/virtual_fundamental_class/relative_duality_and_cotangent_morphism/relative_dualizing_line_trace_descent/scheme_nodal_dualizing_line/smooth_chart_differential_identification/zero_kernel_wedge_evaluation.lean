module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_surjective_det_iso_of_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.double_self_wedge_contraction_bridge
public section
open CategoryTheory TensorProduct exteriorPower
open scoped TensorProduct
universe u
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
@[blueprint "HodgeAtoms.zero_kernel_wedge_evaluation"]
theorem zero_kernel_wedge_evaluation {A : Type u} [CommRing A]
    (Z V : ModuleCat.{u} A) [Module.Finite A Z] [Module.Projective A Z]
    [Module.Finite A V] [Module.Projective A V]
    (hZ : ∀ p, Module.rankAtStalk (R := A) Z p = 0)
    (hV : ∀ p, Module.rankAtStalk (R := A) V p = 1)
    (d : Z →ₗ[A] V) (hd : Function.Injective d) (hex : Function.Exact d (LinearMap.id : V →ₗ[A] V)) :
    let hRel : (ComplexShape.up ℤ).Rel (-1) 0 := by simp
    let q := ModuleCat.ofHom d
    let T := HomologicalComplex.double q hRel
    let eZ : Z ≃ₗ[A] T.X (-1) := (HomologicalComplex.doubleXIso₀ q hRel).toLinearEquiv.symm
    let eV : V ≃ₗ[A] T.X 0 := (HomologicalComplex.doubleXIso₁ q hRel (by decide)).toLinearEquiv.symm
    let ses := sesDetIso hZ hV d (LinearMap.id : V →ₗ[A] V) hd hex (Function.surjective_id)
    let wedge := TensorProduct.congr (eZ.exteriorPower 0).symm (LinearEquiv.refl A (⋀[A]^1 V)) ≪≫ₗ
      ses ≪≫ₗ eV.exteriorPower 1
    let zeroGen := ιMulti A 0 (fun _ => (0 : T.X (-1)))
    let out := (TensorProduct.rid A (⋀[A]^1 V)).toLinearMap.comp
      (TensorProduct.map ((eV.exteriorPower 1).symm.toLinearMap)
        (LinearMap.applyₗ (R := A) (M₂ := A) zeroGen))
    ∀ (u : Fin 0 → T.X (-1)) (v : Fin 1 → V) (ψ : Module.Dual A (⋀[A]^0 (T.X (-1)))),
      out (wedge (ιMulti A 0 u ⊗ₜ[A] ιMulti A 1 v) ⊗ₜ[A] ψ) =
        ψ (ιMulti A 0 u) • ιMulti A 1 v := by
  intro hRel q T eZ eV ses wedge zeroGen out u v ψ
  have hu : (eZ.exteriorPower 0).symm (ιMulti A 0 u) = ιMulti A 0 (fun _ => (0 : Z)) := by
    rw [LinearEquiv.exteriorPower_symm, LinearEquiv.exteriorPower_apply_ιMulti]
    congr 1
    funext i
    exact Fin.elim0 i
  have hses : ses (ιMulti A 0 (fun _ => (0 : Z)) ⊗ₜ[A] ιMulti A 1 v) = ιMulti A 1 v := by
    have h := sesDetIso_zeroRank_wedge (m := 0) (n := 1) rfl rfl hZ hV d
      (LinearMap.id : V →ₗ[A] V) hd hex Function.surjective_id v v (fun _ => rfl)
    simpa only [LinearEquiv.ofEq_rfl, LinearEquiv.refl_apply] using h
  have hw : wedge (ιMulti A 0 u ⊗ₜ[A] ιMulti A 1 v) = (eV.exteriorPower 1) (ιMulti A 1 v) := by
    dsimp only [wedge, LinearEquiv.trans_apply]
    rw [TensorProduct.congr_tmul, hu]
    simp only [LinearEquiv.refl_apply, hses]
  have hu0 : ιMulti A 0 u = zeroGen := by
    dsimp only [zeroGen]
    congr 1
    funext i
    exact Fin.elim0 i
  change out (wedge (ιMulti A 0 u ⊗ₜ[A] ιMulti A 1 v) ⊗ₜ[A] ψ) = _
  rw [hw]
  dsimp only [out, LinearMap.comp_apply]
  rw [TensorProduct.map_tmul]
  change (TensorProduct.rid A (⋀[A]^1 V))
    ((eV.exteriorPower 1).symm ((eV.exteriorPower 1) (ιMulti A 1 v)) ⊗ₜ[A] ψ zeroGen) = _
  rw [TensorProduct.rid_tmul, LinearEquiv.symm_apply_apply, ← hu0]
end HodgeAtoms
