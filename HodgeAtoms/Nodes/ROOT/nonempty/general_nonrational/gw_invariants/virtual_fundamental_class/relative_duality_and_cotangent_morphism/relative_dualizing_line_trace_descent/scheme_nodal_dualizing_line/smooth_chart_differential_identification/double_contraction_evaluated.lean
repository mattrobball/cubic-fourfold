module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.double_contraction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.affine_contraction_bridge
public section
open CategoryTheory TensorProduct exteriorPower
open scoped TensorProduct
universe u
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
@[blueprint "HodgeAtoms.surjDet_double_self_evaluated"]
theorem surjDet_double_self_evaluated {A : Type u} [CommRing A] [Nontrivial A]
    (M N Z Q : ModuleCat.{u} A) [Subsingleton Z]
    [Module.Finite A M] [Module.Projective A M] [Module.Finite A Q] [Module.Projective A Q]
    (k₀ k₁ : ℕ) (hdegree : k₀ = k₁ + 1)
    (hM : ∀ p, Module.rankAtStalk (R := A) M p = k₁)
    (hQ : ∀ p, Module.rankAtStalk (R := A) Q p = 1)
    (d : M →ₗ[A] N) (q : Z ⟶ Q) (b : N →ₗ[A] Q)
    (hd : Function.Injective d) (hex : Function.Exact d b) (hb : Function.Surjective b) :
    let hRel : (ComplexShape.up ℤ).Rel (-1) 0 := by simp
    let dP := ModuleCat.ofHom (d.baseChange A)
    let P := HomologicalComplex.double dP hRel
    let T := HomologicalComplex.double q hRel
    let eM : M ≃ₗ[A] P.X (-1) := (TensorProduct.lid A M).symm ≪≫ₗ
      (HomologicalComplex.doubleXIso₀ dP hRel).toLinearEquiv.symm
    let eN : N ≃ₗ[A] P.X 0 := (TensorProduct.lid A N).symm ≪≫ₗ
      (HomologicalComplex.doubleXIso₁ dP hRel (by decide)).toLinearEquiv.symm
    let eQ : Q ≃ₗ[A] T.X 0 := (HomologicalComplex.doubleXIso₁ q hRel (by decide)).toLinearEquiv.symm
    ∀ (hP : HasTwoTermProjectiveRanks P k₀ k₁) (hT : HasTwoTermProjectiveRanks T 1 0)
      (g : P ⟶ T) [QuasiIso g]
      (hs₀ : Function.Surjective (g.f 0).hom) (hs₁ : Function.Surjective (g.f (-1)).hom),
      g.f 0 ≫ (HomologicalComplex.doubleXIso₁ q hRel (by decide)).hom =
        (HomologicalComplex.doubleXIso₁ dP hRel (by decide)).hom ≫ ModuleCat.ofHom (b.liftBaseChange A) →
      let w := sesDetIso hM hQ d b hd hex hb
      let ec : (⋀[A]^(k₁+1) N) ≃ₗ[A] (⋀[A]^k₀ N) :=
        LinearEquiv.ofEq _ _ (congrArg (fun k => ⋀[A]^k N) hdegree.symm)
      let E := TensorProduct.congr (eM.exteriorPower k₁).symm (LinearEquiv.refl A (⋀[A]^1 Q)) ≪≫ₗ
        w ≪≫ₗ ec ≪≫ₗ eN.exteriorPower k₀
      let zeroGen := ιMulti A 0 (fun _ => (0 : T.X (-1)))
      let out := (TensorProduct.rid A (⋀[A]^1 Q)).toLinearMap.comp
        (TensorProduct.map ((eQ.exteriorPower 1).symm.toLinearMap) (LinearMap.applyₗ (R := A) (M₂ := A) zeroGen))
      let F := out.comp (affineSurjectiveTwoTermDetIso hP hT g hs₀ hs₁).toLinearMap
      ∀ (u : Fin k₁ → P.X (-1)) (v : Fin 1 → Q) (ψ : Module.Dual A (⋀[A]^k₁ (P.X (-1)))),
        F (E (ιMulti A k₁ u ⊗ₜ[A] ιMulti A 1 v) ⊗ₜ[A] ψ) =
          ψ (ιMulti A k₁ u) • ιMulti A 1 v := by
  intro hRel dP P T eM eN eQ hP hT g _ hs₀ hs₁ hg w ec E zeroGen out F u v ψ
  let u0 : Fin k₁ → M := fun i => eM.symm (u i)
  let y := ιMulti A 1 v
  have hu : (eM.exteriorPower k₁).symm (ιMulti A k₁ u) = ιMulti A k₁ u0 := by
    rw [LinearEquiv.exteriorPower_symm, LinearEquiv.exteriorPower_apply_ιMulti]
    rfl
  have hE : E (ιMulti A k₁ u ⊗ₜ[A] y) = exteriorPower.map k₀ eN.toLinearMap
      (ec (w (ιMulti A k₁ u0 ⊗ₜ[A] y))) := by
    dsimp only [E, LinearEquiv.trans_apply]
    rw [TensorProduct.congr_tmul, hu]
    rfl
  have hu' : exteriorPower.map k₁ eM.toLinearMap (ιMulti A k₁ u0) = ιMulti A k₁ u := by
    rw [← LinearEquiv.exteriorPower_toLinearMap]
    change (eM.exteriorPower k₁) (ιMulti A k₁ u0) = _
    rw [LinearEquiv.exteriorPower_apply_ιMulti]
    congr 1
    funext i
    exact eM.apply_symm_apply (u i)
  have hz : (exteriorPower.zeroEquiv A (T.X (-1))).toLinearMap zeroGen = 1 :=
    exteriorPower.zeroEquiv_ιMulti (R := A) (fun _ => (0 : T.X (-1)))
  have hs := surjDet_double_self_contraction M N Z Q k₀ k₁ hdegree hM hQ d q b hd hex hb
    hP hT g hs₀ hs₁ hg u0 y ψ
  change affineSurjectiveTwoTermDetIso hP hT g hs₀ hs₁
    (exteriorPower.map k₀ eN.toLinearMap (ec (w (ιMulti A k₁ u0 ⊗ₜ[A] y))) ⊗ₜ[A] ψ) = _ at hs
  rw [hu'] at hs
  change out (affineSurjectiveTwoTermDetIso hP hT g hs₀ hs₁
    (E (ιMulti A k₁ u ⊗ₜ[A] y) ⊗ₜ[A] ψ)) = _
  rw [hE, hs, map_smul]
  dsimp only [out, LinearMap.comp_apply]
  rw [TensorProduct.map_tmul]
  change ψ (ιMulti A k₁ u) • (TensorProduct.rid A (⋀[A]^1 Q))
    ((eQ.exteriorPower 1).symm (exteriorPower.map 1 eQ.toLinearMap y) ⊗ₜ[A]
      ((exteriorPower.zeroEquiv A (T.X (-1))).toLinearMap zeroGen)) = _
  rw [TensorProduct.rid_tmul, hz, one_smul]
  congr 1
  rw [← LinearEquiv.exteriorPower_toLinearMap]
  exact (eQ.exteriorPower 1).symm_apply_apply y
end HodgeAtoms
