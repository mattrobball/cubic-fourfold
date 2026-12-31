module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.double_base_change_terms
public section
open CategoryTheory TensorProduct exteriorPower
open scoped TensorProduct
universe u
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
@[blueprint "HodgeAtoms.surjDet_double_self_contraction"]
theorem surjDet_double_self_contraction {A : Type u} [CommRing A] [Nontrivial A]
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
      let β : Module.Dual A (⋀[A]^0 (T.X (-1))) := (exteriorPower.zeroEquiv A (T.X (-1))).toLinearMap
      ∀ (u : Fin k₁ → M) (z : ⋀[A]^1 Q) (ψ : Module.Dual A (⋀[A]^k₁ (P.X (-1)))),
        affineSurjectiveTwoTermDetIso hP hT g hs₀ hs₁
          (exteriorPower.map k₀ eN.toLinearMap
            ((LinearEquiv.ofEq (⋀[A]^(k₁+1) N) (⋀[A]^k₀ N)
              (congrArg (fun k => ⋀[A]^k N) hdegree.symm)) (w (ιMulti A k₁ u ⊗ₜ[A] z))) ⊗ₜ[A] ψ) =
        ψ (exteriorPower.map k₁ eM.toLinearMap (ιMulti A k₁ u)) •
          (exteriorPower.map 1 eQ.toLinearMap z ⊗ₜ[A] β) := by
  intro hRel dP P T eM eN eQ hP hT g _ hs₀ hs₁ hg w β u z ψ
  letI : Subsingleton (T.X (-1)) :=
    (HomologicalComplex.doubleXIso₀ q hRel).toLinearEquiv.injective.subsingleton
  have hmaps := double_baseChange_self_terms M N Z Q d q b
  have h1 : (P.d (-1) 0).hom.comp eM.toLinearMap = eN.toLinearMap.comp d := hmaps.1
  have h2 : (g.f 0).hom.comp eN.toLinearMap = eQ.toLinearMap.comp b := hmaps.2 g hg
  have hs := exact_linear_conjugate d b (P.d (-1) 0).hom (g.f 0).hom eM eN eQ h1 h2 hd hex
  exact surjDet_zeroTarget_conjugate hP hT g hs₀ hs₁ hs.1 hs.2 hdegree M N Q hM hQ
    d b hd hex hb eM eN eQ h1 h2 u z ψ
end HodgeAtoms
