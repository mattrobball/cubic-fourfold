module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.affine_contraction_bridge
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.tilde_tensor_change_basis
public section
open CategoryTheory AlgebraicGeometry Opposite TensorProduct exteriorPower MonoidalClosed
open scoped TensorProduct MonoidalCategory
universe u
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
@[blueprint "HodgeAtoms.affine_contraction_bridge_changed_basis"]
theorem affine_contraction_bridge_changed_basis {R : CommRingCat.{u}} {Y : Scheme.{u}}
    (f : Spec R ⟶ Y) [IsOpenImmersion f] (N Q E : Y.Modules) [N.IsFinitePresentation]
    (w : N ⊗ Q ≅ E) (N' Q' P M0 P0 : ModuleCat.{u} R) (m : ℕ)
    [Module.FinitePresentation R (N'.exteriorPower m)]
    (s : M0 ⊗[R] (⋀[R]^1 Q') ≃ₗ[R] P0)
    (em : M0 ≃ₗ[R] (⋀[R]^m N')) (ep : P0 ≃ₗ[R] P)
    (aN : (Scheme.Modules.pullback f).obj N ≅ tilde M0)
    (eQ : (Scheme.Modules.pullback f).obj Q ≅ tilde (Q'.exteriorPower 1))
    (aE : (Scheme.Modules.pullback f).obj E ≅ tilde P0)
    (k : P ⊗[R] (Module.Dual R (⋀[R]^m N')) →ₗ[R] (⋀[R]^1 Q')) :
    let G := Scheme.Modules.pullback f
    let T := tilde.functor R
    let e := TensorProduct.congr em.symm (LinearEquiv.refl R (⋀[R]^1 Q')) ≪≫ₗ s ≪≫ₗ ep
    let eN := aN ≪≫ T.mapIso em.toModuleIso
    let eE := aE ≪≫ T.mapIso ep.toModuleIso
    let D := (ihom N).obj (𝟙_ Y.Modules)
    let D' := ModuleCat.of R (Module.Dual R (⋀[R]^m N'))
    let j : D' ≅ (ihom (N'.exteriorPower m)).obj (𝟙_ (ModuleCat R)) :=
      (ModuleCat.homLinearEquiv (R := R) (S := R) (M := N'.exteriorPower m)
        (N := 𝟙_ (ModuleCat R))).toModuleIso.symm
    let c := @asIso _ _ _ _ ((G.ihomComparison N).app (𝟙_ Y.Modules))
      (f.isIso_pullback_ihomComparison_app N (𝟙_ Y.Modules)) ≪≫
      (ihom (G.obj N)).mapIso (Scheme.Modules.pullbackObjUnitIso f)
    let d := T.mapIso j ≪≫ (TauCeti.AlgebraicGeometry.tildeIhomIso (N'.exteriorPower m)).app
      (𝟙_ (ModuleCat R)) ≪≫ (ihom (T.obj (N'.exteriorPower m))).mapIso
        (Functor.Monoidal.εIso T).symm
    let ed := c ≪≫ (MonoidalClosed.internalHom.mapIso eN.symm.op).app (𝟙_ (Spec R).Modules) ≪≫ d.symm
    let μN := Functor.Monoidal.μIso G N Q
    let μE := Functor.Monoidal.μIso G E D
    let α := μE.symm ≪≫ MonoidalCategory.tensorIso eE ed ≪≫ Functor.Monoidal.μIso T P D'
    let σ : E ⊗ D ⟶ Q := (w.inv ⊗ₘ 𝟙 D) ≫ ((β_ N Q).hom ⊗ₘ 𝟙 D) ≫
      (α_ Q N D).hom ≫ (𝟙 Q ⊗ₘ (ihom.ev N).app (𝟙_ Y.Modules)) ≫ (ρ_ Q).hom
    (∀ (u : Fin m → N') (v : Fin 1 → Q') (ψ : Module.Dual R (⋀[R]^m N')),
      k (e (ιMulti R m u ⊗ₜ[R] ιMulti R 1 v) ⊗ₜ[R] ψ) =
        ψ (ιMulti R m u) • ιMulti R 1 v) →
    μN.hom ≫ G.map w.hom ≫ aE.hom =
      (aN.hom ⊗ₘ eQ.hom) ≫ (Functor.Monoidal.μIso T M0 (Q'.exteriorPower 1)).hom ≫
        T.map (ModuleCat.ofHom s.toLinearMap) →
    α.inv ≫ G.map σ ≫ eQ.hom = T.map (ModuleCat.ofHom k) := by
  intro G T e eN eE D D' j c d ed μN μE α σ hk hw
  have hw' := tilde_tensor_square_change_basis (G.obj N) (G.obj Q) (G.obj E)
    M0 (Q'.exteriorPower 1) P0 (N'.exteriorPower m) P aN eQ aE em ep
    (μN.hom ≫ G.map w.hom) s hw
  exact affine_contraction_bridge f N Q E w N' Q' P m e eN eQ eE k hk hw'
end HodgeAtoms
