module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.affine_local_det_tilde_factor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_local_determinant_tilde.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.affine_contraction_bridge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_local_determinant_identification.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_determinant_line.api
public import StacksFrontier.CategoryTheory.Monoidal.UnitEndomorphism
public section
open CategoryTheory AlgebraicGeometry Opposite MonoidalClosed
open scoped MonoidalCategory TensorProduct
universe u
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem affine_local_det_tilde_factor_basis {S W P : Scheme.{u}} (p : P ⟶ S) (i : W ⟶ P) (n : ℕ)
    (hi : IsRegularClosedImmersion i) [Smooth p] [SmoothOfRelativeDimension n p] (hn : 1 ≤ n)
    (hE : ∀ w : W, ∃ U : W.Opens, w ∈ U ∧
      Nonempty (SheafOfModules.free (R := W.ringCatSheaf.over U) (ULift.{u} (Fin (n - 1))) ≅
        ((@Scheme.Hom.conormal _ _ i (@IsImmersion.instOfIsClosedImmersion _ _ _ hi.1)).obj).over U))
    {A : CommRingCat.{u}} (f : Spec A ⟶ W) [IsOpenImmersion f]
    (M₀ M₁ N₀ N₁ : ModuleCat.{u} A) [Module.FinitePresentation A (N₁.exteriorPower (n - 1))] :
    letI : IsClosedImmersion i := hi.1
    let ap : (TopCat.Sheaf.pullback CommRingCat p.base).obj S.sheaf ⟶ P.sheaf :=
      ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat p.base).homEquiv S.sheaf P.sheaf).symm ⟨p.c⟩
    let Ω : P.Modules := (PresheafOfModules.sheafification (𝟙 P.ringCatSheaf.obj)).obj
      (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' ap.hom)
    let E₀ := (Scheme.Modules.pullback i).obj Ω
    let E₁ : W.Modules := i.conormal.obj
    let D := (SheafOfModules.exteriorPower W.sheaf n).obj E₀
    let N := (SheafOfModules.exteriorPower W.sheaf (n-1)).obj E₁
    ∀ [E₀.IsQuasicoherent] [E₁.IsQuasicoherent] [D.IsQuasicoherent] [N.IsFinitePresentation]
      (e₀ : (Scheme.Modules.pullback f).obj E₀ ≅ tilde M₀)
      (e₁ : (Scheme.Modules.pullback f).obj E₁ ≅ tilde M₁)
      (v₀ : M₀ ≅ N₀) (v₁ : M₁ ≅ N₁),
    let G := Scheme.Modules.pullback f
    let T := tilde.functor A
    let eD := asIso ((Scheme.Modules.pullbackExteriorPowerComparison f n).app E₀) ≪≫
      (SheafOfModules.exteriorPower (Spec A).sheaf n).mapIso e₀ ≪≫
      (TauCeti.AlgebraicGeometry.tildeExteriorPowerIso n M₀).symm ≪≫
      T.mapIso ((v₀.toLinearEquiv.exteriorPower n).toModuleIso)
    let eN := asIso ((Scheme.Modules.pullbackExteriorPowerComparison f (n-1)).app E₁) ≪≫
      (SheafOfModules.exteriorPower (Spec A).sheaf (n-1)).mapIso e₁ ≪≫
      (TauCeti.AlgebraicGeometry.tildeExteriorPowerIso (n-1) M₁).symm ≪≫
      T.mapIso ((v₁.toLinearEquiv.exteriorPower (n-1)).toModuleIso)
    let dual := (ihom N).obj (𝟙_ W.Modules)
    let D' := ModuleCat.of A (Module.Dual A (⋀[A]^(n-1) N₁))
    let j : D' ≅ (ihom (N₁.exteriorPower (n-1))).obj (𝟙_ (ModuleCat A)) :=
      (ModuleCat.homLinearEquiv (R := A) (S := A) (M := N₁.exteriorPower (n-1))
        (N := 𝟙_ (ModuleCat A))).toModuleIso.symm
    let c := @asIso _ _ _ _ ((G.ihomComparison N).app (𝟙_ W.Modules))
      (f.isIso_pullback_ihomComparison_app N (𝟙_ W.Modules)) ≪≫
      (ihom (G.obj N)).mapIso (Scheme.Modules.pullbackObjUnitIso f)
    let d0 := T.mapIso j ≪≫ (TauCeti.AlgebraicGeometry.tildeIhomIso (N₁.exteriorPower (n-1))).app
      (𝟙_ (ModuleCat A)) ≪≫ (ihom (T.obj (N₁.exteriorPower (n-1)))).mapIso
        (Functor.Monoidal.εIso T).symm
    let eDual := c ≪≫ (MonoidalClosed.internalHom.mapIso eN.symm.op).app (𝟙_ (Spec A).Modules) ≪≫ d0.symm
    let α := (Functor.Monoidal.μIso G D dual).symm ≪≫ MonoidalCategory.tensorIso eD eDual ≪≫
      Functor.Monoidal.μIso T (N₀.exteriorPower n) D'
    affineLocalDeterminantTildeIso p i n hi hn hE f N₀ N₁ (e₀ ≪≫ T.mapIso v₀) (e₁ ≪≫ T.mapIso v₁) =
      G.mapIso (eqToIso (localDeterminantLine_eq p i n inferInstance hn hi hE)) ≪≫ α := by
  intro ap Ω E₀ E₁ D N _ _ _ _ e₀ e₁ v₀ v₁ G T eD eN dual D' j c d0 eDual α
  let cD := asIso ((Scheme.Modules.pullbackExteriorPowerComparison f n).app E₀) ≪≫
    (SheafOfModules.exteriorPower (Spec A).sheaf n).mapIso e₀
  let cN := asIso ((Scheme.Modules.pullbackExteriorPowerComparison f (n-1)).app E₁) ≪≫
    (SheafOfModules.exteriorPower (Spec A).sheaf (n-1)).mapIso e₁
  have hD : cD ≪≫ (SheafOfModules.exteriorPower (Spec A).sheaf n).mapIso (T.mapIso v₀) ≪≫
      (TauCeti.AlgebraicGeometry.tildeExteriorPowerIso n N₀).symm = eD := by
    apply Iso.ext
    change cD.hom ≫ ((SheafOfModules.exteriorPower (Spec A).sheaf n).map (tilde.map v₀.hom) ≫
      (TauCeti.AlgebraicGeometry.tildeExteriorPowerIso n N₀).inv) =
      cD.hom ≫ ((TauCeti.AlgebraicGeometry.tildeExteriorPowerIso n M₀).inv ≫
        tilde.map (ModuleCat.exteriorPower.map v₀.hom n))
    exact congrArg (cD.hom ≫ ·) (TauCeti.AlgebraicGeometry.tildeExteriorPowerIso_inv_naturality n v₀.hom)
  have hN : cN ≪≫ (SheafOfModules.exteriorPower (Spec A).sheaf (n-1)).mapIso (T.mapIso v₁) ≪≫
      (TauCeti.AlgebraicGeometry.tildeExteriorPowerIso (n-1) N₁).symm = eN := by
    apply Iso.ext
    change cN.hom ≫ ((SheafOfModules.exteriorPower (Spec A).sheaf (n-1)).map (tilde.map v₁.hom) ≫
      (TauCeti.AlgebraicGeometry.tildeExteriorPowerIso (n-1) N₁).inv) =
      cN.hom ≫ ((TauCeti.AlgebraicGeometry.tildeExteriorPowerIso (n-1) M₁).inv ≫
        tilde.map (ModuleCat.exteriorPower.map v₁.hom (n-1)))
    exact congrArg (cN.hom ≫ ·) (TauCeti.AlgebraicGeometry.tildeExteriorPowerIso_inv_naturality (n-1) v₁.hom)
  have h := affine_local_det_tilde_factor p i n hi hn hE f N₀ N₁
    (e₀ ≪≫ T.mapIso v₀) (e₁ ≪≫ T.mapIso v₁)
  dsimp only [α, eDual, c, d0, j] at h ⊢
  rw [← hD, ← hN]
  simpa only [Functor.mapIso_trans, ← Iso.trans_assoc] using h
end HodgeAtoms
