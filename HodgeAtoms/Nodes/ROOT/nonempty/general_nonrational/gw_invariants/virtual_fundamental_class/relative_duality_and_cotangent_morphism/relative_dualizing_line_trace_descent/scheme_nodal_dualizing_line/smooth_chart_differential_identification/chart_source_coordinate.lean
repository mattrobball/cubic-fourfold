module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_local_determinant_tilde_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.zero_exterior_eval_natural
public import Mathlib.Algebra.Category.ModuleCat.ExteriorPower
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.chart_coordinate_alpha
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.zero_eval_coordinate_baseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.chart_coordinate_pullback_transport

public section

open CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry MonoidalCategory TensorProduct

universe u

namespace HodgeAtoms

/-- An affine identity chart's formula for the differential identification
continues to hold in ordinary differential coordinates on a flat extension,
including changes of basis in both terms of the cotangent complex. -/
theorem chart_source_coordinate : ∀ {S W P : Scheme.{u}} (p : P ⟶ S)
      (i : W ⟶ P)
      (hi : HodgeAtoms.IsRegularClosedImmersion i)
      [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.SmoothOfRelativeDimension 1 p]
      [IsClosedImmersion i] (hd : 1 ≤ 1)
      (hE : ∀ w : W, ∃ U : W.Opens, w ∈ U ∧ Nonempty (SheafOfModules.free
        (R := W.ringCatSheaf.over U) (ULift.{u} (Fin 0)) ≅
        ((@Scheme.Hom.conormal _ _ i (@IsImmersion.instOfIsClosedImmersion _ _ _ hi.1)).obj).over U))
      {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
      [Flat (Spec.map (CommRingCat.ofHom (algebraMap A B)))]
      {f : Spec (CommRingCat.of A) ⟶ W} [Flat f]
      (M₀ M₁ : ModuleCat.{u} (CommRingCat.of A)) (N₀ N₁ : ModuleCat.{u} B)
      [Module.Finite A M₀] [Module.Projective A M₀] [Module.Finite A M₁] [Module.Projective A M₁]
      [Module.FinitePresentation A (M₁.exteriorPower 0)]
      [Module.FinitePresentation B ((ModuleCat.of B (B ⊗[A] M₁)).exteriorPower 0)]
      [Module.FinitePresentation B (N₁.exteriorPower 0)],
      let EP₀ := (Scheme.Modules.pullback i).obj
        ((PresheafOfModules.sheafification (𝟙 P.ringCatSheaf.obj)).obj
          (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'
            (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat p.base).homEquiv
              S.sheaf P.sheaf).symm ⟨p.c⟩).hom))
      let EP₁ : Scheme.Modules _ := i.conormal.obj
      ∀ [EP₀.IsQuasicoherent] [EP₁.IsQuasicoherent]
        [(((SheafOfModules.exteriorPower W.sheaf 1).obj EP₀)).IsQuasicoherent]
        [(((SheafOfModules.exteriorPower W.sheaf 0).obj EP₁)).IsFinitePresentation]
        (e₀ : (Scheme.Modules.pullback f).obj EP₀ ≅ (tilde.functor (CommRingCat.of A)).obj M₀)
        (e₁ : (Scheme.Modules.pullback f).obj EP₁ ≅ (tilde.functor (CommRingCat.of A)).obj M₁)
        (w₀ : ModuleCat.of B (B ⊗[A] M₀) ≅ N₀) (w₁ : ModuleCat.of B (B ⊗[A] M₁) ≅ N₁)
        [Module.Finite A (⋀[A]^0 M₁)] [Module.Projective A (⋀[A]^0 M₁)]
        {Q : W.Modules} (s : localDeterminantLine p i 1 inferInstance hd hi hE ⟶ Q)
        (e : (Scheme.Modules.pullback f).obj Q ≅ (tilde.functor (CommRingCat.of A)).obj M₀),
      let ρ := Spec.map (CommRingCat.ofHom (algebraMap A B))
      let F := tilde.functor (CommRingCat.of B)
      let η (N : ModuleCat.{u} A) :=
        (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
          (CommRingCat.ofHom (algebraMap A B))).app N ≪≫
        F.mapIso (ModuleCat.extendScalarsAlgebraMapIso (S := B) N)
      let term {M : W.Modules} {N : ModuleCat.{u} A}
          (e : (Scheme.Modules.pullback f).obj M ≅ (tilde.functor (CommRingCat.of A)).obj N) :=
        ((Scheme.Modules.pullbackComp ρ f).app M).symm ≪≫
          (Scheme.Modules.pullback ρ).mapIso e ≪≫ η N
      let FA := tilde.functor (CommRingCat.of A)
      let β := affineLocalDeterminantTildeIso p i 1 hi hd hE f M₀ M₁ e₀ e₁
      let α := affineLocalDeterminantTildeIso p i 1 hi hd hE (ρ ≫ f) N₀ N₁
        (term e₀ ≪≫ F.mapIso w₀) (term e₁ ≪≫ F.mapIso w₁)
      let V := ModuleCat.of B (B ⊗[A] M₀)
      let out := (w₀.toLinearEquiv.exteriorPower 1).symm.toLinearMap.comp (zeroExteriorEval N₀ N₁)
      (Scheme.Modules.pullback f).map s ≫
          (e ≪≫ (FA.mapIso (ModuleCat.exteriorPower.iso₁ M₀)).symm).hom =
        β.hom ≫ FA.map (ModuleCat.ofHom (zeroExteriorEval M₀ M₁)) →
      (Scheme.Modules.pullback (ρ ≫ f)).map s ≫ (term e).hom =
        α.hom ≫ F.map (ModuleCat.ofHom out) ≫ F.map (ModuleCat.exteriorPower.iso₁ V).hom := by
  intro S W P p i hi _ _ _ hd hE A B _ _ _ _ f _ M₀ M₁ N₀ N₁ _ _ _ _ _ _ _ EP₀ EP₁
    _ _ _ _ e₀ e₁ w₀ w₁ _ _ Q s e ρ F η term FA β α V out hs
  let D := ModuleCat.of A ((⋀[A]^1 M₀) ⊗[A] Module.Dual A (⋀[A]^0 M₁))
  let D' := ModuleCat.of B ((⋀[B]^1 N₀) ⊗[B] Module.Dual B (⋀[B]^0 N₁))
  let bc := TensorProduct.AlgebraTensorModule.distribBaseChange A B (⋀[A]^1 M₀)
      (Module.Dual A (⋀[A]^0 M₁)) ≪≫ₗ
    TensorProduct.congr (exteriorPower.baseChangeEquiv A M₀ B 1)
      (Stacks.TwoTermComplex.homBaseChangeEquiv B (⋀[A]^0 M₁) A ≪≫ₗ
        LinearEquiv.arrowCongr (LinearEquiv.refl B (B ⊗[A] (⋀[A]^0 M₁)))
          ((lidEquivBC (A := A) (B := B)).toLinearEquiv) ≪≫ₗ
        LinearEquiv.arrowCongr (exteriorPower.baseChangeEquiv A M₁ B 0)
          (LinearEquiv.refl B B))
  let c := TensorProduct.congr (w₀.toLinearEquiv.exteriorPower 1)
    ((w₁.toLinearEquiv.exteriorPower 0).symm.dualMap)
  let φ : ModuleCat.of B (B ⊗[A] D) ≅ D' := (bc.trans c).toModuleIso
  let a := η D ≪≫ F.mapIso φ
  let u := F.map (ModuleCat.ofHom out : D' ⟶ ModuleCat.of B (⋀[B]^1 V)) ≫ F.map (ModuleCat.exteriorPower.iso₁ V).hom
  let k := FA.map (ModuleCat.ofHom (zeroExteriorEval M₀ M₁) : D ⟶ ModuleCat.of A (⋀[A]^1 M₀))
  let j := FA.mapIso (ModuleCat.exteriorPower.iso₁ M₀)
  let M := localDeterminantLine p i 1 inferInstance hd hi hE
  let α' := ((Scheme.Modules.pullbackComp ρ f).app M).symm ≪≫
    (Scheme.Modules.pullback ρ).mapIso β ≪≫ a
  have hα : α = α' :=
    chart_coordinate_alpha p i 1 hi hd hE M₀ M₁ N₀ N₁ e₀ e₁ w₀ w₁
  have hk : (Scheme.Modules.pullback ρ).map (k ≫ j.hom) ≫ (η M₀).hom = a.hom ≫ u :=
    zero_eval_coordinate_baseChange M₀ M₁ N₀ N₁ w₀ w₁
  refine Eq.trans ?_ (congrArg (fun z => Iso.hom z ≫ u) hα.symm)
  exact chart_coordinate_pullback_transport f ρ s β e j k a (η M₀) u hs hk

end HodgeAtoms
