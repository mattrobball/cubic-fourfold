module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_local_determinant_tilde_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_local_determinant_tilde.api

public section

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory TensorProduct

namespace HodgeAtoms

universe u
/-- The composite flat chart has determinant coordinates given by the
scalar extension and basis change taken together inside the tilde functor. -/
theorem chart_coordinate_alpha : ∀ {S W P : Scheme.{u}} (p : P ⟶ S)
      (i : W ⟶ P) (d : ℕ)
      (hi : HodgeAtoms.IsRegularClosedImmersion i)
      [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.SmoothOfRelativeDimension d p]
      [IsClosedImmersion i] (hd : 1 ≤ d)
      (hE : ∀ w : W, ∃ U : W.Opens, w ∈ U ∧ Nonempty (SheafOfModules.free
        (R := W.ringCatSheaf.over U) (ULift.{u} (Fin (d - 1))) ≅
        ((@Scheme.Hom.conormal _ _ i (@IsImmersion.instOfIsClosedImmersion _ _ _ hi.1)).obj).over U))
      {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
      [Flat (Spec.map (CommRingCat.ofHom (algebraMap A B)))]
      {f : Spec (CommRingCat.of A) ⟶ W} [Flat f]
      (M₀ M₁ : ModuleCat.{u} (CommRingCat.of A)) (N₀ N₁ : ModuleCat.{u} B)
      [Module.Finite A M₀] [Module.Projective A M₀] [Module.Finite A M₁] [Module.Projective A M₁]
      [Module.FinitePresentation A (M₁.exteriorPower (d - 1))]
      [Module.FinitePresentation B ((ModuleCat.of B (B ⊗[A] M₁)).exteriorPower (d - 1))]
      [Module.FinitePresentation B (N₁.exteriorPower (d - 1))],
      let EP₀ := (Scheme.Modules.pullback i).obj
        ((PresheafOfModules.sheafification (𝟙 P.ringCatSheaf.obj)).obj
          (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'
            (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat p.base).homEquiv
              S.sheaf P.sheaf).symm ⟨p.c⟩).hom))
      let EP₁ : Scheme.Modules _ := i.conormal.obj
      ∀ [EP₀.IsQuasicoherent] [EP₁.IsQuasicoherent]
        [(((SheafOfModules.exteriorPower W.sheaf d).obj EP₀)).IsQuasicoherent]
        [(((SheafOfModules.exteriorPower W.sheaf (d - 1)).obj EP₁)).IsFinitePresentation]
        (e₀ : (Scheme.Modules.pullback f).obj EP₀ ≅ (tilde.functor (CommRingCat.of A)).obj M₀)
        (e₁ : (Scheme.Modules.pullback f).obj EP₁ ≅ (tilde.functor (CommRingCat.of A)).obj M₁)
        (w₀ : ModuleCat.of B (B ⊗[A] M₀) ≅ N₀) (w₁ : ModuleCat.of B (B ⊗[A] M₁) ≅ N₁),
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
      let D := ModuleCat.of A ((⋀[A]^d M₀) ⊗[A] Module.Dual A (⋀[A]^(d - 1) M₁))
      let D' := ModuleCat.of B ((⋀[B]^d N₀) ⊗[B] Module.Dual B (⋀[B]^(d - 1) N₁))
      let bc := TensorProduct.AlgebraTensorModule.distribBaseChange A B (⋀[A]^d M₀)
          (Module.Dual A (⋀[A]^(d - 1) M₁)) ≪≫ₗ
        TensorProduct.congr (exteriorPower.baseChangeEquiv A M₀ B d)
          (Stacks.TwoTermComplex.homBaseChangeEquiv B (⋀[A]^(d - 1) M₁) A ≪≫ₗ
            LinearEquiv.arrowCongr (LinearEquiv.refl B (B ⊗[A] (⋀[A]^(d - 1) M₁)))
              ((lidEquivBC (A := A) (B := B)).toLinearEquiv) ≪≫ₗ
            LinearEquiv.arrowCongr (exteriorPower.baseChangeEquiv A M₁ B (d - 1))
              (LinearEquiv.refl B B))
      let c := TensorProduct.congr (w₀.toLinearEquiv.exteriorPower d)
        ((w₁.toLinearEquiv.exteriorPower (d - 1)).symm.dualMap)
      let φ : ModuleCat.of B (B ⊗[A] D) ≅ D' := (bc.trans c).toModuleIso
      affineLocalDeterminantTildeIso p i d hi hd hE (ρ ≫ f) N₀ N₁
        (term e₀ ≪≫ F.mapIso w₀) (term e₁ ≪≫ F.mapIso w₁) =
        ((Scheme.Modules.pullbackComp ρ f).app (localDeterminantLine p i d inferInstance hd hi hE)).symm ≪≫
        (Scheme.Modules.pullback ρ).mapIso
          (affineLocalDeterminantTildeIso p i d hi hd hE f M₀ M₁ e₀ e₁) ≪≫
        η D ≪≫ F.mapIso φ := by
  intro S W P p i d hi _ _ _ hd hE A B _ _ _ _ f _ M₀ M₁ N₀ N₁ _ _ _ _ _ _ _ EP₀ EP₁
    _ _ _ _ e₀ e₁ w₀ w₁ ρ F η term D D' bc c φ
  refine (affineLocalDeterminantTildeIso_congr p i d hi hd hE (ρ ≫ f)
    (ModuleCat.of B (B ⊗[A] M₀)) (ModuleCat.of B (B ⊗[A] M₁)) N₀ N₁
    (term e₀) (term e₁) w₀ w₁).trans ?_
  refine (congrArg (fun t => t ≪≫ _)
    (affineLocalDeterminantTilde_pullback (B := B) p i d hi hd hE M₀ M₁ e₀ e₁)).trans ?_
  refine (Iso.trans_assoc _ _ _).trans ?_
  refine congrArg (_ ≪≫ ·) ((Iso.trans_assoc _ _ _).trans ?_)
  refine congrArg (_ ≪≫ ·) ((Iso.trans_assoc _ _ _).trans ?_)
  unfold η
  let e := ModuleCat.extendScalarsAlgebraMapIso (S := B) D
  let T := ModuleCat.of B ((⋀[B]^d (ModuleCat.of B (B ⊗[A] M₀))) ⊗[B]
    Module.Dual B (⋀[B]^(d - 1) (ModuleCat.of B (B ⊗[A] M₁))))
  let b₀ : ModuleCat.of B (B ⊗[A] D) ≅ T := bc.toModuleIso
  let c₀ : T ≅ D' := c.toModuleIso
  have he : F.mapIso (e ≪≫ b₀) ≪≫ F.mapIso c₀ =
      F.mapIso e ≪≫ F.mapIso φ := by
    apply Iso.ext
    simp only [Iso.trans_hom, Functor.mapIso_hom, F.map_comp, Category.assoc]
    rw [← F.map_comp b₀.hom c₀.hom]
    rfl
  let τ := (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
    (CommRingCat.ofHom (algebraMap A B))).app D
  exact (congrArg (τ ≪≫ ·) he).trans (Iso.trans_assoc τ (F.mapIso e) (F.mapIso φ)).symm

end HodgeAtoms
