module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_local_determinant_tilde_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_local_determinant_tilde.api
import StacksFrontier.AlgebraicGeometry.PolarizedAlgebraization.PullbackCoherence

public section

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory TensorProduct

namespace HodgeAtoms

universe u

/-- Transport of the affine determinant tilde identification along `Spec` of a flat
algebra map `A → B`. Let `g = Spec(A → B) ≫ f`. If each primed term identification at
`g` is the pullback congruence for this equality, followed by the transport along
`Spec(A → B)` of the unprimed term identification at `f`, followed by the associated
sheaf of a module isomorphism `wⱼ : B ⊗[A] Mⱼ ≅ Nⱼ`, then the determinant tilde
identification at `g` is the pullback congruence at the determinant line, the inverse
pullback-composition identification, the pullback of the identification at `f`, the
associated-sheaf base-change identification of determinant modules, and the
associated sheaf of the determinant of `(w₀, w₁)`. -/
@[blueprint "affine_det_tilde_transport"]
theorem affineLocalDeterminantTilde_transport : ∀ {S W P : Scheme.{u}} (p : P ⟶ S)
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
      {g : Spec (CommRingCat.of B) ⟶ W} [Flat g]
      (h : Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ f = g)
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
        (w₀ : ModuleCat.of B (B ⊗[A] M₀) ≅ N₀) (w₁ : ModuleCat.of B (B ⊗[A] M₁) ≅ N₁)
        (e₀' : (Scheme.Modules.pullback g).obj EP₀ ≅ (tilde.functor (CommRingCat.of B)).obj N₀)
        (e₁' : (Scheme.Modules.pullback g).obj EP₁ ≅ (tilde.functor (CommRingCat.of B)).obj N₁),
      e₀' = ((Scheme.Modules.pullbackCongr h).app EP₀).symm ≪≫
          (((Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap A B))) f).symm.app
              EP₀) ≪≫
            (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))).mapIso e₀ ≪≫
            (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
              (CommRingCat.ofHom (algebraMap A B))).app M₀ ≪≫
            (tilde.functor (CommRingCat.of B)).mapIso
              (ModuleCat.extendScalarsAlgebraMapIso (S := B) M₀)) ≪≫
          (tilde.functor (CommRingCat.of B)).mapIso w₀ →
      e₁' = ((Scheme.Modules.pullbackCongr h).app EP₁).symm ≪≫
          (((Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap A B))) f).symm.app
              EP₁) ≪≫
            (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))).mapIso e₁ ≪≫
            (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
              (CommRingCat.ofHom (algebraMap A B))).app M₁ ≪≫
            (tilde.functor (CommRingCat.of B)).mapIso
              (ModuleCat.extendScalarsAlgebraMapIso (S := B) M₁)) ≪≫
          (tilde.functor (CommRingCat.of B)).mapIso w₁ →
      affineLocalDeterminantTildeIso p i d hi hd hE g N₀ N₁ e₀' e₁' =
        ((Scheme.Modules.pullbackCongr h).app
          (localDeterminantLine p i d inferInstance hd hi hE)).symm ≪≫
        ((Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap A B))) f).app
          (localDeterminantLine p i d inferInstance hd hi hE)).symm ≪≫
        (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))).mapIso
          (affineLocalDeterminantTildeIso p i d hi hd hE f M₀ M₁ e₀ e₁) ≪≫
        (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
          (CommRingCat.ofHom (algebraMap A B))).app
            (ModuleCat.of A ((⋀[A]^d M₀) ⊗[A] Module.Dual A (⋀[A]^(d - 1) M₁))) ≪≫
        (tilde.functor (CommRingCat.of B)).mapIso
          (ModuleCat.extendScalarsAlgebraMapIso (S := B)
            (ModuleCat.of A ((⋀[A]^d M₀) ⊗[A] Module.Dual A (⋀[A]^(d - 1) M₁))) ≪≫
          ((TensorProduct.AlgebraTensorModule.distribBaseChange A B (⋀[A]^d M₀)
              (Module.Dual A (⋀[A]^(d - 1) M₁)) ≪≫ₗ
            TensorProduct.congr (exteriorPower.baseChangeEquiv A M₀ B d)
              (Stacks.TwoTermComplex.homBaseChangeEquiv B (⋀[A]^(d - 1) M₁) A ≪≫ₗ
                LinearEquiv.arrowCongr (LinearEquiv.refl B (B ⊗[A] (⋀[A]^(d - 1) M₁)))
                  ((lidEquivBC (A := A) (B := B)).toLinearEquiv) ≪≫ₗ
                LinearEquiv.arrowCongr (exteriorPower.baseChangeEquiv A M₁ B (d - 1))
                  (LinearEquiv.refl B B)))).toModuleIso) ≪≫
        (tilde.functor (CommRingCat.of B)).mapIso
          ((TensorProduct.congr (w₀.toLinearEquiv.exteriorPower d)
            ((w₁.toLinearEquiv.exteriorPower (d - 1)).symm.dualMap)).toModuleIso :
            ModuleCat.of B ((⋀[B]^d (ModuleCat.of B (B ⊗[A] M₀))) ⊗[B]
              Module.Dual B (⋀[B]^(d - 1) (ModuleCat.of B (B ⊗[A] M₁)))) ≅
            ModuleCat.of B ((⋀[B]^d N₀) ⊗[B] Module.Dual B (⋀[B]^(d - 1) N₁))) := by
  intro S W P p i d hi _ _ _ hd hE A B _ _ _ _ f _ g _ h M₀ M₁ N₀ N₁ _ _ _ _ _ _ _ EP₀ EP₁
    _ _ _ _ e₀ e₁ w₀ w₁ e₀' e₁' he₀ he₁
  subst he₀ he₁ h
  have hrefl : ∀ E : W.Modules,
      (Scheme.Modules.pullbackCongr
        (rfl : Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ f =
          Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ f)).app E = Iso.refl _ := by
    intro E
    apply Iso.ext
    rw [Iso.app_hom, Stacks.PolarizedAlgebraization.pullbackCongr_hom_app_eq_eqToHom,
      eqToHom_refl, Iso.refl_hom]
  simp only [hrefl, Iso.refl_symm, Iso.refl_trans]
  refine (affineLocalDeterminantTildeIso_congr p i d hi hd hE
      (Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ f)
      (ModuleCat.of B (B ⊗[A] M₀)) (ModuleCat.of B (B ⊗[A] M₁)) N₀ N₁ _ _ w₀ w₁).trans ?_
  refine (congrArg (fun t => t ≪≫ _)
    (affineLocalDeterminantTilde_pullback (B := B) p i d hi hd hE M₀ M₁ e₀ e₁)).trans ?_
  refine (Iso.trans_assoc _ _ _).trans ?_
  refine congrArg (_ ≪≫ ·) ((Iso.trans_assoc _ _ _).trans ?_)
  rfl

end HodgeAtoms
